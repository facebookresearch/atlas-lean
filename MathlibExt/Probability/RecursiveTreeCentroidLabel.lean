/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Centroid labels in random recursive trees

On $N=n+1$ vertices, join each arriving vertex to a uniformly chosen earlier one.
Indices are $0,\ldots,n$; the **birth label** is the index plus one. Delete a vertex
and count the vertices reachable in each remaining component. A centroid is a vertex
for which none of these counts exceeds $N/2$. The rootward centroid is selected if
there are two. Its index is the largest whose descendant subtree has strictly more
than $N/2$ vertices. Equal halves give the other centroid, not another strict majority.

For vertex $r>0$ let $S_r$ be its descendant subtree size. Counting the histories with
parent index below $k\le r$ and $S_r\ge h$ gives
$k(r-1)!(n-r)!\binom{n+1-h}{r}$. Only size $h-1$ histories can newly cross the
threshold at the next insertion; each has precisely $h-1$ successful parent choices.
To have centroid label beyond $k$, exactly one majority subtree must cross *directly*
from indices below $k$ to indices at least $k$. Summing the joint counts gives the
finite tail. With $h=\lfloor N/2\rfloor+1$ the limiting tail beyond $k\ge1$ is
$k\sum_{r\ge k} 2^{-r}/r$. Its sharp tail is $2^{1-k}$ and its root mass is $1-\log 2$.
The exact rootward mean is $1/2+N(N+1)/(2h(h+1))$, hence tends to $5/2$. An even
population has two centroids with probability $4/(N+2)$; an odd population never does.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' PDF dated
12 December 2026, §20.2, printed pp. 452–453 (not read; unverified), for the uniform
increasing-tree model only. The graph characterization, enumeration, finite probabilities and
limit results are derived here.
-/

noncomputable section
open Finset Equiv Function Filter Topology SimpleGraph
namespace MathlibExt.Probability.RecursiveTreeCentroidLabel

/-- **Uniform recursive attachment histories.** With $n+1$ vertices, birth index
$i+1$ chooses a parent from indices $0$ through $i$. Birth labels are indices plus one.

Source: Frieze–Karoński (authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public abbrev History (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

/-- **Parent index.** The root, and unused indices beyond the population, are fixed.

Source: the increasing-tree model of Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
@[expose] public def parent {n} (t : History n) (x : ℕ) : ℕ := if h :
    0 < x ∧ x ≤ n then (t ⟨x - 1, by omega⟩).val else x

private lemma lt_par {n} (t : History n) {x} (pos : 0 < x) (le : x ≤ n) : parent t x < x := by
  rw [parent, dite_eq_left ⟨pos, le⟩]
  have z := (t ⟨x - 1, by omega⟩).isLt
  dsimp at z
  omega

private lemma le_par {n} (t : History n) (x) : parent t x ≤ x := by
  by_cases p : 0 < x ∧ x ≤ n
  · exact (lt_par t p.1 p.2).le
  · simp [parent, p]

private def Anc {n} (t : History n) (a x : ℕ) := ∃ j : ℕ, (parent t)^[j] x = a

private lemma anc_refl {n} (t : History n) (x : ℕ) : Anc t x x := ⟨0, rfl⟩

private lemma anc_step {n} (t : History n) (x : ℕ) : Anc t (parent t x) x := ⟨1, rfl⟩

private lemma anc_trans {n} {t : History n} {a b c} (h : Anc t a b) (g : Anc t b c) :
    Anc t a c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨i + j, by rw [iterate_add_apply, hj, hi]⟩

private lemma iter_le {n} (t : History n) (i x : ℕ) : (parent t)^[i] x ≤ x := by
  induction i with
  | zero =>
    rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact (le_par ..).trans ih

private lemma anc_le {n} {t : History n} {a x} (h : Anc t a x) : a ≤ x := by
  obtain ⟨j, e⟩ := h
  exact e ▸ iter_le t j x

private lemma recur {n} (t : History n) {a x} (ne : x ≠ a) : Anc t a x ↔ Anc t a (parent t x) := by
  constructor
  · rintro ⟨j, h⟩
    cases j with | zero => exact (ne h).elim | succ j => exact ⟨j,
        by simpa only [iterate_succ_apply] using h⟩
  · exact fun h ↦ anc_trans h (anc_step ..)

private lemma chain {n} {t : History n} {a b x} (h : Anc t a x) (g : Anc t b x) :
    Anc t a b ∨ Anc t b a := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  rcases le_total i j with l | l
  · exact Or.inr ⟨j - i, by rw [← iterate_add_apply, Nat.sub_add_cancel l]⟩
  · exact Or.inl ⟨i - j, by rw [← iterate_add_apply, Nat.sub_add_cancel l]⟩

private lemma bounds {n} (t : History n) {x a} (le : x ≤ n) :
    Anc t a x ↔ ∃ j < x + 1, (parent t)^[j] x = a := by
  constructor
  · intro h
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases eq : x = a
      · exact ⟨0, by omega, eq⟩
      · have pos : 0 < x := by
          by_contra! nz
          have h0 := anc_le h
          omega
        have lt := lt_par t pos le
        obtain ⟨j, jl, hit⟩ := ih _ lt (by omega) ((recur t eq).mp h)
        exact ⟨j + 1, by omega, (iterate_succ_apply ..).trans hit⟩
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩

/-- **Descendant subtree of a birth index.** For an index in the population it includes its
own root. An index larger than `n` has no descendants among the vertices `0,…,n`.

Source: defined here for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
@[expose] public def subtree {n} (t : History n) (a : ℕ) :=
    (range (n + 1)).filter (fun x ↦ a ∈ (range (x + 1)).image (fun j ↦ (parent t)^[j] x))

private lemma mem_tree {n} (t : History n) (a x : ℕ) : x ∈ subtree t a ↔ x ≤ n ∧ Anc t a x := by
  simp only [subtree, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨by omega, (bounds t (by omega)).mpr h⟩
  · rintro ⟨l, h⟩
    exact ⟨by omega, (bounds t l).mp h⟩

private lemma root_anc {n} (t : History n) {x} (le : x ≤ n) : Anc t 0 x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases z : x = 0
    · exact z ▸ anc_refl ..
    · have lt := lt_par t (by omega : 0 < x) le
      exact (recur t z).mpr (ih _ lt (by omega))

private lemma root_set {n} (t : History n) : subtree t 0 = range (n + 1) := by
  ext x
  rw [mem_tree, mem_range]
  constructor
  · omega
  · rintro h
    exact ⟨by omega, root_anc t (by omega)⟩

private lemma pop {n} (t : History n) (a) : subtree t a ⊆ range (n + 1) := filter_subset ..

private lemma below {n} {t : History n} {a b} (h : Anc t a b) : subtree t b ⊆ subtree t a := by
  intro x m
  obtain ⟨l, g⟩ := (mem_tree ..).mp m
  exact (mem_tree ..).mpr ⟨l, anc_trans h g⟩

private lemma separates {n} {t : History n} {a b} (h : Disjoint (subtree t a) (subtree t b)) :
    (subtree t a).card + (subtree t b).card ≤ n + 1 := by
  rw [← card_union_of_disjoint h]
  exact (card_le_card (union_subset (pop ..) (pop ..))).trans_eq (card_range _)

private lemma branch_order {n} {t : History n} {a b} (lt : a ≤ b) (meet : ¬ Disjoint (subtree t a)
    (subtree t b)) : Anc t a b := by
  obtain ⟨x, xa⟩ := Finset.not_disjoint_iff_nonempty_inter.mp meet
  rcases chain ((mem_tree ..).mp (mem_inter.mp xa).1).2 ((mem_tree ..).mp
      (mem_inter.mp xa).2).2 with v | v
  · exact v
  · have e := anc_le v
    have eq : a = b := by
      omega
    exact eq ▸ anc_refl ..

private lemma child_above {n} (t : History n) {a x} (h : Anc t a x) (ne : x ≠ a) :
    ∃ b, Anc t b x ∧ b ≠ a ∧ parent t b = a := by
  classical
  let P (i : ℕ) := (parent t)^[i] x = a
  have ex : ∃ i, P i := h
  let k := Nat.find ex
  have hit : (parent t)^[k] x = a := Nat.find_spec ex
  have pos : 0 < k := by
    by_contra! z
    have e : k = 0 := by
      omega
    rw [e] at hit
    exact ne hit
  refine ⟨(parent t)^[k - 1] x, ⟨_, rfl⟩, Nat.find_min ex (show k - 1 < k by omega), ?_⟩
  rw [← iterate_succ_apply' (parent t) (k - 1) x, show (k - 1).succ = k by omega, hit]

private def V (n a : ℕ) := (range (n + 1)).erase a

private lemma inV {n a x} : x ∈ V n a ↔ x ≠ a ∧ x ≤ n := by
  simp [V]

/-- **Parent graph restricted to a vertex set.** Take the underlying undirected tree
on all indices, or delete one vertex by passing its complement.

Source: the model of Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
@[expose] public def graphOn {n} (t : History n) (s : Finset ℕ) :=
    SimpleGraph.fromRel (fun x y : s ↦ parent t x = y.val)

open scoped Classical in
/-- **Component in the vertex-deleted tree.** Count only remaining vertices reachable
from the indicated index by edges whose endpoints both survive the deletion.

Source: derived for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public def deletionBlock {n} (t : History n) (a x : ℕ) :=
    (V n a).filter (fun y ↦ ∃ hx : x ∈ V n a, ∃ hy : y ∈ V n a, (graphOn t (V n a)).Reachable ⟨x,
    hx⟩ ⟨y, hy⟩)

/-- **Centroid by component sizes.** Every component after deleting the vertex
contains at most half the original vertices.

Source: branch-size criterion applied here to Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public def IsCentroid {n} (t : History n) (a : ℕ) :=
    a ≤ n ∧ ∀ x ∈ (range (n + 1)).erase a, 2 * (deletionBlock t a x).card ≤ n + 1

private lemma inBlock {n} {t : History n} {a x y} (hx : x ∈ V n a) (hy : y ∈ V n a) :
    y ∈ deletionBlock t a x ↔ (graphOn t (V n a)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [deletionBlock, hx, hy]
-- A component candidate is closed under surviving edges and every member reaches its root.

private lemma closed_region {n} (t : History n) (a : ℕ) (s : Finset ℕ) (sub : s ⊆ V n a) {r}
    (hr : r ∈ s) (up : ∀ x ∈ s, x ≠ r → parent t x ∈ s) (boundary : ∀ x ∈ V n a, parent t x ≠ a →
    (x ∈ s ↔ parent t x ∈ s)) (atRoot : 0 ∈ s → r = 0) {x} (hx :
    x ∈ s) : deletionBlock t a x = s := by
  classical
  let G := graphOn t (V n a)
  have walk (y) (hy : y ∈ s) : G.Reachable ⟨y, sub hy⟩ ⟨r, sub hr⟩ := by
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      by_cases e : y = r
      · subst y
        exact .refl _
      · have p := up y hy e
        by_cases z : parent t y = y
        · have root : y = 0 := by
            by_contra no
            have lt := lt_par t (by omega : 0 < y) (inV.mp (sub hy)).2
            omega
          subst y
          exact (e (atRoot hy).symm).elim
        · have lt := lt_of_le_of_ne (le_par t y) z
          have adj : G.Adj ⟨y, sub hy⟩ ⟨parent t y, sub p⟩ :=
              ⟨fun eq ↦ z (congrArg Subtype.val eq).symm, Or.inl rfl⟩
          exact adj.reachable.trans (ih _ lt p)
  ext y
  constructor
  · intro h
    have hy := (mem_filter.mp h).1
    obtain ⟨path⟩ := (inBlock (sub hx) hy).mp h
    have pres {u v} (p : G.Walk u v) : u.val ∈ s ↔ v.val ∈ s := by
      induction p with
      | nil =>
        rfl
      | @cons u v w adj _ ih =>
        have step {b c : ↥(V n a)} (eq : parent t b.val = c.val) : b.val ∈ s ↔ c.val ∈ s := by
          have z := boundary b.val b.2 (fun e ↦ (inV.mp c.2).1 (eq.symm.trans e))
          simpa only [eq] using z
        rcases adj.2 with eq | eq
        · exact (step eq).trans ih
        · exact (step eq).symm.trans ih
    exact (pres path).mp hx
  · intro hy
    exact (inBlock (sub hx) (sub hy)).mpr ((walk x hx).trans (walk y hy).symm)

private lemma block_child {n} (t : History n) {a b x} (hb : b ≤ n) (ne : b ≠ a) (pb : parent t b =
    a) (hx : x ∈ subtree t b) : deletionBlock t a x = subtree t b := by
  have l := le_par t b
  rw [pb] at l
  have lt := lt_of_le_of_ne l ne.symm
  have sub : subtree t b ⊆ V n a := by
    intro y hy
    have l := anc_le ((mem_tree ..).mp hy).2
    exact inV.mpr ⟨by omega, (mem_tree ..).mp hy |>.1⟩
  apply closed_region t a _ sub (r := b) ((mem_tree ..).mpr ⟨hb, anc_refl ..⟩) _ _ _ hx
  · intro y hy yn
    exact (mem_tree ..).mpr ⟨(le_par t y).trans ((mem_tree ..).mp hy).1,
        (recur t yn).mp ((mem_tree ..).mp hy).2⟩
  · intro y hy py
    have yb : y ≠ b := fun e ↦ py (e ▸ pb)
    have l := (inV.mp hy).2
    simp only [mem_tree, l, (le_par t y).trans l, true_and]
    exact recur t yb
  · intro z
    have h := anc_le ((mem_tree ..).mp z).2
    omega

private lemma block_top {n} (t : History n) {a x} (pos : 0 < a) (lx : x ≤ n) (hx : ¬ Anc t a x) :
    deletionBlock t a x = range (n + 1) \ subtree t a := by
  let s := range (n + 1) \ subtree t a
  have mem (y : ℕ) : y ∈ s ↔ y ≤ n ∧ ¬ Anc t a y := by
    simp only [s, Finset.mem_sdiff, mem_range, mem_tree, Nat.lt_succ_iff]
    tauto
  have root : 0 ∈ s := (mem 0).mpr ⟨by omega, fun h ↦ by have z := anc_le h; omega⟩
  have sub : s ⊆ V n a := by
    intro y hy
    obtain ⟨l, h⟩ := (mem y).mp hy
    exact inV.mpr ⟨fun e ↦ h (e ▸ anc_refl ..), l⟩
  apply closed_region t a s sub root _ _ _ ((mem x).mpr ⟨lx, hx⟩)
  · intro y hy _
    obtain ⟨l, h⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨(le_par t y).trans l, fun v ↦ h (anc_trans v (anc_step ..))⟩
  · intro y hy _
    obtain ⟨ne, l⟩ := inV.mp hy
    simp only [mem, l, (le_par t y).trans l, true_and]
    exact not_congr (recur t ne)
  · intro _
    rfl

private def children {n} (t : History n) (a : ℕ) := (V n a).filter (fun b ↦ parent t b = a)

private lemma child_mem {n} {t : History n} {a b} :
    b ∈ children t a ↔ (b ≠ a ∧ b ≤ n) ∧ parent t b = a := by
  simp only [children, mem_filter, inV]

private lemma balanced {n} (t : History n) {a} (la : a ≤ n) :
    IsCentroid t a ↔ n + 1 ≤ 2 * (subtree t a).card ∧ ∀ b ∈ children t a, 2 * (subtree t b).card ≤
    n + 1 := by
  have bd := (card_le_card (pop t a)).trans_eq (card_range _)
  have dif : (range (n + 1) \ subtree t a).card = n + 1 - (subtree t a).card := by
    rw [card_sdiff_of_subset (pop ..), card_range]
  constructor
  · rintro ⟨_, h⟩
    constructor
    · by_cases e : a = 0
      · subst a
        rw [root_set, card_range]
        omega
      · have no : ¬ Anc t a 0 := fun v ↦ by have z := anc_le v; omega
        have z := h 0 (inV.mpr ⟨Ne.symm e, by omega⟩)
        rw [block_top t (by omega) (by omega) no, dif] at z
        omega
    · intro b hb
      obtain ⟨⟨ne, l⟩, p⟩ := child_mem.mp hb
      have z := h b (inV.mpr ⟨ne, l⟩)
      rwa [block_child t l ne p ((mem_tree ..).mpr ⟨l, anc_refl ..⟩)] at z
  · rintro ⟨h, k⟩
    refine ⟨la, ?_⟩
    intro x hx
    obtain ⟨ne, l⟩ := inV.mp hx
    by_cases above : Anc t a x
    · obtain ⟨b, v, bne, p⟩ := child_above t above ne
      have lb := (anc_le v).trans l
      rw [block_child t lb bne p ((mem_tree ..).mpr ⟨l, v⟩)]
      exact k b (child_mem.mpr ⟨⟨bne, lb⟩, p⟩)
    · have pos : 0 < a := by
        by_contra! z
        have e : a = 0 := by
          omega
        exact above (e ▸ root_anc t l)
      rw [block_top t pos l above, dif]
      omega

private def big {n} (t : History n) :=
    (range (n + 1)).filter (fun a ↦ n + 1 < 2 * (subtree t a).card)

private lemma big_mem {n} (t : History n) (a) :
    a ∈ big t ↔ a ≤ n ∧ n + 1 < 2 * (subtree t a).card := by
  simp [big]

private lemma big_root {n} (t : History n) : 0 ∈ big t :=
    (big_mem ..).mpr ⟨by omega, by rw [root_set, card_range]; omega⟩

/-- **One-based label of the rootward centroid.** The last index on the strict
majority chain is selected. The graph criterion below establishes that this picks
the earlier centroid in the two-centroid case.

Source: defined here for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public def label {n} (t : History n) := (big t).max' ⟨0, big_root t⟩ + 1

private def top {n} (t : History n) := (big t).max' ⟨0, big_root t⟩

private lemma top_big {n} (t : History n) : top t ∈ big t := max'_mem ..

private lemma top_le {n} (t : History n) : top t ≤ n := ((big_mem ..).mp (top_big t)).1

private lemma le_top {n} {t : History n} {a} (h : a ∈ big t) : a ≤ top t := le_max' _ _ h

private lemma top_cent {n} (t : History n) : IsCentroid t (top t) := by
  apply (balanced t (top_le t)).mpr
  refine ⟨((big_mem ..).mp (top_big t)).2.le, ?_⟩
  intro b hb
  obtain ⟨⟨ne, l⟩, p⟩ := child_mem.mp hb
  by_contra! h
  have q := le_top ((big_mem ..).mpr ⟨l, h⟩)
  have u := le_par t b
  omega

private lemma cent_le {n} (t : History n) {a} (h : IsCentroid t a) : top t ≤ a := by
  obtain ⟨size, small⟩ := (balanced t h.1).mp h
  have heavy := ((big_mem ..).mp (top_big t)).2
  by_contra! lt
  have hit := branch_order (t := t) lt.le (fun d ↦ by have z := separates d; omega)
  obtain ⟨b, v, ne, p⟩ := child_above t hit (by omega)
  have l := (anc_le v).trans (top_le t)
  have bound := small b (child_mem.mpr ⟨⟨ne, l⟩, p⟩)
  have sub := card_le_card (below v)
  omega

private lemma half_cent {n} (t : History n) {a} (le : a ≤ n) (h : 2 * (subtree t a).card = n + 1) :
    IsCentroid t a := by
  apply (balanced t le).mpr
  refine ⟨h.ge, ?_⟩
  intro b hb
  have p := (child_mem.mp hb).2
  have sub := card_le_card (below (p ▸ anc_step t b))
  omega

private lemma cent_class {n} (t : History n) {a} (le : a ≤ n) :
    IsCentroid t a ↔ a = top t ∨ 2 * (subtree t a).card = n + 1 := by
  constructor
  · intro h
    obtain ⟨u, _⟩ := (balanced t le).mp h
    rcases eq_or_lt_of_le u with e | lt
    · exact Or.inr e.symm
    · exact Or.inl (le_antisymm (le_top ((big_mem ..).mpr ⟨le, lt⟩)) (cent_le t h))
  · rintro (rfl | half)
    · exact top_cent t
    · exact half_cent t le half

private lemma strict_sub {n} {t : History n} {a b} (ab : Anc t a b) (le : a ≤ n) (ne : a ≠ b) :
    (subtree t b).card < (subtree t a).card := by
  have l := anc_le ab
  apply card_lt_card
  apply ssubset_of_subset_of_ne (below ab)
  intro e
  have m := (mem_tree t a a).mpr ⟨le, anc_refl ..⟩
  rw [← e] at m
  have r := anc_le ((mem_tree ..).mp m).2
  omega

private def halves {n} (t : History n) :=
    (range (n + 1)).filter (fun a ↦ 2 * (subtree t a).card = n + 1)

private lemma half_mem {n} {t : History n} {a} (h : a ∈ halves t) :
    0 < a ∧ a ≤ n ∧ 2 * (subtree t a).card = n + 1 := by
  obtain ⟨l, eq⟩ := mem_filter.mp h
  rw [mem_range] at l
  have z : a ≠ 0 := by
    rintro rfl
    rw [root_set, card_range] at eq
    omega
  exact ⟨by omega, by omega, eq⟩

private lemma half_unique {n} (t : History n) {a b} (ha : a ∈ halves t) (hb : b ∈ halves t) :
    a = b := by
  obtain ⟨apos, al, asize⟩ := half_mem ha
  obtain ⟨bpos, bl, bsize⟩ := half_mem hb
  by_contra ne
  by_cases d : Disjoint (subtree t a) (subtree t b)
  · have sub : subtree t a ∪ subtree t b ⊆ (range (n + 1)).erase 0 := by
      intro x hx
      rcases mem_union.mp hx with v | v
      · have l := anc_le ((mem_tree ..).mp v).2
        exact mem_erase.mpr ⟨by omega, pop t a v⟩
      · have l := anc_le ((mem_tree ..).mp v).2
        exact mem_erase.mpr ⟨by omega, pop t b v⟩
    have z := card_le_card sub
    rw [card_union_of_disjoint d, card_erase_of_mem (mem_range.mpr (Nat.zero_lt_succ _)),
      card_range] at z
    omega
  · rcases le_total a b with lt | lt
    · have z := strict_sub (branch_order lt d) al ne
      omega
    · have z := strict_sub (branch_order lt (fun q ↦ d q.symm)) bl (Ne.symm ne)
      omega
open scoped Classical in
private def cents {n} (t : History n) := (range (n + 1)).filter (IsCentroid t)

private lemma all_centroids {n} (t : History n) : cents t = insert (top t) (halves t) := by
  classical
  ext a
  rw [cents, mem_filter, mem_range, mem_insert]
  by_cases le : a ≤ n
  · rw [cent_class t le]
    simp [halves, le]
  · have ne : a ≠ top t := fun z ↦ le (z ▸ top_le t)
    simp [halves, ne, le]

private lemma top_not_half {n} (t : History n) : top t ∉ halves t := fun h ↦ by
  have u := (half_mem h).2.2
  have v := ((big_mem ..).mp (top_big t)).2
  omega

private lemma tie_iff {n} (t : History n) : 2 ≤ (cents t).card ↔ (halves t).Nonempty := by
  classical
  rw [all_centroids, card_insert_of_notMem (top_not_half t), ← card_pos]
  omega

private def gates {n} (t : History n) (k : ℕ) := (big t).filter (fun a ↦ k ≤ a ∧ parent t a < k)

private lemma gate_unique {n} (t : History n) {k a b} (ha : a ∈ gates t k) (hb : b ∈ gates t k) :
    a = b := by
  obtain ⟨ba, ka, pa⟩ := mem_filter.mp ha
  obtain ⟨bb, kb, pb⟩ := mem_filter.mp hb
  have sa := ((big_mem ..).mp ba).2
  have sb := ((big_mem ..).mp bb).2
  have meet : ¬ Disjoint (subtree t a) (subtree t b) := fun d ↦ by
    have z := separates d; omega
  by_contra ne
  rcases le_total a b with l | l
  · have z := anc_le ((recur t (Ne.symm ne)).mp (branch_order l meet))
    omega
  · have z := anc_le ((recur t ne).mp (branch_order l (fun d ↦ meet d.symm)))
    omega
-- Follow parents up the majority chain to its unique crossing of the index threshold.

private lemma gate_hit {n} (t : History n) {k} (pos : 0 < k) :
    k < label t ↔ (gates t k).Nonempty := by
  change k < top t + 1 ↔ _
  constructor
  · intro h
    have go (x : ℕ) (b : x ∈ big t) (l : k ≤ x) : (gates t k).Nonempty := by
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        by_cases p : parent t x < k
        · exact ⟨x, mem_filter.mpr ⟨b, l, p⟩⟩
        · have z := (big_mem ..).mp b
          have lt := lt_par t (by omega : 0 < x) z.1
          have inc := card_le_card (below (anc_step t x))
          exact ih _ lt ((big_mem ..).mpr ⟨by omega, by omega⟩) (by omega)
    exact go _ (top_big t) (by omega)
  · rintro ⟨x, h⟩
    obtain ⟨b, l, _⟩ := mem_filter.mp h
    have z := le_top b
    omega

private def extend (n : ℕ) : Fin (n + 1) × History n ≃ History (n + 1) :=
    Fin.snocEquiv (fun i : Fin (n + 1) ↦ Fin (i.val + 1))

private lemma old_par {n} (q : Fin (n + 1)) (t : History n) {x} (le : x ≤ n) :
    parent (extend n (q, t)) x = parent t x := by
  by_cases z : x = 0
  · subst x
    simp [parent]
  have p : 0 < x := by
    omega
  rw [parent, dite_eq_left ⟨p, by omega⟩, parent, dite_eq_left ⟨p, le⟩]
  change ((Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin (i.val + 1)) t q) (Fin.castSucc ⟨x - 1,
      by omega⟩)).val = _
  rw [Fin.snoc_castSucc]

private lemma last_par {n} (q : Fin (n + 1)) (t : History n) :
    parent (extend n (q, t)) (n + 1) = q.val := by
  rw [parent, dite_eq_left ⟨by omega, le_rfl⟩]
  change ((Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin (i.val + 1)) t q) (Fin.last n)).val = _
  rw [Fin.snoc_last]

private lemma old_anc {n} (q : Fin (n + 1)) (t : History n) {x a} (l : x ≤ n) :
    Anc (extend n (q, t)) a x ↔ Anc t a x := by
  have iter (j : ℕ) : (parent (extend n (q, t)))^[j] x = (parent t)^[j] x := by
    induction j with
    | zero =>
      rfl
    | succ j ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply', old_par q t ((iter_le t j x).trans l)]
  simp only [Anc, iter]

private lemma old_sub {n} (q : Fin (n + 1)) (t : History n) {a} (l : a ≤ n) :
    subtree (extend n (q, t)) a = (if q.val ∈ subtree t a then insert (n +
    1) (subtree t a) else subtree t a) := by
  have fresh : n + 1 ∉ subtree t a := fun h ↦ by
    have u := ((mem_tree ..).mp h).1; omega
  ext x
  by_cases same : x = n + 1
  · subst x
    rw [mem_tree, recur _ (by omega : n + 1 ≠ a), last_par, old_anc q t (by omega : q.val ≤ n)]
    by_cases p : q.val ∈ subtree t a
    · have u := ((mem_tree ..).mp p).2
      simp [p, u]
    · have no : ¬ Anc t a q.val := fun e ↦ p ((mem_tree ..).mpr ⟨by omega, e⟩)
      simp [p, no, fresh]
  · by_cases lx : x ≤ n
    · rw [mem_tree, old_anc q t lx]
      by_cases p : q.val ∈ subtree t a <;> simp [p, same, mem_tree, lx, show x ≤ n + 1 by omega]
    · have out : x ∉ subtree t a := fun h ↦ lx ((mem_tree ..).mp h).1
      have no : x ∉ subtree (extend n (q, t)) a := fun h ↦ by
        have w := ((mem_tree ..).mp h).1; omega
      by_cases p : q.val ∈ subtree t a <;> simp [p, same, no, out]

private lemma new_sub {n} (t : History n) : subtree t n = {n} := by
  ext x
  rw [mem_tree, mem_singleton]
  constructor
  · rintro ⟨l, h⟩
    have r := anc_le h
    omega
  · rintro rfl
    exact ⟨le_rfl, anc_refl ..⟩

private lemma card_hist (n : ℕ) : Fintype.card (History n) = n.factorial := by
  induction n with
  | zero =>
    simp [History]
  | succ n ih =>
    rw [← Fintype.card_congr (extend n), Fintype.card_prod, Fintype.card_fin, ih,
      Nat.factorial_succ]

private def count (n : ℕ) (P : History n → Prop) [DecidablePred P] := (univ.filter P).card

private def J (n r k h : ℕ) := count n (fun t ↦ parent t r < k ∧ h ≤ (subtree t r).card)

private lemma sum_extension {n} (F : History (n + 1) → ℕ) : ∑ t, F t = ∑ t : History n, ∑ q :
    Fin (n + 1), F (extend n (q, t)) := by
  rw [←(extend n).sum_comp F, Fintype.sum_prod_type, sum_comm]

private lemma restricted {n} (s : Finset ℕ) (sub : s ⊆ range (n + 1)) : ∑ q :
    Fin (n + 1), (if q.val ∈ s then 1 else 0) = s.card := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x ∈ s then 1 else 0), ← sum_filter]
  have e : (range (n + 1)).filter (fun x ↦ x ∈ s) = s := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ sub h))
  rw [e]
  simp
-- Only trees exactly one vertex below the size threshold can newly enter the event.

private lemma step_count {n r} (k h : ℕ) (l : r ≤ n) :
    J (n + 1) r k (h + 1) + h * J n r k (h + 1) = (n + 1) * J n r k (h + 1) + h * J n r k h := by
  simp only [J, count, card_filter, sum_extension (n := n)]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  let s := subtree t r
  have row (q : Fin (n + 1)) : (subtree (extend n (q, t)) r).card = s.card +
      if q.val ∈ s then 1 else 0 := by
    rw [old_sub q t l]
    by_cases b : q.val ∈ s
    · rw [ite_eq_left b, ite_eq_left b, card_insert_of_notMem (show n + 1 ∉ subtree t r from fun z ↦
          by have j := ((mem_tree ..).mp z).1; omega)]
    · rw [ite_eq_right b, ite_eq_right b, add_zero]
  simp_rw [old_par _ t l, row]
  change (∑ q : Fin (n + 1), if parent t r < k ∧ h + 1 ≤ s.card +
      (if q.val ∈ s then 1 else 0) then 1 else 0) + h * (if parent t r < k ∧ h + 1 ≤
      s.card then 1 else 0) = _
  by_cases p : parent t r < k
  · by_cases hi : h + 1 ≤ s.card
    · have all (q : Fin (n + 1)) : h + 1 ≤ s.card + (if q.val ∈ s then 1 else 0) :=
          Nat.le_trans hi (Nat.le_add_right ..)
      simp [s, p, hi, all, show h ≤ s.card by omega] at *
    · by_cases eq : h = s.card
      · have cmp (q : Fin (n + 1)) : h + 1 ≤ s.card + (if q.val ∈ s then 1 else 0) ↔ q.val ∈ s := by
          by_cases mem : q.val ∈ s <;> simp [mem, eq]
        change _ = (n + 1) * (if parent t r < k ∧ h + 1 ≤ s.card then 1 else 0) + h *
            (if parent t r < k ∧ h ≤ s.card then 1 else 0)
        simp only [p, true_and, hi, ite_false, cmp, show h ≤ s.card by omega, ite_true, mul_zero,
          add_zero, zero_add, mul_one]
        exact (restricted s (pop t r)).trans eq.symm
      · have low (q : Fin (n + 1)) : ¬ h + 1 ≤ s.card + (if q.val ∈ s then 1 else 0) := by
          split_ifs <;> omega
        change _ = (n + 1) * (if parent t r < k ∧ h + 1 ≤ s.card then 1 else 0) + h *
            (if parent t r < k ∧ h ≤ s.card then 1 else 0)
        simp [p, hi, low, show ¬ h ≤ s.card by omega]
  · simp [p]

private lemma newest_count {n k h} (lk : k ≤ n + 1) :
    J (n + 1) (n + 1) k h = (if h ≤ 1 then k * n.factorial else 0) := by
  unfold J count
  rw [card_filter, sum_extension]
  simp_rw [last_par, new_sub, card_singleton]
  by_cases small : h ≤ 1
  · simp only [small, and_true, ite_true]
    have z : ∑ q : Fin (n + 1), (if q.val < k then 1 else 0) = k := by
      have e := restricted (range k) (range_mono lk)
      simpa using e
    simp only [z, sum_const, card_univ, nsmul_eq_mul, card_hist]
    exact mul_comm ..
  · simp [small]

private lemma positive_size {n r} (t : History n) (hr : r ≤ n) : 0 < (subtree t r).card :=
    card_pos.mpr ⟨r, (mem_tree ..).mpr ⟨hr, anc_refl ..⟩⟩

private lemma edge_coef (m r : ℕ) : (m + 1) * m.choose r + r * (m + 1).choose r = (m + 1) * (m +
    1).choose r := by
  cases r with
  | zero =>
    simp
  | succ r =>
    rw [mul_comm (r + 1), ← Nat.add_one_mul_choose_eq m r, Nat.choose_succ_succ]
    ring

private lemma tail_count {n r k h} (pos : 1 ≤ r) (le : r ≤ n) (lk : k ≤ r) (h1 : 1 ≤ h) :
    J n r k h = k * (r - 1).factorial * (n - r).factorial * (n + 1 - h).choose r := by
  induction n, le using Nat.le_induction generalizing h with
  | base =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [newest_count lk]
    by_cases small : h ≤ 1
    · obtain rfl : h = 1 := by
        omega
      simp
    · simp [small, Nat.choose_eq_zero_of_lt (show b + 1 + 1 - h < b + 1 by omega)]
  | succ n le ih =>
    by_cases active : h ≤ n + 1
    · let m := n + 1 - h
      have um : n + 1 - (h - 1) = m + 1 := by
        dsimp [m]
        omega
      have vm : n + 1 + 1 - h = m + 1 := by
        dsimp [m]
        omega
      let u := k * (r - 1).factorial * (n - r).factorial
      have prev : (h - 1) * J n r k (h - 1) = (h - 1) * (u * (m + 1).choose r) := by
        by_cases one : h = 1
        · subst h
          simp
        · rw [ih (by omega : 1 ≤ h - 1), um]
      have d := step_count (r := r) k (h - 1) le
      rw [show h - 1 + 1 = h by omega, prev, ih h1] at d
      change J (n + 1) r k h + (h - 1) * (u * m.choose r) = (n + 1) * (u * m.choose r) + (h - 1) *
          (u * (m + 1).choose r) at d
      rw [vm, show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ, show k *
        (r - 1).factorial * ((n - r + 1) * (n - r).factorial) = u * (n - r + 1) by dsimp [u]; ring]
      have z := congrArg (Nat.cast (R := ℤ)) d
      have e := congrArg (Nat.cast (R := ℤ)) (edge_coef m r)
      apply Nat.cast_injective (R := ℤ)
      push_cast [Nat.cast_sub h1, Nat.cast_sub le] at z e ⊢
      have M : (m : ℤ) = n + 1 - h := by
        dsimp [m]
        push_cast [Nat.cast_sub active]
        ring
      linear_combination z + (u : ℤ) * e + (u : ℤ) * (((m + 1).choose r : ℤ) - (m.choose r : ℤ)) * M
    · have empty (t : History (n + 1)) : ¬ h ≤ (subtree t r).card := by
        have sub : subtree t r ⊆ (range (n + 1 + 1)).erase 0 := by
          intro x hx
          have l := anc_le ((mem_tree ..).mp hx).2
          exact mem_erase.mpr ⟨by omega, pop t r hx⟩
        have l := card_le_card sub
        rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range] at l
        omega
      simp [J, count, empty, Nat.choose_eq_zero_of_lt (show n + 1 + 1 - h < r by omega)]

private def q (n h r : ℕ) : ℝ := ((n + 1 - h).choose r : ℝ) / n.choose r

/-- **Uniform probability on recursive trees.** Each of the $n!$ parent-choice
histories on $n+1$ labels is equally likely.

Source: Frieze–Karoński (authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public def probability {n} (P : History n → Prop) := (Nat.card {t // P t} : ℝ) / n.factorial

private lemma pr {n} (P : History n → Prop) [DecidablePred P] :
    probability P = (count n P : ℝ) / n.factorial := by
  rw [probability, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma norm_count {n r k h} (pos : 1 ≤ r) (le : r ≤ n) (lk : k ≤ r) (h1 : 1 ≤ h) :
    (J n r k h : ℝ) / n.factorial = (k : ℝ) / r * q n h r := by
  rw [tail_count pos le lk h1]
  unfold q
  have e := Nat.choose_mul_factorial_mul_factorial le
  have f : r.factorial = r * (r - 1).factorial := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rfl
  have z : (n.factorial : ℝ) = (n.choose r : ℝ) * ((r : ℝ) * (r - 1).factorial) *
      (n - r).factorial := by
    exact_mod_cast (show n.factorial = n.choose r * (r * (r - 1).factorial) *
        (n - r).factorial by rw [← f, e])
  rw [z]
  push_cast
  have a : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos le)
  have b : (0 : ℝ) < r := Nat.cast_pos.mpr pos
  field_simp

private def halfSize (n : ℕ) := (n + 1) / 2 + 1

private lemma card_bit {s : Finset ℕ} (u : ∀ a ∈ s, ∀ b ∈ s, a = b) :
    s.card = (if s.Nonempty then 1 else 0) := by
  classical
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact card_eq_one.mpr ⟨a, by ext x; rw [mem_singleton]; exact ⟨fun hx ↦ u _ hx _ ha, fun e ↦
        e ▸ ha⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]

private lemma tail_nat {n k} (pos : 0 < k) :
    count n (fun t ↦ k < label t) = ∑ r ∈ Ico k (n + 1), J n r k (halfSize n) := by
  classical
  let U := Ico k (n + 1)
  have row (t : History n) : (if k < label t then 1 else 0) = ∑ r ∈ U, if parent t r < k ∧
      halfSize n ≤ (subtree t r).card then 1 else 0 := by
    have card := card_bit (s := gates t k) (fun _ a _ b ↦ gate_unique t a b)
    have eq : gates t k = U.filter (fun r ↦ parent t r < k ∧ halfSize n ≤ (subtree t r).card) := by
      ext r
      constructor
      · intro z
        obtain ⟨m, kr, p⟩ := mem_filter.mp z
        obtain ⟨l, sz⟩ := (big_mem ..).mp m
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨kr, by omega⟩, p, by dsimp [halfSize]; omega⟩
      · intro z
        obtain ⟨mem, p, sz⟩ := mem_filter.mp z
        obtain ⟨kr, l⟩ := mem_Ico.mp mem
        dsimp [halfSize] at sz
        exact mem_filter.mpr ⟨(big_mem ..).mpr ⟨by omega, by omega⟩, kr, p⟩
    simp only [← gate_hit t pos] at card
    rw [← card, eq, card_filter]
  rw [count, card_filter, sum_congr rfl (fun t _ ↦ row t), sum_comm]
  apply sum_congr rfl
  intro r _
  rw [J, count, card_filter]

private lemma tail {n k} (pos : 0 < k) :
    probability (fun t : History n ↦ k < label t) = ∑ r ∈ Ico k (n + 1), (k : ℝ) / r *
    q n (halfSize n) r := by
  rw [pr, tail_nat pos, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro r hr
  obtain ⟨l, u⟩ := mem_Ico.mp hr
  exact norm_count (by omega) (by omega) l (by unfold halfSize; omega)

private lemma marginal {n r h} (pos : 1 ≤ r) (le : r ≤ n) (h1 : 1 ≤ h) :
    probability (fun t : History n ↦ h ≤ (subtree t r).card) = q n h r := by
  have eq : count n (fun t ↦ h ≤ (subtree t r).card) = J n r r h := by
    unfold J count
    congr 1
    apply filter_congr
    intro t _
    simp [lt_par t pos le]
  rw [pr, eq, norm_count pos le le_rfl h1, div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma q_dual {n h r} (le : r ≤ n) (lo : 1 ≤ h) (hi : h ≤ n + 1) :
    q n h r = ((n - r).choose (h - 1) : ℝ) / n.choose (h - 1) := by
  let j := h - 1
  have jle : j ≤ n := by
    dsimp [j]
    omega
  have diff : n + 1 - h = n - j := by
    dsimp [j]
    omega
  unfold q
  rw [diff]
  change ((n - j).choose r : ℝ) / n.choose r = ((n - r).choose j : ℝ) / n.choose j
  have a : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos le)
  have b : (0 : ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos jle)
  rw [div_eq_div_iff a.ne' b.ne']
  have A := Nat.choose_mul (n := n) (k := j + r) (s := j) (by omega)
  have B := Nat.choose_mul (n := n) (k := j + r) (s := r) (by omega)
  rw [Nat.add_sub_cancel_left] at A
  rw [Nat.add_sub_cancel] at B
  rw [Nat.choose_symm_add] at A
  exact_mod_cast (show (n - j).choose r * n.choose j = (n - r).choose j *
      n.choose r by rw [mul_comm _ (n.choose j), ← A, mul_comm _ (n.choose r), ← B])

private lemma hockey (n j : ℕ) : (∑ r ∈ range n, r.choose j) = n.choose (j + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    exact add_comm ..

private lemma sum_q {n h} (lo : 1 ≤ h) (hi : h ≤ n + 1) :
    ∑ r ∈ range (n + 1), q n h r = (n + 1 : ℝ) / h := by
  rw [sum_congr (s₁ := range (n + 1)) rfl
    (fun r hr ↦ q_dual (n := n) (Nat.le_of_lt_succ (mem_range.mp hr)) lo hi),
    ← sum_div, ← Nat.cast_sum]
  rw [show (∑ r ∈ range (n + 1), (n - r).choose (h - 1)) = ∑ r ∈ range (n + 1),
    r.choose (h - 1) from by simpa only [Nat.add_sub_cancel] using (sum_range_reflect (fun r ↦
    r.choose (h - 1)) (n + 1))]
  rw [hockey]
  have e := Nat.add_one_mul_choose_eq n (h - 1)
  rw [show h - 1 + 1 = h by omega] at e ⊢
  have z := congrArg (Nat.cast (R := ℝ)) e
  push_cast at z
  have a : (0 : ℝ) < n.choose (h - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have b : (0 : ℝ) < h := Nat.cast_pos.mpr lo
  apply (div_eq_div_iff a.ne' b.ne').mpr
  linear_combination - z

private lemma expected_large {n h} (lo : 1 ≤ h) (hi : h ≤ n + 1) :
    ∑ r ∈ range (n + 1), probability (fun t : History n ↦ h ≤ (subtree t r).card) = (n + 1 : ℝ) /
    h := by
  rw [← sum_q lo hi]
  apply sum_congr rfl
  intro r hr
  by_cases z : r = 0
  · subst r
    have e : count n (fun t ↦ h ≤ (subtree t 0).card) = n.factorial := by
      simp only [count, root_set, card_range, hi, filter_true_of_mem (fun _ _ ↦ trivial), card_univ,
        card_hist]
    rw [pr, e]
    simp [q, Nat.factorial_ne_zero]
  · exact marginal (by omega) (by have u := mem_range.mp hr; omega) lo

private lemma tie_prob (m : ℕ) : probability (fun t : History (2 * m + 1) ↦ 2 ≤ (cents t).card) =
    (2 * m + 2 : ℝ) / ((m + 1 : ℝ) * (m + 2)) := by
  classical
  let n := 2 * m + 1
  let a := m + 1
  have H1 : 1 ≤ a := by
    dsimp [a]
    omega
  have H2 : a + 1 ≤ n + 1 := by
    dsimp [n, a]
    omega
  have eq : count n (fun t ↦ 2 ≤ (cents t).card) + ∑ r ∈ range (n + 1), count n (fun t ↦ a + 1 ≤
      (subtree t r).card) = ∑ r ∈ range (n + 1), count n (fun t ↦ a ≤ (subtree t r).card) := by
    simp only [count, card_filter]
    rw [sum_comm (s := range (n + 1)), ← sum_add_distrib, sum_comm (s := range (n + 1))]
    apply sum_congr rfl
    intro t _
    have b := card_bit (s := halves t) (fun _ v _ w ↦ half_unique t v w)
    simp only [← tie_iff t] at b
    change _ + _ = _
    rw [← b, halves, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    dsimp [n, a]
    split_ifs <;> omega
  have z := congrArg (fun k : ℕ ↦ (k : ℝ) / n.factorial) eq
  push_cast at z
  rw [add_div, sum_div, sum_div] at z
  have paper (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ n + 1) :
      (∑ r ∈ range (n + 1), (count n (fun t ↦ b ≤ (subtree t r).card) : ℝ) / n.factorial) = (n +
      1 : ℝ) / b := by
    simp_rw [← pr]
    exact expected_large lo hi
  rw [paper _ (by omega) H2, paper _ H1 (by omega), ← pr] at z
  change probability (fun t : History n ↦ 2 ≤ (cents t).card) = _
  dsimp [n, a] at z
  push_cast at z
  have A : (0 : ℝ) < m + 1 := by
    positivity
  have B : (0 : ℝ) < m + 2 := by
    positivity
  apply (eq_div_iff (by positivity)).mpr
  field_simp at z
  linear_combination z

private def Q (n r : ℕ) := q n (halfSize n) r

private lemma Q_choose (n r : ℕ) : Q n r = ((n / 2).choose r : ℝ) / n.choose r := by
  unfold Q q halfSize
  rw [show n + 1 - ((n + 1) / 2 + 1) = n / 2 by omega]

private lemma Q_fall (n r : ℕ) : Q n r = (((n / 2).descFactorial r : ℕ) : ℝ) /
    n.descFactorial r := by
  rw [Q_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_div_mul_left _ _ (show (r.factorial : ℝ) ≠ 0 by positivity)]

private lemma Q_step (n r : ℕ) : Q n (r + 1) = Q n r * ((n / 2 - r : ℕ) : ℝ) / (n - r : ℕ) := by
  rw [Q_fall, Q_fall, Nat.descFactorial_succ, Nat.descFactorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma Q_nonneg (n r : ℕ) : 0 ≤ Q n r := by
  rw [Q_choose]
  positivity

private lemma Q_bound (n r : ℕ) : Q n r ≤ (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero =>
    simp [Q_choose]
  | succ r ih =>
    rw [Q_step, pow_succ, mul_div_assoc]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    by_cases le : r < n
    · rw [div_le_iff₀ (by exact_mod_cast (show 0 < n - r by omega))]
      have e : 2 * (n / 2 - r) ≤ n - r := by
        omega
      have e' : ((2 * (n / 2 - r) : ℕ) : ℝ) ≤ (n - r : ℕ) := Nat.cast_le.mpr e
      push_cast at e'
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ r)]
      norm_num

private lemma Q_scarce {n r} (lt : n < r) : Q n r = 0 := by
  rw [Q_choose, Nat.choose_eq_zero_of_lt lt]
  simp

private lemma halving : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have small : Tendsto (fun n : ℕ ↦ ((n%2 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ by positivity) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show n%2 ≤ 1 by omega)
  have z := ((tendsto_const_nhds (x := (1 : ℝ))).sub small).div_const 2
  norm_num only [sub_zero] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e : 2 * (n / 2) + n%2 = n := by
    omega
  have eq := congrArg (Nat.cast (R := ℝ)) e
  push_cast at eq
  have p : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith

private lemma Q_limit (r : ℕ) : Tendsto (fun n ↦ Q n r) atTop (𝓝 ((1 / 2 : ℝ) ^ r)) := by
  induction r with
  | zero =>
    simp [Q_choose]
  | succ r ih =>
    have sc := tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)
    have z := (ih.mul (halving.sub sc)).div ((tendsto_const_nhds (x :=
        (1 : ℝ))).sub sc) (by norm_num)
    simp only [sub_zero, div_one, ← pow_succ] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (2 * r + 2)] with n hn
    rw [Q_step, Nat.cast_sub (show r ≤ n / 2 by omega), Nat.cast_sub (show r ≤ n by omega)]
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have d : (n : ℝ) ≠ r := by
      exact_mod_cast (show n ≠ r by omega)
    change Q n r * (((n / 2 : ℕ) : ℝ) / n - (r : ℝ) / n) / (1 - (r : ℝ) / n) = _
    rw [← sub_div, show (1 : ℝ) - (r : ℝ) / n = (n - r) / n by field_simp]
    field_simp

private def weight (k i : ℕ) := (k : ℝ) / ((k : ℝ) + i)

private lemma weight_bd (k i : ℕ) : 0 ≤ weight k i ∧ weight k i ≤ 1 := by
  unfold weight
  constructor
  · positivity
  · by_cases zero : k + i = 0
    · obtain rfl : k = 0 := by
        omega
      simp
    · apply (div_le_one (by exact_mod_cast (show 0 < k + i by omega))).mpr
      linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma wt (i : ℕ) : Tendsto (fun k ↦ weight k i) atTop (𝓝 1) := by
  have v := tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
  have z := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x :=
      (1 : ℝ))).add v) (by norm_num)
  norm_num at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  unfold weight
  have p : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change 1 / (1 + (i : ℝ) / k) = _
  field_simp

private def L (k : ℕ) := ∑' i : ℕ, weight k i * (1 / 2 : ℝ) ^ (k + i)

private lemma tail_series {k} (pos : 0 < k) (n : ℕ) :
    probability (fun t : History n ↦ k < label t) = ∑' i : ℕ, weight k i * Q n (k + i) := by
  rw [tail pos, tsum_eq_sum (s := range (n + 1 - k)) (fun i hi ↦ by rw [Q_scarce (show n < k +
    i by rw [mem_range] at hi; omega), mul_zero])]
  rw [Finset.sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold weight Q
  push_cast
  rfl

private lemma geo : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_norm_lt_one (by norm_num)

private lemma limit_tail {k} (pos : 0 < k) :
    Tendsto (fun n ↦ probability (fun t : History n ↦ k < label t)) atTop (𝓝 (L k)) := by
  simp_rw [tail_series pos]
  apply tendsto_tsum_of_dominated_convergence geo
  · intro i
    exact (Q_limit (k + i)).const_mul _
  · apply Eventually.of_forall
    intro n i
    have a := (weight_bd k i).1
    have b := (weight_bd k i).2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg a (Q_nonneg ..))]
    apply (mul_le_mul b (Q_bound ..) (Q_nonneg ..) zero_le_one).trans
    rw [one_mul, pow_add]
    apply mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma sharp_tail : Tendsto (fun k ↦ L k / (1 / 2 : ℝ) ^ k) atTop (𝓝 2) := by
  have z : Tendsto (fun k ↦ ∑' i : ℕ, weight k i * (1 / 2 : ℝ) ^ i) atTop (𝓝 (∑' i : ℕ, (1 /
      2 : ℝ) ^ i)) := by
    apply tendsto_tsum_of_dominated_convergence geo
    · intro i
      simpa using (wt i).mul_const ((1 / 2 : ℝ) ^ i)
    · apply Eventually.of_forall
      intro k i
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_bd ..).1 (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (weight_bd ..).2
  have s := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).tsum_eq
  have total : (∑' i : ℕ, (1 / 2 : ℝ) ^ i) = 2 := by
    rw [s]
    norm_num
  rw [total] at z
  apply z.congr
  intro k
  unfold L
  have eq (i : ℕ) : weight k i * (1 / 2 : ℝ) ^ (k + i) = (weight k i * (1 / 2 : ℝ) ^ i) * (1 /
      2 : ℝ) ^ k := by
    rw [pow_add]
    ring
  simp_rw [eq]
  rw [tsum_mul_right, mul_div_cancel_right₀ _ (by positivity)]

private lemma L_one : L 1 = Real.log 2 := by
  have z := (Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).tsum_eq
  norm_num only [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at z
  rw [one_div, Real.log_inv, neg_neg] at z
  rw [← z]
  apply tsum_congr
  intro i
  unfold weight
  push_cast
  rw [add_comm 1 i, add_comm (1 : ℝ) i]
  ring

private def E (n : ℕ) := (∑ t : History n, (label t : ℝ)) / (n.factorial : ℝ)

private lemma law_sum {n} (A : ℕ → History n → Prop) [∀ i, DecidablePred (A i)] (s : Finset ℕ) :
    ∑ i ∈ s, probability (A i) = (∑ t : History n, ∑ i ∈ s, if A i t then (1 : ℝ) else 0) /
    n.factorial := by
  simp_rw [pr, count, card_filter]
  rw [← sum_div, sum_comm]
  push_cast
  rfl

private lemma label_range {n} (t : History n) : 1 ≤ label t ∧ label t ≤ n + 1 := by
  change 1 ≤ top t + 1 ∧ top t + 1 ≤ n + 1
  have l := top_le t
  omega

private lemma mean_tail (n : ℕ) : E n = ∑ k ∈ range (n + 1), probability (fun t : History n ↦
    k < label t) := by
  rw [law_sum]
  unfold E
  apply congrArg (fun x : ℝ ↦ x / (n.factorial : ℝ))
  apply sum_congr rfl
  intro t _
  have eq : (range (n + 1)).filter (fun k ↦ k < label t) = range (label t) := by
    ext k
    rw [mem_filter, mem_range, mem_range]
    have b := (label_range t).2
    omega
  rw [← sum_filter, sum_const, eq, card_range, nsmul_eq_mul, mul_one]

private lemma total_prob {n} (P : History n → Prop) (yes : ∀ t, P t) : probability P = 1 := by
  classical
  rw [pr, count, filter_true_of_mem (fun t _ ↦ yes t), card_univ, card_hist,
    div_self (by positivity)]

private lemma root_prob (n : ℕ) : probability (fun t : History n ↦ label t = 1) = 1 - probability
    (fun t : History n ↦ 1 < label t) := by
  have z : count n (fun t ↦ label t = 1) + count n (fun t ↦ 1 < label t) = n.factorial := by
    rw [count, count, card_filter, card_filter, ← sum_add_distrib]
    have row (t : History n) (_ : t ∈ univ) :
        (if label t = 1 then 1 else 0) + (if 1 < label t then 1 else 0) = 1 := by
      have l := (label_range t).1
      split_ifs <;> omega
    rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_one, card_univ, card_hist]
    rfl
  rw [pr, pr]
  have e := congrArg (Nat.cast (R := ℝ)) z
  push_cast at e
  field_simp
  linarith

private lemma triangle (r : ℕ) : (∑ k ∈ range (r + 1), (k : ℝ)) = (r : ℝ) * (r + 1) / 2 := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring
-- Sum the tail in the opposite order: at fixed index r the prefix weights are 1 through r.

private lemma mean_weighted (n : ℕ) :
    E n = 1 / 2 + (∑ r ∈ range (n + 1), ((r : ℝ) + 1) * Q n r) / 2 := by
  rw [mean_tail, sum_range_succ', total_prob (fun t : History n ↦ 0 < label t) (fun t ↦
    (label_range t).1)]
  have row (k : ℕ) : probability (fun t : History n ↦ k + 1 < label t) = ∑ r ∈ range (n + 1), if k +
      1 ≤ r then ((k + 1 : ℕ) : ℝ) / r * Q n r else 0 := by
    rw [tail (by omega : 0 < k + 1), ← sum_filter]
    have eq : (range (n + 1)).filter (fun r ↦ k + 1 ≤ r) = Ico (k + 1) (n + 1) := by
      ext r
      simp only [mem_filter, mem_Ico, mem_range]
      tauto
    rw [eq]
    rfl
  simp_rw [row]
  rw [sum_comm]
  have col (r) (hr : r ∈ range (n + 1)) :
      (∑ k ∈ range n, if k + 1 ≤ r then ((k + 1 : ℕ) : ℝ) / r * Q n r else 0) = (if r =
      0 then 0 else ((r : ℝ) + 1) * Q n r / 2) := by
    by_cases zero : r = 0
    · subst r
      simp
    · rw [ite_eq_right zero, ← sum_filter]
      have eq : (range n).filter (fun k ↦ k + 1 ≤ r) = range r := by
        ext k
        rw [mem_filter, mem_range, mem_range]
        have b := mem_range.mp hr
        omega
      rw [eq, ← sum_mul, ← sum_div]
      have sum := triangle r
      rw [sum_range_succ'] at sum
      push_cast at sum ⊢
      simp only [add_zero] at sum
      rw [sum]
      have p : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr zero
      field_simp
  rw [sum_congr rfl col, sum_range_succ', sum_range_succ' (f := fun r ↦ ((r : ℝ) + 1) * Q n r)]
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, Nat.cast_zero, zero_add, one_mul, Q_choose,
    Nat.choose_zero_right, Nat.cast_one, div_one]
  rw [← sum_div]
  ring

private lemma weighted_hockey (n j : ℕ) :
    ∑ r ∈ range (n + 1), (r + 1) * (n - r).choose j = (n + 2).choose (j + 2) := by
  have flip := sum_range_reflect (fun r ↦ (n - r + 1) * r.choose j) (n + 1)
  simp only [Nat.add_sub_cancel] at flip
  have eq (r) (hr : r ∈ range (n + 1)) : n - (n - r) + 1 = r + 1 := by
    have l := mem_range.mp hr
    omega
  rw [sum_congr rfl (fun r hr ↦ congrArg (fun v ↦ v * (n - r).choose j) (eq r hr).symm), flip]
  have row (r : ℕ) (hr : r ∈ range (n + 1)) :
      (n - r + 1) * r.choose j = ∑ i ∈ range (n + 1), if r ≤ i then r.choose j else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have eq : (range (n + 1)).filter (fun i ↦ r ≤ i) = Ico r (n + 1) := by
      ext
      simp [and_comm]
    rw [eq, Nat.card_Ico]
    congr 1
    change n - r + 1 = n + 1 - r
    have l := mem_range.mp hr
    omega
  rw [sum_congr rfl row, sum_comm]
  have col (i) (hi : i ∈ range (n + 1)) :
      (∑ r ∈ range (n + 1), if r ≤ i then r.choose j else 0) = (i + 1).choose (j + 1) := by
    rw [← sum_filter]
    have eq : (range (n + 1)).filter (fun r ↦ r ≤ i) = range (i + 1) := by
      ext r
      rw [mem_filter, mem_range, mem_range]
      have b := mem_range.mp hi
      omega
    rw [eq, hockey]
  rw [sum_congr rfl col, ← hockey (n + 2) (j + 1), sum_range_succ' (f := fun r ↦ r.choose (j +
    1)) (n + 1)]
  simp

private lemma mean_exact (n : ℕ) : E n = 1 / 2 + (n + 1 : ℝ) * (n + 2) / (2 * (halfSize n : ℝ) *
    (halfSize n + 1 : ℝ)) := by
  let h := halfSize n
  have lo : 1 ≤ h := by
    dsimp [h, halfSize]
    omega
  have hi : h ≤ n + 1 := by
    dsimp [h, halfSize]
    omega
  have z (r) (hr : r ∈ range (n + 1)) :
      ((r : ℝ) + 1) * Q n r = (((r + 1) * (n - r).choose (h - 1) : ℕ) : ℝ) / n.choose (h - 1) := by
    unfold Q
    rw [q_dual (by have b := mem_range.mp hr; omega) lo hi]
    push_cast
    ring
  rw [mean_weighted, sum_congr rfl z, ← sum_div, ← Nat.cast_sum, weighted_hockey, show h - 1 + 2 =
    h + 1 by omega]
  have f := Nat.add_one_mul_choose_eq n (h - 1)
  rw [show h - 1 + 1 = h by omega] at f
  have g := Nat.add_one_mul_choose_eq (n + 1) h
  have F := congrArg (Nat.cast (R := ℝ)) f
  have G := congrArg (Nat.cast (R := ℝ)) g
  push_cast at F G
  have hb : (0 : ℝ) < h := Nat.cast_pos.mpr lo
  have bp : (0 : ℝ) < n.choose (h - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  change _ = 1 / 2 + (n + 1 : ℝ) * (n + 2) / (2 * (h : ℝ) * (h + 1))
  field_simp
  linear_combination - (n + 2 : ℝ) * F - (h : ℝ) * G

private lemma mean_limit : Tendsto E atTop (𝓝 (5 / 2)) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hmain : Tendsto (fun n : ℕ ↦ (halfSize n : ℝ) / (n + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have u := (halving.comp (tendsto_add_atTop_nat 1)).add (inv.comp (tendsto_add_atTop_nat 1))
    norm_num at u
    apply u.congr
    intro n
    unfold halfSize
    push_cast
    ring
  have tiny := inv.comp (tendsto_add_atTop_nat 1)
  have hn := (tendsto_const_nhds (x := (1 : ℝ))).add tiny
  have hd := hmain.add tiny
  have z := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hn.div ((hmain.const_mul 2).mul hd)
      (by norm_num))
  norm_num at z
  apply z.congr
  intro n
  rw [mean_exact]
  have h : (0 : ℝ) < halfSize n := Nat.cast_pos.mpr (by unfold halfSize; omega)
  field_simp
  ring

private theorem tree_graph {n} (t : History n) : (graphOn t (range (n + 1))).IsTree := by
  classical
  let s := range (n + 1)
  let G := graphOn t s
  let root : ↥s := ⟨0, mem_range.mpr (by omega)⟩
  have up (x : s) : G.Reachable x root := by
    obtain ⟨x, h⟩ := x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases z : x = 0
      · subst x
        exact .refl _
      · have lt := lt_par t (by omega : 0 < x) (by have e := mem_range.mp h; omega)
        let y : s := ⟨parent t x, mem_range.mpr (lt.trans (mem_range.mp h))⟩
        have edge : G.Adj ⟨x, h⟩ y := ⟨fun e ↦ lt.ne (congrArg Subtype.val e).symm, Or.inl rfl⟩
        exact edge.reachable.trans (ih _ lt y.2)
  have non : Nonempty ↥s := ⟨root⟩
  have con : G.Connected := ⟨fun x y ↦ (up x).trans (up y).symm⟩
  let D := s.erase 0
  let e (x : ↥D) : Sym2 ↥s := Sym2.mk ⟨x.val, (mem_erase.mp x.2).2⟩ ⟨parent t x.val,
      mem_range.mpr ((le_par t x.val).trans_lt (mem_range.mp (mem_erase.mp x.2).2))⟩
  have onto : G.edgeFinset ⊆ univ.image e := by
    intro p hp
    induction p using Sym2.inductionOn with
    | _ u v =>
      have h := (show G.Adj u v from mem_edgeFinset.mp hp)
      rcases h.2 with a | a
      · have ne : u.val ≠ 0 := by
          intro z
          have q : parent t u.val = u.val := by
            simp [z, parent]
          exact h.1 (Subtype.ext (q.symm.trans a))
        exact mem_image.mpr ⟨⟨u.val, mem_erase.mpr ⟨ne, u.2⟩⟩, mem_univ _,
            by dsimp [e]; congr 1; exact Subtype.ext a⟩
      · have ne : v.val ≠ 0 := by
          intro z
          have q : parent t v.val = v.val := by
            simp [z, parent]
          exact h.1 (Subtype.ext (a.symm.trans q))
        exact mem_image.mpr ⟨⟨v.val, mem_erase.mpr ⟨ne, v.2⟩⟩, mem_univ _,
            by rw [Sym2.eq_swap]; dsimp [e]; congr 1; exact Subtype.ext a⟩
  have bd := (card_le_card onto).trans (card_image_le ..)
  rw [card_univ, Fintype.card_coe, card_erase_of_mem root.2, card_range] at bd
  change G.IsTree
  apply isTree_iff_connected_and_card.mpr
  refine ⟨con, le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, card_edgeSet]
  change G.edgeFinset.card + 1 ≤ (range (n + 1)).card
  rw [card_range]
  omega

/-- **The graph is a tree.** The parent-choice representation is connected and has
no undirected cycles, including at the singleton boundary.

Source: Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified) for the model. -/
public theorem isTree {n} (t : History n) : (graphOn t (range (n + 1))).IsTree := tree_graph t

/-- **Majority-chain algorithm.** Maximize the birth index over subtrees strictly
larger than half the population, then convert to a one-based label.

Source: derived for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public theorem majority_label {n} (t : History n) :
    label t = ((range (n + 1)).filter (fun a ↦ n + 1 < 2 * (subtree t a).card)).sup id + 1 := by
  change top t + 1 = (big t).sup id + 1
  congr 1
  apply le_antisymm
  · exact le_sup (f := id) (top_big t)
  · exact Finset.sup_le (fun x hx ↦ le_top hx)

/-- **Centroid test by branch size.** When deleting a vertex, its parent-side component
is the complement of its subtree (empty at the root). Each other component is the full
subtree of one child. Checking these sizes tests the graph centroid condition.

Source: derived here for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public theorem deletion_criterion {n} (t : History n) {a} (ha : a ≤ n) :
    IsCentroid t a ↔ n + 1 ≤ 2 * (subtree t a).card ∧
      ∀ b ≤ n, b ≠ a → parent t b = a → 2 * (subtree t b).card ≤ n + 1 := by
  rw [balanced t ha]; apply and_congr_right; intro _; constructor
  · intro h b hb ne eq; exact h b (child_mem.mpr ⟨⟨ne, hb⟩, eq⟩)
  · intro h b eb; obtain ⟨⟨ne, hb⟩, eq⟩ := child_mem.mp eb; exact h b hb ne eq

/-- **Rootward graph centroid.** The selected index is a centroid in the vertex-deletion
sense and is an ancestor of every centroid. It therefore selects the earlier label in a tie.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem rootward {n} (t : History n) :
    IsCentroid t (label t - 1) ∧ ∀ a, IsCentroid t a → ∃ j : ℕ, (parent t)^[j] a = label t - 1 := by
  change IsCentroid t (top t + 1 - 1) ∧ _
  rw [Nat.add_sub_cancel]
  refine ⟨top_cent t, fun a h ↦ ?_⟩
  change Anc t (top t) a
  have heavy := ((big_mem ..).mp (top_big t)).2
  have sz := ((balanced t h.1).mp h).1
  exact branch_order (cent_le t h) (fun d ↦ by have u := separates d; omega)

/-- **When the graph has two centroids.** The selected centroid is unique unless a
nonroot descendant subtree has exactly half the population; there is at most one such subtree.

Source: derived for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public theorem centroid_cases {n} (t : History n) {a} (ha : a ≤ n) :
    (IsCentroid t a ↔ a + 1 = label t ∨ 2 * (subtree t a).card = n + 1) ∧
      ∀ b ≤ n, 2 * (subtree t a).card = n + 1 → 2 * (subtree t b).card = n + 1 → a = b := by
  refine ⟨?_, fun b hb sa sb ↦ half_unique t (mem_filter.mpr ⟨mem_range.mpr (by omega),
      sa⟩) (mem_filter.mpr ⟨mem_range.mpr (by omega), sb⟩)⟩
  change IsCentroid t a ↔ a + 1 = top t + 1 ∨ _
  rw [Nat.add_right_cancel_iff]
  exact cent_class t ha

/-- **Joint parent and subtree threshold.** A nonroot vertex of index $r$ chooses
among $r$ older labels. Its eventual subtree size is independent of which of these
labels it chose, with an explicit binomial-ratio tail.

Source: derived here for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem parent_subtree_tail {n r k h} (hr : 1 ≤ r) (le : r ≤ n) (hk : k ≤ r) (hh : 1 ≤ h) :
    probability (fun t : History n ↦ parent t r < k ∧ h ≤ (subtree t r).card) =
      (k : ℝ) / r * ((n + 1 - h).choose r : ℝ) / n.choose r := by
  rw [pr]
  have z := norm_count hr le hk hh
  unfold J q at z
  rw [z]
  ring

/-- **Exact tail of the birth label.** For a prefix of $k$ labels, the selected
centroid is later exactly when a single strict-majority subtree crosses the prefix
boundary. The parent must be in the prefix, not just any ancestor.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem label_tail {n k} (hk : 0 < k) :
    probability (fun t : History n ↦ k < label t) =
      ∑ r ∈ Ico k (n + 1), (k : ℝ) / r * (((n / 2).choose r : ℝ) / n.choose r) := by
  rw [tail hk]
  exact sum_congr rfl (fun r _ ↦ congrArg _ (Q_choose n r))

open scoped Classical in
/-- **Number of centroids.** Count all vertices satisfying the deletion-component
condition before choosing the rootward one.

Source: defined for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public def centroidCount {n} (t : History n) := ((range (n + 1)).filter (IsCentroid t)).card

/-- **One or two centroids.** A half-size subtree gives exactly one further centroid,
not an arbitrary multiplicity. The rule tests all birth indices in the actual tree.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem centroid_count {n} (t : History n) :
    centroidCount t = 1 +
      if ((range (n + 1)).filter (fun a ↦ 2 * (subtree t a).card = n + 1)).Nonempty
      then 1 else 0 := by
  classical
  change (cents t).card = 1 + if (halves t).Nonempty then 1 else 0
  rw [all_centroids, card_insert_of_notMem (top_not_half t), card_bit (fun _ ha _ hb ↦
    half_unique t ha hb), add_comm]

/-- **Parity and ties.** For odd population size there are no ties. On $2m+2$
vertices the probability of two centroids is $4/(2m+4)$.

Source: derived for the random tree of Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem tie_law (m : ℕ) :
    (∀ t : History (2 * m), centroidCount t = 1) ∧
    probability (fun t : History (2 * m + 1) ↦ centroidCount t = 2) = 4 / (2 * m + 4 : ℝ) := by
  classical
  constructor
  · intro t
    change (cents t).card = 1
    apply card_eq_one.mpr
    refine ⟨top t, ?_⟩
    ext a
    rw [cents, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨l, h⟩
      rcases (cent_class t (by omega)).mp h with e | e
      · exact e
      · omega
    · rintro rfl
      exact ⟨by have l := top_le t; omega, top_cent t⟩
  · have eq (t : History (2 * m + 1)) : centroidCount t = 2 ↔ 2 ≤ centroidCount t := by
      rw [centroid_count]; split_ifs <;> decide
    simp_rw [eq]
    change probability (fun t : History (2 * m + 1) ↦ 2 ≤ (cents t).card) = _
    rw [tie_prob]
    have a : (0 : ℝ) < m + 1 := by
      positivity
    field_simp
    ring

/-- **Limiting tail series for positive thresholds.** For $k\ge 1$ the limiting chance that
the one-based label exceeds $k$ is $k$ times the tail of the logarithmic series at one half.
At zero this formula evaluates to zero, whereas the label always exceeds zero.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public def tailSeries (k : ℕ) : ℝ := ∑' i : ℕ, ((k : ℝ) / (k + i)) * (1 / 2 : ℝ) ^ (k + i)

/-- **Limit law and its sharp tail.** First let the population grow for fixed $k$;
then as $k$ grows the limiting tail is equivalent to $2^{1-k}$.

Source: derived here for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem limit_law :
    (∀ k > 0, Tendsto (fun n ↦ probability (fun t : History n ↦ k < label t))
      atTop (𝓝 (tailSeries k))) ∧
    Tendsto (fun k ↦ tailSeries k / (1 / 2 : ℝ) ^ k) atTop (𝓝 2) :=
  ⟨fun _ h ↦ limit_tail h, sharp_tail⟩

/-- **Root probability.** The chance that the root is selected tends to $1-\log 2$.
The statement is about the rootward tie rule.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem root_limit :
    Tendsto (fun n ↦ probability (fun t : History n ↦ label t = 1)) atTop (𝓝 (1 - Real.log 2)) := by
  simp_rw [root_prob]
  have e := (tendsto_const_nhds (x := (1 : ℝ))).sub (limit_tail (k := 1) (by decide))
  simpa only [L_one] using e

/-- **Mean birth label.** Average over the actual finite uniform parent tables.

Source: derived for the Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 model (not read; unverified). -/
public def meanLabel (n : ℕ) := (∑ t : History n, (label t : ℝ)) / (n.factorial : ℝ)

/-- **Exact and limiting mean.** With $N=n+1$ vertices and $h=\lfloor N/2\rfloor+1$,
the mean label is $1/2+N(N+1)/(2h(h+1))$. Its limit is $5/2$, not a multiple of $N$.

Source: derived for Frieze–Karoński
(authors' PDF of 12 December 2026), §20.2 (not read; unverified). -/
public theorem mean_law :
    (∀ n : ℕ, let h : ℕ := (n + 1) / 2 + 1
      meanLabel n = 1 / 2 + (n + 1 : ℝ) * (n + 2) / (2 * (h : ℝ) * (h + 1))) ∧
    Tendsto meanLabel atTop (𝓝 (5 / 2)) :=
    ⟨mean_exact, mean_limit⟩

end MathlibExt.Probability.RecursiveTreeCentroidLabel
