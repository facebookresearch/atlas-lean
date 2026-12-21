/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.PreferentialAttachment
public import MathlibExt.Probability.MarkovChain.LazySwitchChain
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Oldest-vertex degree sums in preferential attachment

Sample a uniform perfect matching on $2n$ linearly ordered stubs. The larger stub
of each pair closes a vertex block. Read each chord as a directed edge from the block
of its right end to that of its left end. Inserting a new left end at one of the
$2n+1$ gaps and appending its mate gives every larger diagram exactly once. Each
old block receives as many gaps as it has stubs, hence as many as its endpoint-incidence
degree. The final gap creates a self-loop. This identifies the entire snapshot law with
`barabasiAlbert 1`, not just the mean seed degree.

The one-based location of the $i$-th closer is the total degree of the oldest $i$
vertices. Prescribe the first $k$ closers at $r_1<\cdots<r_k=r$ (one-based). In order,
they have $r_i-2i+1$ choices of still available left ends. The $r-2k$ leftover prefix
stubs must all cross to distinct suffix stubs; the remaining suffix is paired freely.
This gives the full joint atom. Forgetting the internal partners instead gives the
exact distribution of the number of closers in any initial segment.

For $r_i/(2\sqrt n)\to x_i$ at positive strictly ordered coordinates, the joint atom
times $(2\sqrt n)^k$ tends to $2^k\prod_i x_i\exp(-x_k^2)$. For a single prefix of
$k$ vertices the limiting survival at $x\ge0$ is
$\exp(-x^2)\sum_{j<k}x^{2j}/j!$. These results concern the oldest vertices, not the
empirical frequency of degrees or the maximum degree.

Source: the sequential LCD model, including its initial loop, is the base module
`MathlibExt.GraphTheory.PreferentialAttachment`. We use `paDegree`, `paNextTarget_weights`
and `paTargetHistory_transition` from that module. For contrast only, A. Frieze and
M. Karoński, *Introduction to Random Graphs*,
[§23.1, printed p. 517](https://www.math.cmu.edu/~af1p/Book.pdf#page=527), attach only to old
vertices; their
rule is not the one used here. The chord identification, finite laws and limits are
derived here for the base model.
-/

noncomputable section
open Finset Function Equiv Filter Topology
open MathlibExt.Probability.LazySwitchChain
open MathlibExt.GraphTheory.BarabasiAlbertWanted
namespace MathlibExt.Probability.PreferentialAttachmentOldestDegrees

private abbrev S := Finset ℕ

private abbrev M (s : S) := Matching ↥s

private def f {s : S} (m : M s) (x : ℕ) := if h : x ∈ s then (m.val ⟨x, h⟩).val else x

private lemma inside {s} (m : M s) {x} (hx : x ∈ s) : f m x ∈ s := by
  rw [f, dite_eq_left hx]
  exact (m.val ⟨x, hx⟩).2

private lemma flip {s} (m : M s) (x) : f m (f m x) = x := by
  by_cases h : x ∈ s
  · rw [f, dite_eq_left (inside m h)]
    rw [show (⟨f m x, inside m h⟩:↥s) = m.val ⟨x, h⟩ from Subtype.ext (by simp [f, h]), m.2.1]
  · simp [f, h]

private lemma distinct {s} (m : M s) {x} (h : x ∈ s) : f m x ≠ x := by
  intro eq
  exact m.2.2 ⟨x, h⟩ (Subtype.ext (by simpa [f, h] using eq))

private lemma ext_m {s} {a b : M s} (h : ∀ x ∈ s, f a x = f b x) : a = b := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  simpa only [f, dite_eq_left x.2] using h x x.2

private def make (s : S) (u : ℕ → ℕ) (cl : ∀ x ∈ s, u x ∈ s) (inv : ∀ x ∈ s, u (u x) =
    x) (nf : ∀ x ∈ s, u x ≠ x) : M s := ⟨fun x ↦ ⟨u x, cl x x.2⟩, fun x ↦ Subtype.ext (inv x x.2),
    fun x h ↦ nf _ x.2 (congrArg Subtype.val h)⟩

private lemma mk_at {s u cl inv nf x} (hx : x ∈ s) : f (make s u cl inv nf) x = u x := by
  simp [make, f, hx]

private def rest (s : S) (x y : ℕ) := s \ {x, y}

private lemma in_rest {s : S} {x y a} : a ∈ rest s x y ↔ a ∈ s ∧ a ≠ x ∧ a ≠ y := by
  simp [rest]

private lemma rest_size {s : S} {x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    (rest s x y).card = s.card - 2 := by
  rw [rest, card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)), card_pair ne]

private lemma cut_closed {s x y} (m : M s) (eq : f m x = y) {a} (ha : a ∈ rest s x y) :
    f m a ∈ rest s x y := by
  obtain ⟨h, ne, nf⟩ := in_rest.mp ha
  refine in_rest.mpr ⟨inside m h, ?_, ?_⟩
  · intro e
    exact nf ((flip m a).symm.trans ((congrArg (f m) e).trans eq))
  · intro e
    apply ne
    exact (Involutive.injective (flip m)) (e.trans eq.symm)

private def cut {s x y} (m : M s) (eq : f m x = y) : M (rest s x y) :=
    make _ (f m) (fun _ h ↦ cut_closed m eq h) (fun a _ ↦ flip m a) (fun _ h ↦
    distinct m (in_rest.mp h).1)

private def liftFn {s x y} (m : M (rest s x y)) (z) :=
    if z = x then y else if z = y then x else f m z

private def put {s x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (m : M (rest s x y)) : M s := by
  apply make s (liftFn m)
  · intro z h
    by_cases a : z = x
    · simpa [liftFn, a] using hy
    by_cases b : z = y
    · simpa [liftFn, a, b, Ne.symm ne] using hx
    have p := inside m (in_rest.mpr ⟨h, a, b⟩)
    simpa [liftFn, a, b] using (in_rest.mp p).1
  · intro z h
    by_cases a : z = x
    · subst z
      simp [liftFn, Ne.symm ne]
    by_cases b : z = y
    · subst z
      simp [liftFn, Ne.symm ne]
    have p := in_rest.mp (inside m (in_rest.mpr ⟨h, a, b⟩))
    simp [liftFn, a, b, p.2.1, p.2.2, flip]
  · intro z h
    by_cases a : z = x
    · subst z
      simp [liftFn, Ne.symm ne]
    by_cases b : z = y
    · subst z
      simp [liftFn, Ne.symm ne, ne]
    simpa [liftFn, a, b] using distinct m (in_rest.mpr ⟨h, a, b⟩)

private lemma put_at {s x y hx hy ne} {m : M (rest s x y)} {z} (h : z ∈ s) :
    f (put hx hy ne m) z = liftFn m z := mk_at h

private def pairEquiv {s x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    {m : M s // f m x = y} ≃ M (rest s x y) where
  toFun m := cut m.val m.2
  invFun m := ⟨put hx hy ne m, by rw [put_at hx]; simp [liftFn]⟩
  left_inv m := by
    apply Subtype.ext
    apply ext_m
    intro z h
    rw [put_at h]
    by_cases a : z = x
    · simpa [liftFn, a] using m.2.symm
    by_cases b : z = y
    · simpa [liftFn, b, Ne.symm ne] using (m.2 ▸ flip m.val x).symm
    simp only [liftFn, ite_eq_right a, ite_eq_right b]
    exact mk_at (in_rest.mpr ⟨h, a, b⟩)
  right_inv m := by
    apply ext_m
    intro z h
    change f (cut _ _) z = _
    rw [show f (cut (put hx hy ne m) _) z = f (put hx hy ne m) z from mk_at h,
      put_at (in_rest.mp h).1]
    simp [liftFn, (in_rest.mp h).2]

private def O : ℕ → ℕ
  | 0 =>
    1
  | k + 1 =>
    (2 * k + 1) * O k

private lemma O_pos (k) : 0 < O k := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    exact Nat.mul_pos (by omega) ih

private def count {s : S} (P : M s → Prop) [DecidablePred P] := (univ.filter P).card

private lemma count_pairs {s x} (hx : x ∈ s) (P : M s → Prop) [DecidablePred P] :
    count P = ∑ y ∈ s.erase x, count (fun m ↦ f m x = y ∧ P m) := by
  classical
  simp_rw [count, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases p : P m
  · simp only [p, and_true, ite_true]
    rw [sum_eq_single_of_mem (f m x) (mem_erase.mpr ⟨distinct m hx, inside m hx⟩)]
    · simp
    · intro y hy ne
      exact ite_eq_right (Ne.symm ne)
  · simp [p]

private lemma split_count {s x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (P : M s →
    Prop) [DecidablePred P] (Q : M (rest s x y) → Prop) [DecidablePred Q] (same :
    ∀ (m : M s) (h : f m x = y), P m ↔ Q (cut m h)) : count (fun m ↦ f m x = y ∧ P m) =
    count Q := by
  classical
  let e := pairEquiv hx hy ne
  let v : {m : M s // f m x = y ∧ P m} ≃ {m : M (rest s x y) // Q m} :=
      ⟨fun m ↦ ⟨e ⟨m.1, m.2.1⟩, (same _ m.2.1).mp m.2.2⟩, fun m ↦ ⟨(e.symm m.1).1, (e.symm m.1).2,
      (same _ (e.symm m.1).2).mpr (by change Q (e (e.symm m.1)); simpa using m.2)⟩, fun m ↦
      by apply Subtype.ext; exact congrArg (fun z : {m : M s // f m x = y} ↦
      z.val) (e.symm_apply_apply ⟨m.1, m.2.1⟩), fun m ↦ Subtype.ext (e.apply_symm_apply _)⟩
  have eq := Fintype.card_congr v
  simpa only [Fintype.card_subtype, count] using eq

private lemma total {s : S} {k} (sz : s.card = 2 * k) : Fintype.card (M s) = O k := by
  induction k generalizing s with
  | zero =>
    have z : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    have ne : Nonempty (M ∅) := ⟨make _ id (by simp) (by simp) (by simp)⟩
    have ss : Subsingleton (M ∅) := ⟨fun _ _ ↦ ext_m (by simp)⟩
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice ne, fun _ ↦ Subsingleton.elim ..⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < s.card)
    have eq := count_pairs hx (fun _ ↦ True)
    simp only [count, filter_true_of_mem (fun _ _ ↦ trivial), and_true, card_univ] at eq
    rw [eq]
    have row (y) (hy : y ∈ s.erase x) :
        ((univ : Finset (M s)).filter (fun m ↦ f m x = y)).card = O k := by
      have ne := Ne.symm (mem_erase.mp hy).1
      have l := rest_size hx (mem_erase.mp hy).2 ne
      rw [← Fintype.card_subtype, Fintype.card_congr (pairEquiv hx (mem_erase.mp hy).2 ne),
        ih (by omega)]
    rw [sum_congr rfl row, sum_const, nsmul_eq_mul, card_erase_of_mem hx, sz, O]
    congr 1

private def B (s : S) (r : ℕ) := s.filter (· < r)

private def R {s} (m : M s) := s.filter (fun x ↦ f m x < x)

private lemma inR {s m x} : x ∈ R (s := s) m ↔ x ∈ s ∧ f m x < x := mem_filter

private lemma inB {s r x} : x ∈ B s r ↔ x ∈ s ∧ x < r := mem_filter

private lemma cutR {s x y} {m : M s} (e : f m x = y) (hx : x ∈ s) (lt : y < x) :
    R m = insert x (R (cut m e)) := by
  ext z
  by_cases a : z = x
  · subst z
    simp [inR, hx, e, lt]
  · by_cases b : z = y
    · subst z
      have inv : f m y = x := e ▸ flip m x
      have no : y ∉ R (cut m e) := fun h ↦ (in_rest.mp (inR.mp h).1).2.2 rfl
      simp [inR, a, inv, lt.not_gt, no]
    · simp only [inR, mem_insert, a, false_or, in_rest]
      by_cases h : z ∈ s
      · rw [show f (cut m e) z = f m z from mk_at (in_rest.mpr ⟨h, a, b⟩)]
        simp [h, a, b]
      · simp [h]

private lemma R_size {s : S} (m : M s) {k} (sz : s.card = 2 * k) : (R m).card = k := by
  induction k generalizing s with
  | zero =>
    have eq := card_eq_zero.mp (show s.card = 0 by omega)
    subst s
    simp [R]
  | succ k ih =>
    have ne := card_pos.mp (by omega : 0 < s.card)
    let x := s.max' ne
    have hx := max'_mem s ne
    let y := f m x
    have hy := inside m hx
    have lt : y < x := lt_of_le_of_ne (le_max' _ _ hy) (distinct m hx)
    have restsz : (rest s x y).card = s.card - 2 := rest_size hx hy (Ne.symm lt.ne)
    have im := ih (cut m (y := y) rfl) (by omega)
    rw [cutR rfl hx lt, card_insert_of_notMem (fun h ↦ (in_rest.mp (inR.mp h).1).2.1 rfl), im]

private lemma blank_iff {s r} {m : M s} : B (R m) r = ∅ ↔ ∀ a ∈ B s r, r ≤ f m a := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h a ha
    by_contra! lt
    have am := inB.mp ha
    by_cases smaller : f m a < a
    · exact h a (inB.mpr ⟨inR.mpr ⟨am.1, smaller⟩, am.2⟩)
    · have ne := distinct m am.1
      have hl : f m (f m a) < f m a := by rw [flip]; omega
      exact h (f m a) (inB.mpr ⟨inR.mpr ⟨inside m am.1, hl⟩, lt⟩)
  · intro h x hx
    obtain ⟨xr, xr'⟩ := inB.mp hx
    obtain ⟨xs, lt⟩ := inR.mp xr
    have z := h x (inB.mpr ⟨xs, xr'⟩)
    omega

private lemma size_B_del {s x y r} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (ax : x < r)
    (ay : y < r) : (B (rest s x y) r).card = (B s r).card - 2 := by
  have eq : B (rest s x y) r = rest (B s r) x y := by
    ext z
    simp only [inB, in_rest]
    tauto
  rw [eq, rest_size (inB.mpr ⟨hx, ax⟩) (inB.mpr ⟨hy, ay⟩) ne]

private def blanks (s : S) (r : ℕ) := count (fun m : M s ↦ B (R m) r = ∅)
-- Once no more closers are allowed, each prefix stub needs a different suffix partner.

private lemma blank_count {s : S} {r a b k} (ins : (B s r).card = a) (out : s.card = a +
    b) (size : b = a + 2 * k) : blanks s r = b.descFactorial a * O k := by
  classical
  induction a generalizing b s with
  | zero =>
    have empty := card_eq_zero.mp ins
    have ok (m : M s) : B (R m) r = ∅ :=
        blank_iff.mpr (fun x hx ↦ by rw [empty] at hx; contradiction)
    unfold blanks count
    rw [filter_true_of_mem (fun m _ ↦ ok m), card_univ, total (k := k) (by omega)]
    simp
  | succ a ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (B s r).card)
    obtain ⟨xs, xr⟩ := inB.mp hx
    rw [blanks, count_pairs xs]
    have row (y) (hy : y ∈ s.erase x) :
        count (fun m : M s ↦ f m x = y ∧ B (R m) r = ∅) = (if r ≤ y then (b - 1).descFactorial a *
        O k else 0) := by
      obtain ⟨ne, ys⟩ := mem_erase.mp hy
      by_cases yr : r ≤ y
      · rw [ite_eq_left yr]
        have eq : B (rest s x y) r = (B s r).erase x := by
          ext z
          simp only [inB, mem_erase, in_rest]
          constructor
          · rintro ⟨⟨zs, nx, _⟩, zr⟩
            exact ⟨nx, zs, zr⟩
          · rintro ⟨nx, zs, zr⟩
            exact ⟨⟨zs, nx, by omega⟩, zr⟩
        rw [split_count xs ys (Ne.symm ne) _ (fun m ↦ B (R m) r = ∅)]
        · change blanks (rest s x y) r = _
          apply ih (b := b - 1)
          · rw [eq, card_erase_of_mem hx]
            omega
          · rw [rest_size xs ys (Ne.symm ne)]
            omega
          · omega
        intro m hm
        rw [blank_iff, blank_iff]
        constructor
        · intro good z hz
          rw [show f (cut m hm) z = f m z from mk_at (inB.mp hz).1]
          exact good _ (inB.mpr ⟨(in_rest.mp (inB.mp hz).1).1, (inB.mp hz).2⟩)
        · intro good z hz
          by_cases zx : z = x
          · simpa [zx, hm] using yr
          have zS := inB.mp hz
          have h := in_rest.mpr ⟨zS.1, zx, show z ≠ y by omega⟩
          have g := good z (inB.mpr ⟨h, zS.2⟩)
          rwa [show f (cut m hm) z = f m z from mk_at h] at g
      · rw [ite_eq_right yr]
        unfold count
        rw [filter_false_of_mem]
        · simp
        · intro m _ h
          exact yr (h.1 ▸ blank_iff.mp h.2 _ hx)
    rw [sum_congr rfl row, ← sum_filter, sum_const, nsmul_eq_mul]
    have eq : (s.erase x).filter (fun y ↦ r ≤ y) = s \ B s r := by
      ext z
      rw [mem_filter, mem_erase, Finset.mem_sdiff, inB]
      constructor
      · rintro ⟨⟨_, h⟩, l⟩
        exact ⟨h, fun v ↦ (not_lt_of_ge l) v.2⟩
      · rintro ⟨h, no⟩
        have l : r ≤ z := by
          by_contra! le
          exact no ⟨h, le⟩
        exact ⟨⟨by omega, h⟩, l⟩
    rw [eq, card_sdiff_of_subset (show B s r ⊆ s from filter_subset ..), out, ins,
      Nat.add_sub_cancel_left]
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_descFactorial_succ]
    simp only [Nat.succ_eq_add_one, Nat.cast_id]
    ring

private def factors (s : S) (L : List ℕ) (d : ℕ) : ℕ := match L with
  | [] =>
    1
  | z::l =>
    ((B s z).card - d) * factors s l (d + 2)

private lemma del_factors {s x y} (hx : x ∈ s) (hy : y ∈ s) (lt : y < x) (L : List ℕ)
    (after : ∀ z ∈ L, x < z) (d : ℕ) : factors (rest s x y) L d = factors s L (d + 2) := by
  induction L generalizing d with
  | nil =>
    rfl
  | cons z l ih =>
    rw [factors, factors, size_B_del hx hy (Ne.symm lt.ne) (after _ (by simp)) (lt.trans (after _
      (by simp))), ih (fun a ha ↦ after a (List.mem_cons_of_mem _ ha))]
    congr 1
    omega
-- Settle the earliest prescribed closer. Both removed stubs precede every later closer.

private lemma pattern_count {s : S} {r} (L : List ℕ) (sorted : L.Pairwise (· < ·)) (inS : ∀ z ∈ L,
    z ∈ B s r) {a b k} (ins : (B s r).card = 2 * L.length + a) (out :
    s.card = (B s r).card + b) (size : b = a + 2 * k) : count (fun m :
    M s ↦ B (R m) r = L.toFinset) = factors s L 0 * b.descFactorial a * O k := by
  classical
  induction L generalizing s with
  | nil =>
    have e := blank_count (show (B s r).card = a by simpa using ins) (show s.card = a +
        b by simpa [ins] using out) size
    simp only [factors, one_mul]
    rw [← e]
    unfold count blanks
    congr 1
  | cons z l ih =>
    rw [List.length_cons] at ins
    obtain ⟨zs, zr⟩ := inB.mp (inS z (by simp))
    have lt := (List.pairwise_cons.mp sorted).1
    have nd : z ∉ l := fun h ↦ Nat.lt_irrefl _ (lt z h)
    rw [count_pairs zs]
    have row (y) (hy : y ∈ s.erase z) :
        count (fun m : M s ↦ f m z = y ∧ B (R m) r = (z::l).toFinset) =
        if y < z then factors s l 2 * b.descFactorial a * O k else 0 := by
      obtain ⟨ne, ys⟩ := mem_erase.mp hy
      by_cases less : y < z
      · rw [ite_eq_left less, split_count zs ys (Ne.symm ne) _ (fun m ↦ B (R m) r = l.toFinset)]
        · have survivors (w) (hw : w ∈ l) : w ∈ B (rest s z y) r := by
            obtain ⟨ws, wr⟩ := inB.mp (inS w (List.mem_cons_of_mem _ hw))
            have wz := lt w hw
            exact inB.mpr ⟨in_rest.mpr ⟨ws, by omega, by omega⟩, wr⟩
          have del := size_B_del zs ys (Ne.symm ne) zr (less.trans zr)
          have v := ih (List.pairwise_cons.mp sorted).2 survivors (by omega)
            (by rw [rest_size zs ys (Ne.symm ne)]; omega)
          rw [v, del_factors zs ys less l lt]
        intro m eq
        rw [cutR eq zs less, List.toFinset_cons]
        have add : B (insert z (R (cut m eq))) r = insert z (B (R (cut m eq)) r) := by
          ext w
          simp only [inB, mem_insert]
          rcases eq_or_ne w z with e | e <;> simp_all
        rw [add]
        constructor
        · intro e
          have u := congrArg (fun X : S ↦ X.erase z) e
          simpa only [erase_insert (show z ∉ B (R (cut m eq)) r from fun h ↦
              (in_rest.mp (inR.mp (inB.mp h).1).1).2.1 rfl),
              erase_insert (show z ∉ l.toFinset by simpa using nd)] using u
        · exact congrArg (insert z)
      · rw [ite_eq_right less]
        unfold count
        rw [filter_false_of_mem]
        · simp
        · intro m _ h
          have a : z ∈ B (R m) r := h.2 ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
          exact less (h.1 ▸ (inR.mp (inB.mp a).1).2)
    rw [sum_congr rfl row, ← sum_filter, sum_const, nsmul_eq_mul]
    have eq : (s.erase z).filter (· < z) = B s z := by
      ext a
      rw [mem_filter, mem_erase, inB]
      constructor <;> rintro ⟨h, l⟩
      · exact ⟨h.2, l⟩
      · exact ⟨⟨l.ne, h⟩, l⟩
    rw [eq, factors, Nat.sub_zero]
    simp only [Nat.cast_id]
    ring

private def transport {s u : S} (e : ↥s ≃ ↥u) : M s ≃ M u where
  toFun m := ⟨fun x ↦ e (m.val (e.symm x)), fun x ↦ by simp [m.2.1 (e.symm x)], fun x h ↦
      m.2.2 _ (e.injective (h.trans (e.apply_symm_apply x).symm))⟩
  invFun m := ⟨fun x ↦ e.symm (m.val (e x)), fun x ↦ by simp [m.2.1 (e x)], fun x h ↦
      m.2.2 _ (e.symm.injective (h.trans (e.symm_apply_apply x).symm))⟩
  left_inv m := Subtype.ext (funext (fun x ↦ by simp))
  right_inv m := Subtype.ext (funext (fun x ↦ by simp))

private lemma map_f {s u : S} (e : ↥s ≃ ↥u) (m : M s) (x : s) :
    f (transport e m) (e x).val = (e (m.val x)).val := by
  simp [f, transport, (e x).2]

private def rank (s : S) (x : ℕ) := (B s x).card

private lemma rank_order {s u : S} (e : ↥s ≃o ↥u) (x : s) : rank u (e x).val = rank s x.val := by
  apply card_bij (fun z hz ↦ (e.symm ⟨z, (inB.mp hz).1⟩).val)
  · intro z hz
    exact inB.mpr ⟨(e.symm _).2, e.symm.strictMono (show (⟨z, (inB.mp hz).1⟩:↥u) < e x from
        (inB.mp hz).2) |> fun h ↦ by simpa using h⟩
  · intro a ha b hb eq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext eq))
  · intro z hz
    let a : s := ⟨z, (inB.mp hz).1⟩
    refine ⟨(e a).val, inB.mpr ⟨(e a).2, e.strictMono (show a < x from (inB.mp hz).2)⟩, ?_⟩
    simp [a]

private lemma rangeB {n r} (le : r ≤ n) : B (range n) r = range r := by
  ext x
  rw [inB, mem_range, mem_range]
  omega

private lemma rank_range {n r} (le : r ≤ n) : rank (range n) r = r := by
  rw [rank, rangeB le, card_range]

private def ith (s : S) {n} (sz : s.card = n) := s.orderIsoOfFin sz

private lemma rank_ith {s n sz} (i : Fin n) : rank s ((ith s sz i).val) = i.val := by
  let e := ith s sz
  change (B s (e i).val).card = i.val
  rw [← card_range i.val]
  apply card_bij (fun x hx ↦ (e.symm ⟨x, (inB.mp hx).1⟩).val)
  · intro x hx
    apply mem_range.mpr
    change e.symm ⟨x, _⟩ < i
    rw [e.symm_apply_lt]
    exact (inB.mp hx).2
  · intro a ha b hb eq
    exact congrArg Subtype.val (e.symm.injective (Fin.ext eq))
  · intro x hx
    have h := mem_range.mp hx
    let j : Fin n := ⟨x, h.trans i.isLt⟩
    exact ⟨(e j).val, inB.mpr ⟨(e j).2, e.strictMono (show j < i from h)⟩, by simp [j]⟩

private lemma rank_iff {s n sz} {x} (hx : x ∈ s) (i : Fin n) :
    rank s x = i.val ↔ x = ((ith s sz) i).val := by
  obtain ⟨j, h⟩ := (ith s sz).surjective ⟨x, hx⟩
  have e := congrArg Subtype.val h
  change ((ith s sz) j).val = x at e
  rw [← e, rank_ith]
  constructor
  · intro l
    rw [Fin.ext l]
  · intro l
    exact congrArg Fin.val ((ith s sz).injective (Subtype.ext l))

private lemma rank_mono (s : S) {x y : ℕ} (le : x ≤ y) : rank s x ≤ rank s y :=
    card_le_card (fun _ h ↦ inB.mpr ⟨(inB.mp h).1, lt_of_lt_of_le (inB.mp h).2 le⟩)

private lemma rank_lt {s : S} {x y} (h : x ∈ s) (lt : x < y) : rank s x < rank s y := by
  apply card_lt_card (ssubset_of_subset_of_ne (fun a b ↦ inB.mpr ⟨(inB.mp b).1,
      lt_trans (inB.mp b).2 lt⟩) _)
  intro eq
  have z := inB.mpr ⟨h, lt⟩
  rw [← eq] at z
  exact lt_irrefl _ (inB.mp z).2

private lemma slot_bound {s : S} (m : M s) {x} (hx : x ∈ s) : rank (R m) x < (R m).card := by
  let z := max x (f m x)
  have hz : z ∈ R m := by
    rcases lt_or_gt_of_ne (distinct m hx) with lt | lt
    · simpa [z, max_eq_left lt.le] using (inR.mpr ⟨hx, lt⟩)
    · dsimp [z]
      rw [max_eq_right lt.le]
      exact inR.mpr ⟨inside m hx, by rwa [flip]⟩
  apply card_lt_card (ssubset_of_subset_of_ne (filter_subset ..) _)
  intro eq
  have b : z ∈ B (R m) x := by
    rw [show B (R m) x = R m from eq]
    exact hz
  have le := le_max_left x (f m x)
  exact (not_lt_of_ge le) (inB.mp b).2

private lemma decomp {s : S} (m : M s) (w : ℕ → ℕ) :
    ∑ x ∈ s, w x = ∑ z ∈ R m, (w z + w (f m z)) := by
  have img : (R m).image (f m) = s \ R m := by
    ext x
    constructor
    · intro h
      obtain ⟨z, hr, rfl⟩ := mem_image.mp h
      obtain ⟨hz, l⟩ := inR.mp hr
      exact mem_sdiff.mpr ⟨inside m hz, fun h ↦
          lt_asymm l (show z < f m z by simpa only [flip] using (inR.mp h).2)⟩
    · intro h
      obtain ⟨hx, no⟩ := mem_sdiff.mp h
      have lt : x < f m x := by
        have ne := distinct m hx
        by_contra! le
        exact no (inR.mpr ⟨hx, lt_of_le_of_ne le ne⟩)
      exact mem_image.mpr ⟨f m x, inR.mpr ⟨inside m hx, by rwa [flip]⟩, flip m x⟩
  rw [sum_add_distrib, ← sum_image (f := w) (g := f m) (fun a _ b _ h ↦
    (Involutive.injective (flip m)) h), img, ← sum_union disjoint_sdiff,
    union_sdiff_of_subset (show R m ⊆ s from filter_subset ..)]

private abbrev pool (n : ℕ) := range (2 * n)

/-- **Uniform chord-diagram outcomes.** A fixed-point-free involution pairs the
ordered stubs $0,\ldots,2n-1$. There is no noncrossing restriction.

Source: finite encoding derived here for the `paNextTarget` LCD kernel. -/
public abbrev Diagram (n : ℕ) := Matching ↥(range (2 * n))

private lemma rs {n} (m : Diagram n) : (R m).card = n := R_size m (card_range _)

private def close {n} (m : Diagram n) := ith (R m) (rs m)

private def owner {n} (m : Diagram n) (x : ↥(pool n)) : Fin n :=
    ⟨rank (R m) x.val, (slot_bound m x.2).trans_eq (rs m)⟩

/-- **Snapshot read from paired stubs.** Number the blocks in closure order.
The right end of each chord is the edge source and the block of its left end is the target.

Source: constructed here for the base `PASnapshot` LCD convention. -/
public def snapshot {n} (m : Diagram n) : PASnapshot 1 n :=
    (fun e ↦ ⟨e.val, by have l := e.isLt; omega⟩, fun e ↦
      let i : Fin n := ⟨e.val, by have l := e.isLt; omega⟩
      let z := close m i
      owner m (m.val ⟨z.val, (inR.mp z.2).1⟩))

private def edgeZ {n} (e : Fin (1 * n)) : Fin n := ⟨e.val, by have l := e.isLt; omega⟩

private lemma degree_eq {n} (m : Diagram n) (v : Fin n) :
    paDegree (snapshot m) v = ((pool n).filter (fun x ↦ rank (R m) x = v.val)).card := by
  classical
  let s := pool n
  let w (x : ℕ) := if rank (R m) x = v.val then 1 else 0
  have D := decomp m w
  rw [← sum_coe_sort (R m), ←(close m).toEquiv.sum_comp] at D
  let e : Fin (1 * n) ≃ Fin n := finCongr (by omega)
  rw [← e.sum_comp] at D
  unfold paDegree EndpointMapMultigraph.degreeWithin
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  change _ = ∑ i ∈ range (2 * n), w i
  rw [D]
  apply sum_congr rfl
  intro j _
  let z := close m (edgeZ j)
  have hz := rank_ith (s := R m) (sz := rs m) (edgeZ j)
  change rank (R m) z.val = j.val at hz
  have first : (snapshot m).1 j = v ↔ rank (R m) z.val = v.val := by
    rw [hz]
    exact Fin.ext_iff
  have second : (snapshot m).2 j = v ↔ rank (R m) (f m z.val) = v.val := by
    rw [Fin.ext_iff]
    unfold f
    rw [dite_eq_left (inR.mp z.2).1]
    rfl
  simp only [first, second]
  rfl

/-- **Degree sum of the oldest vertices.** Sum endpoint-incidence degrees of
birth indices strictly below $k$; a loop contributes twice.

Source: the base `paDegree` of the LCD snapshot. -/
public def oldest {n} (s : PASnapshot 1 n) (k : ℕ) :=
    ∑ v ∈ (univ : Finset (Fin n)).filter (fun v ↦ v.val < k), paDegree s v

private lemma degree_prefix {n} (m : Diagram n) (i : Fin n) :
    oldest (snapshot m) (i.val + 1) = (close m i).val + 1 := by
  let z := (close m i).val
  have rz : rank (R m) z = i.val := rank_ith i
  have zr := (close m i).2
  have zl := mem_range.mp (inR.mp zr).1
  have eq (x) : rank (R m) x < i.val + 1 ↔ x < z + 1 := by
    constructor
    · intro h
      by_contra! no
      have w := rank_lt zr (show z < x by omega)
      change rank (R m) z < rank (R m) x at w
      omega
    · intro h
      have w := rank_mono (R m) (show x ≤ z by omega)
      omega
  unfold oldest
  simp_rw [degree_eq]
  let s := pool n
  let u (v : Fin n) := s.filter (fun x ↦ rank (R m) x = v.val)
  let T := (univ : Finset (Fin n)).filter (fun v ↦ v.val < i.val + 1)
  have union : T.biUnion u = range (z + 1) := by
    ext x
    constructor
    · intro h
      obtain ⟨v, hv, hx⟩ := mem_biUnion.mp h
      exact mem_range.mpr ((eq x).mp ((mem_filter.mp hx).2 ▸ (mem_filter.mp hv).2))
    · intro h
      have l := mem_range.mp h
      have xs : x ∈ s := mem_range.mpr (by omega)
      exact mem_biUnion.mpr ⟨owner m ⟨x, xs⟩, mem_filter.mpr ⟨mem_univ _, (eq x).mpr l⟩,
          mem_filter.mpr ⟨xs, rfl⟩⟩
  change ∑ v ∈ T, (u v).card = _
  rw [← card_biUnion, union, card_range]
  intro v _ a _ ne
  exact Finset.disjoint_left.mpr (fun x h g ↦ ne (Fin.ext ((mem_filter.mp h).2.symm.trans
      (mem_filter.mp g).2)))

private def shift (g x : ℕ) := if x < g then x else x + 1

private lemma shift_lt (g : ℕ) : StrictMono (shift g) := by
  intro a b h
  unfold shift
  split_ifs <;> omega

private lemma gap_mem {n g : ℕ} (lg : g ≤ 2 * n) : g ∈ pool (n + 1) := mem_range.mpr (by omega)

private lemma last_mem (n : ℕ) : 2 * n + 1 ∈ pool (n + 1) := mem_range.mpr (by omega)

private abbrev residue (n g : ℕ) := rest (pool (n + 1)) (2 * n + 1) g

private def slide {n g : ℕ} (lg : g ≤ 2 * n) : ↥(pool n) ≃o ↥(residue n g) where
  toFun x := ⟨shift g x.val, in_rest.mpr (by
    have h := mem_range.mp x.2; unfold shift
    split_ifs <;> exact ⟨mem_range.mpr (by omega), by omega, by omega⟩)⟩
  invFun y := ⟨if y.val < g then y.val else y.val - 1, mem_range.mpr (by
    obtain ⟨h, ne, nf⟩ := in_rest.mp y.2
    have l := mem_range.mp h; split_ifs <;> omega)⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    unfold shift
    split_ifs <;> omega
  right_inv y := by
    apply Subtype.ext
    dsimp
    have ne := (in_rest.mp y.2).2.2
    unfold shift
    split_ifs <;> omega
  map_rel_iff' := by
    intro x y
    exact (shift_lt g).le_iff_le

private def grow {n} (m : Diagram n) {g} (lg : g ≤ 2 * n) : Diagram (n + 1) :=
    put (last_mem n) (gap_mem lg) (by omega) (transport (slide lg).toEquiv m)

private lemma grow_pres {n g} (lg : g ≤ 2 * n) (m : Diagram n) {x} (hx : x ∈ pool n) :
    f (grow m lg) (shift g x) = shift g (f m x) := by
  let e := slide lg
  let y : ↥(residue n g) := e ⟨x, hx⟩
  have sub := in_rest.mp y.2
  change f (grow m lg) y.val = _
  rw [grow, put_at sub.1, liftFn, ite_eq_right sub.2.1, ite_eq_right sub.2.2]
  have h := map_f e.toEquiv m ⟨x, hx⟩
  change f (transport e.toEquiv m) y.val = shift g _ at h
  exact h.trans (congrArg (shift g) (show f m x = (m.val ⟨x, hx⟩).val by simp [f, hx])).symm

private lemma grow_pair {n g} (lg : g ≤ 2 * n) (m : Diagram n) : f (grow m lg) (2 * n + 1) = g := by
  rw [grow, put_at (last_mem n)]
  simp [liftFn]

private lemma growR {n g} (lg : g ≤ 2 * n) (m : Diagram n) :
    R (grow m lg) = insert (2 * n + 1) ((R m).image (shift g)) := by
  have ne : 2 * n + 1 ≠ g := by
    omega
  ext y
  by_cases last : y = 2 * n + 1
  · subst y
    simp [inR, grow_pair, show g < 2 * n + 1 by omega]
    omega
  · rw [mem_insert, or_iff_right last]
    constructor
    · intro h
      obtain ⟨ys, lt⟩ := inR.mp h
      have yg : y ≠ g := by
        rintro rfl
        have q := flip (grow m lg) (2 * n + 1)
        rw [grow_pair] at q
        omega
      obtain ⟨x, eq⟩ := (slide lg).surjective ⟨y, in_rest.mpr ⟨ys, last, yg⟩⟩
      have e := congrArg Subtype.val eq
      change shift g x.val = y at e
      rw [← e, grow_pres lg m x.2] at lt
      exact mem_image.mpr ⟨_, inR.mpr ⟨x.2, (shift_lt g).lt_iff_lt.mp lt⟩, e⟩
    · intro h
      obtain ⟨x, xr, rfl⟩ := mem_image.mp h
      obtain ⟨xs, lt⟩ := inR.mp xr
      exact inR.mpr ⟨(in_rest.mp ((slide lg ⟨x, xs⟩).2)).1,
          by rw [grow_pres lg m xs]; exact shift_lt g lt⟩

private lemma shifted_rank {n g} (lg : g ≤ 2 * n) (m : Diagram n) (x y : ℕ) (ay : y ≤ 2 * n +
    1) (iff : ∀ z, shift g z < y ↔ z < x) : rank (R (grow m lg)) y = rank (R m) x := by
  have e : B (R (grow m lg)) y = (B (R m) x).image (shift g) := by
    ext z
    rw [inB, growR, mem_insert, mem_image, mem_image]
    constructor
    · rintro ⟨last|⟨a, ar, e⟩, zy⟩
      · omega
      · subst z
        exact ⟨a, inB.mpr ⟨ar, (iff a).mp zy⟩, rfl⟩
    · rintro ⟨a, ar, rfl⟩
      obtain ⟨ar, l⟩ := inB.mp ar
      exact ⟨Or.inr ⟨_, ar, rfl⟩, (iff a).mpr l⟩
  rw [rank, e, card_image_of_injective _ (shift_lt g).injective]
  rfl

private lemma shift_owner {n g} (lg : g ≤ 2 * n) (m : Diagram n) {x} (hx : x ∈ pool n) :
    rank (R (grow m lg)) (shift g x) = rank (R m) x :=
    shifted_rank lg m _ _ (by have l := mem_range.mp hx; unfold shift; split_ifs <;> omega) (fun z ↦
    (shift_lt g).lt_iff_lt)

private lemma gap_owner {n g} (lg : g ≤ 2 * n) (m : Diagram n) :
    rank (R (grow m lg)) g = rank (R m) g :=
    shifted_rank lg m _ _ (by omega) (fun z ↦ by unfold shift; split_ifs <;> omega)

private lemma last_owner {n g} (lg : g ≤ 2 * n) (m : Diagram n) :
    rank (R (grow m lg)) (2 * n + 1) = n := by
  have eq : B (R (grow m lg)) (2 * n + 1) = (R m).image (shift g) := by
    ext z
    rw [inB, growR, mem_insert]
    have l (h : z ∈ (R m).image (shift g)) : z < 2 * n + 1 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      have v := mem_range.mp (inR.mp hx).1
      unfold shift
      split_ifs <;> omega
    constructor
    · rintro ⟨h | h, b⟩
      · omega
      · exact h
    · intro h
      exact ⟨Or.inr h, l h⟩
  rw [rank, eq, card_image_of_injective _ (shift_lt g).injective, rs]

private lemma old_close {n g} (lg : g ≤ 2 * n) (m : Diagram n) (i : Fin n) (j : Fin (n +
    1)) (same : j.val = i.val) : (close (grow m lg) j).val = shift g (close m i).val := by
  let x := (close m i).val
  have xs := (inR.mp (close m i).2).1
  have inR' : shift g x ∈ R (grow m lg) := by
    rw [growR]
    exact mem_insert_of_mem (mem_image.mpr ⟨x, (close m i).2, rfl⟩)
  apply Eq.symm
  apply (rank_iff inR' j).mp
  rw [shift_owner lg m xs, same]
  exact rank_ith i

private lemma new_close {n g} (lg : g ≤ 2 * n) (m : Diagram n) (i : Fin (n + 1)) (same : i.val =
    n) : (close (grow m lg) i).val = 2 * n + 1 := by
  apply Eq.symm
  apply (rank_iff (s := R (grow m lg)) (sz := rs _) (x := 2 * n +
      1) (by rw [growR]; exact mem_insert_self ..) i).mp
  rw [last_owner, same]

private lemma snap_tar {n} (m : Diagram n) (j : Fin (1 * n)) :
    ((snapshot m).2 j).val = rank (R m) (f m (close m (edgeZ j)).val) := by
  let z := close m (edgeZ j)
  change _ = rank (R m) (f m z.val)
  rw [f, dite_eq_left (inR.mp z.2).1]
  rfl

private lemma growth {t g} (m : Diagram (t + 1)) (lg : g ≤ 2 * (t + 1)) :
    IsExtension (snapshot m) (snapshot (grow m lg)) ∧ NewEdgesOriented (m := 1) (t :=
    t) (snapshot (grow m lg)) ∧ ((snapshot (grow m lg)).2 (paNewEdge (m := 1) (t := t) 0)).val =
    rank (R m) g := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨rfl, Fin.ext ?_⟩
    change _ = ((snapshot m).2 j).val
    rw [snap_tar, snap_tar, old_close lg m (edgeZ j) _ rfl,
      grow_pres lg m (inR.mp (close m (edgeZ j)).2).1,
      shift_owner lg m (inside m (inR.mp (close m (edgeZ j)).2).1)]
  · intro i
    apply Fin.ext
    have z : i.val = 0 := by
      omega
    change 1 * (t + 1) + i.val = t + 1
    omega
  · rw [snap_tar, new_close lg m _ (by change 1 * (t + 1) + 0 = t + 1; omega), grow_pair, gap_owner]

private lemma sum_grow {n} (P : Diagram (n + 1) → Prop) [DecidablePred P] : count P = ∑ g :
    Fin (2 * n + 1), count (fun m : Diagram n ↦ P (grow m (Nat.le_of_lt_succ g.isLt))) := by
  classical
  let h (g : ℕ) := count (fun m : Diagram (n + 1) ↦ f m (2 * n + 1) = g ∧ P m)
  have cutSum := count_pairs (last_mem n) P
  have eq : (pool (n + 1)).erase (2 * n + 1) = range (2 * n + 1) := by
    ext x
    rw [mem_erase, mem_range, mem_range]
    omega
  change count P = ∑ g ∈ (pool (n + 1)).erase (2 * n + 1), h g at cutSum
  rw [cutSum, eq, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro g _
  have lg : g.val ≤ 2 * n := by
    omega
  let z := 2 * n + 1
  let ne : z ≠ g.val := by
    dsimp [z]
    omega
  let e := pairEquiv (last_mem n) (gap_mem lg) ne
  let Q (m : M (residue n g)) := P (e.symm m).val
  have sp := split_count (last_mem n) (gap_mem lg) ne P Q (fun m hm ↦ by
    change P m ↔ P (e.symm (e ⟨m, hm⟩)).val; rw [e.symm_apply_apply])
  change h g.val = count Q at sp
  rw [sp]
  let u := transport (slide lg).toEquiv
  unfold count
  rw [card_filter, card_filter, ← u.sum_comp]
  apply sum_congr rfl
  intro m _
  rfl

private lemma before_end {n} (m : Diagram n) : rank (R m) (2 * n) = n := by
  have z : B (R m) (2 * n) = R m := by
    ext x
    rw [inB]
    exact and_iff_left_of_imp (fun h ↦ mem_range.mp (inR.mp h).1)
  rw [rank, z, rs]

private def target {n} (m : Diagram n) (g : Fin (2 * n + 1)) : Fin (n + 1) :=
    ⟨rank (R m) g.val, by
      have z := (rank_mono (R m) (Nat.le_of_lt_succ g.isLt)).trans_eq (before_end m); omega⟩

private lemma target_counts {t} (m : Diagram (t + 1)) (v : Fin (t + 2)) :
    (((univ : Finset (Fin (2 * (t + 1) + 1))).filter (fun g ↦ target m g = v)).card : ℝ) / (2 * (t +
    1) + 1 : ℕ) = (paNextTarget (snapshot m) (fun i : Fin 0 ↦ i.elim0) v).toReal := by
  classical
  let n := t + 1
  let s := snapshot m
  let W := 2 * n + 1
  have z := paNextTarget_weights (m := 1) (j := 0) s (fun i ↦ i.elim0)
  simp only [Finset.univ_eq_empty, filter_empty, card_empty, Nat.add_zero, Nat.zero_add,
    Nat.one_mul] at z
  have cnt : ((univ : Finset (Fin (2 * n + 1))).filter (fun g ↦ target m g = v)).card =
      ∑ g ∈ range (2 * n + 1), if rank (R m) g = v.val then 1 else 0 := by
    rw [card_filter, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro g _
    simp only [Fin.ext_iff]
    rfl
  rw [cnt, sum_range_succ, before_end]
  by_cases eq : v = Fin.last n
  · subst v
    rw [z.2]
    have no (g) (hg : g ∈ range (2 * n)) : rank (R m) g ≠ n := by
      have lt := (slot_bound m hg).trans_eq (rs m)
      omega
    simp only [Fin.val_last]
    rw [sum_eq_zero (s := range (2 * n)) (f := fun g ↦ if rank (R m) g =
      n then 1 else 0) (fun g hg ↦ ite_eq_right (no g hg))]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp [n]
  · have l : v.val < n := by
      have b := v.isLt
      have ne : v.val ≠ n := fun h ↦ eq (Fin.ext h)
      dsimp [n] at *
      omega
    let u : Fin (t + 1) := ⟨v.val, l⟩
    have e : v = paVertEmbed u := Fin.ext rfl
    rw [e, z.1, degree_eq, card_filter]
    change _ = (_ / _ : ENNReal).toReal
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have ne : t + 1 ≠ v.val := Ne.symm l.ne
    simp only [n, u, paVertEmbed]
    congr 2
    erw [ite_eq_right ne, add_zero]
    apply sum_congr rfl
    intro x _
    split_ifs with hx
    · exact ite_eq_left hx
    · exact ite_eq_right hx

private lemma unique_old {t} {s z : PASnapshot 1 (t + 1)} {u : PASnapshot 1 (t +
    2)} (a : IsExtension s u) (b : IsExtension z u) : s = z := by
  apply Prod.ext <;> funext i <;> apply Fin.ext
  · exact congrArg (Fin.val (n := t + 2)) ((a i).1.symm.trans (b i).1)
  · exact congrArg (Fin.val (n := t + 2)) ((a i).2.symm.trans (b i).2)

private lemma unique_new {t} {s : PASnapshot 1 (t + 1)} {u v : PASnapshot 1 (t +
    2)} (a : IsExtension s u) (b : IsExtension s v) (c : NewEdgesOriented (m := 1) (t :=
    t) u) (d : NewEdgesOriented (m := 1) (t :=
    t) v) (e : u.2 (paNewEdge 0) = v.2 (paNewEdge 0)) : u = v := by
  have cases' (j : Fin (1 * (t + 2))) :
      (∃ i : Fin (1 * (t + 1)), j = paEdgeEmbed i) ∨ j = paNewEdge (m := 1) (t := t) 0 := by
    by_cases l : j.val < 1 * (t + 1)
    · exact Or.inl ⟨⟨j.val, l⟩, rfl⟩
    · apply Or.inr
      apply Fin.ext
      change j.val = 1 * (t + 1) + 0
      have h := j.isLt
      omega
  apply Prod.ext <;> funext j <;> rcases cases' j with ⟨i, rfl⟩|rfl
  · exact (a i).1.trans (b i).1.symm
  · exact (c 0).trans (d 0).symm
  · exact (a i).2.trans (b i).2.symm
  · exact e

private lemma kernel_one {t} (s : PASnapshot 1 (t + 1)) (w : Fin 1 → Fin (t + 2)) :
    paTargetHistory s 1 w = paNextTarget s (fun i : Fin 0 ↦ i.elim0) (w 0) := by
  let a : Fin 0 → Fin (t + 2) := fun i ↦ i.elim0
  have z := (paTargetHistory_transition (m := 1) (by decide) s).1 0 a (w 0)
  have eq : Fin.snoc a (w 0) = w := by
    funext i
    fin_cases i
    rfl
  have unit : paTargetHistory s 0 a = 1 := by
    have v := (paTargetHistory s 0).tsum_coe
    rw [tsum_eq_single a] at v
    · exact v
    · intro b ne
      exact (ne (Subsingleton.elim ..)).elim
  rwa [eq, unit, one_mul] at z

private def law {n} (P : Diagram n → Prop) [DecidablePred P] : ℝ := (count P : ℝ) / O n
-- Identify the snapshot PMF itself by induction, including inconsistent snapshots of mass zero.

private lemma ba_atom (t : ℕ) (u : PASnapshot 1 (t + 1)) :
    ((barabasiAlbert 1 (by decide)).val t u).toReal = law (fun m : Diagram (t + 1) ↦ snapshot m =
    u) := by
  induction t with
  | zero =>
    rw [(barabasiAlbert 1 (by decide)).2.1]
    have eq (s : PASnapshot 1 1) : s = u := Subsingleton.elim ..
    simp [PMF.pure_apply, eq, law, count, total (s := pool 1) (k := 1) (card_range _), O]
  | succ t ih =>
    classical
    let n := t + 1
    let w := u.2 (paNewEdge (m := 1) (t := t) 0)
    by_cases good : (∃ s : PASnapshot 1 n, IsExtension s u) ∧ NewEdgesOriented (m := 1) (t := t) u
    · obtain ⟨⟨s, ext⟩, ori⟩ := good
      rw [(paTargetHistory_transition (by decide) s).2 u ext ori, kernel_one, ENNReal.toReal_mul,
        ih]
      let P (m : Diagram (n + 1)) := snapshot m = u
      have hit (m : Diagram n) (g : Fin (2 * n + 1)) :
          P (grow m (show g.val ≤ 2 * n by omega)) ↔ snapshot m = s ∧ target m g = w := by
        obtain ⟨old, new, tar⟩ := growth m (show g.val ≤ 2 * n by omega)
        constructor
        · intro e
          change snapshot (grow m _) = u at e
          rw [e] at old tar
          exact ⟨unique_old old ext, Fin.ext tar.symm⟩
        · rintro ⟨e, v⟩
          apply unique_new old (e.symm ▸ ext) new ori
          exact Fin.ext (tar.trans (congrArg Fin.val v))
      let W := 2 * n + 1
      have row (m : Diagram n) :
          (∑ g : Fin W, if P (grow m (Nat.le_of_lt_succ g.isLt)) then 1 else 0) =
          if snapshot m = s then (univ.filter (fun g : Fin W ↦ target m g = w)).card else 0 := by
        by_cases h : snapshot m = s
        · rw [ite_eq_left h, card_filter]
          apply sum_congr rfl
          intro g _
          exact if_congr ((hit m g).trans (and_iff_right h)) rfl rfl
        · rw [ite_eq_right h]
          apply sum_eq_zero
          intro g _
          exact ite_eq_right (fun v ↦ h ((hit m g).mp v).1)
      have nrm : (O (n + 1) : ℝ) = W * (O n : ℝ) := by
        rw [O, Nat.cast_mul]
      have z := sum_grow P
      simp only [count, card_filter] at z
      rw [sum_comm, sum_congr rfl (fun m _ ↦ row m)] at z
      change law (fun m : Diagram n ↦ snapshot m = s) * (paNextTarget s (fun i : Fin 0 ↦
          i.elim0) w).toReal = law P
      unfold law count
      simp only [card_filter]
      rw [z, nrm]
      push_cast
      rw [sum_div, sum_mul, sum_div]
      apply sum_congr rfl
      intro m _
      by_cases e : snapshot m = s
      · simp only [e, ite_true, one_div, ← div_div]
        have x := target_counts m w
        rw [e] at x
        change _ / (W : ℝ) = _ at x
        rw [← x]
        ring
      · simp [e]
    · have bad : (¬∃ s, IsExtension (m := 1) (t := t) s u) ∨ ¬ NewEdgesOriented (m := 1) (t :=
          t) u := by
        tauto
      rw [(barabasiAlbert 1 (by decide)).2.2.2 t u bad, ENNReal.toReal_zero, law, sum_grow]
      have no (g : Fin (2 * (t + 1) + 1)) (m : Diagram (t + 1)) :
          snapshot (grow m (Nat.le_of_lt_succ g.isLt)) ≠ u := by
        intro e
        obtain ⟨a, b, _⟩ := growth m (Nat.le_of_lt_succ g.isLt)
        apply good
        rw [← e]
        exact ⟨⟨_, a⟩, b⟩
      simp [count, no]

private lemma count_card {n} (P : Diagram n → Prop) [DecidablePred P] :
    count P = Nat.card {m // P m} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **Snapshot event probability.** Draw a uniform matching of the $2n$ ordered
stubs and read its snapshot. The law agrees with the base LCD process for every positive $n$.

Source: the base `barabasiAlbert` law, realized here by uniform chord diagrams. -/
public def probability {n} (P : PASnapshot 1 n → Prop) : ℝ :=
    (Nat.card {m : Diagram n // P (snapshot m)} : ℝ) / Fintype.card (Diagram n)

private lemma pr {n} (P : PASnapshot 1 n → Prop) [DecidablePred P] :
    probability P = law (fun m : Diagram n ↦ P (snapshot m)) := by
  rw [probability, ← count_card, total (s := pool n) (k := n) (card_range _)]
  rfl

/-- **Completed oldest blocks.** Subtract one from each positive-rank prefix degree sum
using natural-number subtraction, and retain values below $r$. For snapshots read from
diagrams these are the actual zero-based closing positions. Arbitrary endpoint arrays
need not arise from a diagram, and the function does not check this.

Source: derived here for the base LCD multigraph process. -/
public def completed {n} (s : PASnapshot 1 n) (r : ℕ) :=
    (univ.image (fun i : Fin n ↦ oldest s (i.val + 1) - 1)).filter (· < r)

private lemma completed_R {n} (m : Diagram n) (r : ℕ) : completed (snapshot m) r = B (R m) r := by
  have im : univ.image (fun i : Fin n ↦ oldest (snapshot m) (i.val + 1) - 1) = R m := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, _, e⟩
      rw [degree_prefix, Nat.add_sub_cancel] at e
      exact e ▸ (close m i).2
    · intro h
      obtain ⟨i, e⟩ := (close m).surjective ⟨x, h⟩
      exact ⟨i, mem_univ _, by rw [degree_prefix, Nat.add_sub_cancel, e]⟩
  rw [completed, im]
  rfl

private lemma factor_prod {k} (v : Fin k → ℕ) (d : ℕ) (s : S) : factors s (List.ofFn v) d = ∏ i :
    Fin k, ((B s (v i)).card - (d + 2 * i.val)) := by
  induction k generalizing d with
  | zero =>
    simp [factors]
  | succ k ih =>
    rw [List.ofFn_succ, factors, ih, Fin.prod_univ_succ]
    simp only [Fin.val_zero, mul_zero, add_zero]
    congr 1
    apply prod_congr rfl
    intro i _
    simp only [Fin.val_succ]
    congr 1
    omega

private def common (n j r : ℕ) : ℝ :=
    ((2 * n - r).descFactorial (r - 2 * j) : ℝ) * O (n + j - r) / O n

private lemma pattern {n j r} (v : Fin j → ℕ) (inc : StrictMono v) (le : ∀ i, v i < r) (fit : 2 *
    j ≤ r) (out : r ≤ n + j) (rn : r ≤ 2 * n) : probability (fun s :
    PASnapshot 1 n ↦ completed s r = univ.image v) = (∏ i :
    Fin j, ((v i - 2 * i.val : ℕ) : ℝ)) * common n j r := by
  let l := List.ofFn v
  have sort : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb ab
    simpa [l] using inc (show (⟨a, by simpa [l] using ha⟩ : Fin j) < ⟨b, by simpa [l] using hb⟩ from
        ab)
  have e : l.toFinset = univ.image v := by
    ext x
    simp [l, List.mem_ofFn]
  have sz : (B (pool n) r).card = r := by
    rw [rangeB rn, card_range]
  have inside (z) (hz : z ∈ l) : z ∈ B (pool n) r := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    rw [rangeB rn]; exact mem_range.mpr (le i)
  have h := pattern_count l sort inside (a := r - 2 * j) (b := 2 * n - r) (k := n + j - r)
    (by simp only [l, List.length_ofFn, sz]; omega) (by rw [card_range, sz]; omega) (by omega)
  rw [pr, law]
  have eq : count (fun m : Diagram n ↦ completed (snapshot m) r = univ.image v) =
      count (fun m : Diagram n ↦ B (R m) r = l.toFinset) := by
    unfold count
    apply congrArg Finset.card
    apply filter_congr
    intro m _
    rw [completed_R, e]
  rw [eq, h, factor_prod]
  have z (i : Fin j) : (B (pool n) (v i)).card = v i := by
    rw [rangeB ((le i).le.trans rn), card_range]
  simp only [z, Nat.zero_add, Nat.cast_mul, Nat.cast_prod, common]
  ring

private def active {s : S} (m : M s) (r : ℕ) := (B s r).filter (fun x ↦ f m x < r)

private lemma active_size {s} (m : M s) (r : ℕ) : (active m r).card = 2 * (B (R m) r).card := by
  let w (x : ℕ) := if x < r ∧ f m x < r then 1 else 0
  have e : active m r = s.filter (fun x ↦ x < r ∧ f m x < r) := by
    ext
    simp [active, B, and_assoc]
  rw [e, card_filter]
  change ∑ x ∈ s, w x = _
  rw [decomp, B, card_filter, mul_sum]
  apply sum_congr rfl
  intro z hz
  have lt := (inR.mp hz).2
  by_cases a : z < r <;> simp [w, flip, a, show z < r → f m z < r from lt.trans]

private def restrictM {s : S} (m : M s) (u : S) (sub : u ⊆ s) (cl : ∀ a ∈ u, f m a ∈ u) : M u :=
    make u (f m) cl (fun a _ ↦ flip m a) (fun _ h ↦ distinct m (sub h))

private def patch {s u : S} (sub : u ⊆ s) (m : M u) (p : M (s \ u)) : M s := by
  apply make s (fun x ↦ if x ∈ u then f m x else f p x)
  · intro x xs
    by_cases h : x ∈ u
    · rw [ite_eq_left h]
      exact sub (inside m h)
    · rw [ite_eq_right h]
      exact (mem_sdiff.mp (inside p (mem_sdiff.mpr ⟨xs, h⟩))).1
  · intro x xs
    by_cases h : x ∈ u
    · rw [ite_eq_left h, ite_eq_left (inside m h), flip]
    · rw [ite_eq_right h, ite_eq_right (mem_sdiff.mp (inside p (mem_sdiff.mpr ⟨xs, h⟩))).2, flip]
  · intro x xs
    by_cases h : x ∈ u
    · rw [ite_eq_left h]
      exact distinct m h
    · rw [ite_eq_right h]
      exact distinct p (mem_sdiff.mpr ⟨xs, h⟩)
-- Split off all stubs that belong to internal prefix chords, not just their right ends.

private lemma active_count {s u : S} {r} (sub : u ⊆ B s r) :
    count (fun m : M s ↦ active m r = u) = Fintype.card (M u) * blanks (s \ u) r := by
  classical
  have us := sub.trans (show B s r ⊆ s from filter_subset ..)
  let A := {m : M s // active m r = u}
  let D := {p : M (s \ u) // B (R p) r = ∅}
  have hit (m : A) {x} (h : x ∈ u) : f m.val x ∈ u := by
    have y := m.2.symm ▸ h
    change x ∈ active m.val r at y
    apply (show f m.val x ∈ active m.val r → f m.val x ∈ u from fun z ↦ Eq.mp (congrArg (fun U : S ↦
        f m.val x ∈ U) m.2) z)
    rw [active, mem_filter, inB, flip]
    exact ⟨⟨inside _ (us h), (mem_filter.mp y).2⟩, (inB.mp (sub h)).2⟩
  have outer (m : A) {x} (h : x ∈ s \ u) : f m.val x ∈ s \ u :=
      mem_sdiff.mpr ⟨inside _ (mem_sdiff.mp h).1, fun z ↦
      (mem_sdiff.mp h).2 (flip m.val x ▸ hit m z)⟩
  let split (m : A) : M u × D :=
    (restrictM m.val u us (fun _ h ↦ hit m h),
      ⟨restrictM m.val (s \ u) sdiff_subset (fun _ h ↦ outer m h), blank_iff.mpr (fun x hx ↦ by
        rw [show f (restrictM m.val (s \ u) _ _) x = f m.val x from mk_at (inB.mp hx).1]
        by_contra! no
        exact (mem_sdiff.mp (inB.mp hx).1).2
          (m.2 ▸ mem_filter.mpr ⟨inB.mpr ⟨(mem_sdiff.mp (inB.mp hx).1).1, (inB.mp hx).2⟩, no⟩))⟩)
  have combo (v : M u × D) : active (patch us v.1 v.2.val) r = u := by
    ext x
    rw [active, mem_filter]
    by_cases h : x ∈ u
    · have l := sub (inside v.1 h)
      refine iff_of_true ⟨sub h, ?_⟩ h
      rw [show f (patch us v.1 v.2.val) x = (if x ∈ u then f v.1 x else f v.2.val x)
        from mk_at (us h), ite_eq_left h]
      exact (inB.mp l).2
    · refine iff_of_false (fun ⟨hx, p⟩ ↦ ?_) h
      have xs := (inB.mp hx).1
      have a := blank_iff.mp v.2.2 x (inB.mpr ⟨mem_sdiff.mpr ⟨xs, h⟩, (inB.mp hx).2⟩)
      rw [show f (patch us v.1 v.2.val) x = (if x ∈ u then f v.1 x else f v.2.val x) from mk_at xs,
        ite_eq_right h] at p
      omega
  let un (v : M u × D) : A := ⟨patch us v.1 v.2.val, combo v⟩
  have pm (v : M u × D) {x} (hx : x ∈ s) :
      f (un v).val x = (if x ∈ u then f v.1 x else f v.2.val x) := by
    change f (patch us v.1 v.2.val) x = _
    unfold patch
    rw [mk_at hx]
  have left (m : A) {x} (hx : x ∈ u) : f (split m).1 x = f m.val x := by
    dsimp only [split, restrictM]
    rw [mk_at hx]
  have right (m : A) {x} (hx : x ∈ s \ u) : f (split m).2.val x = f m.val x := by
    dsimp only [split, restrictM]
    rw [mk_at hx]
  let equiv : A ≃ M u × D := {
    toFun := split
    invFun := un
    left_inv := fun m ↦ by
      apply Subtype.ext
      apply ext_m
      intro x hx
      rw [pm _ hx]
      by_cases h : x ∈ u
      · rw [ite_eq_left h, left m h]
      · rw [ite_eq_right h, right m (mem_sdiff.mpr ⟨hx, h⟩)]
    right_inv := fun v ↦ by
      apply Prod.ext
      · apply ext_m
        intro x hx
        rw [left (un v) hx, pm v (us hx), ite_eq_left hx]
      · apply Subtype.ext
        apply ext_m
        intro x hx
        rw [right (un v) hx, pm v (mem_sdiff.mp hx).1, ite_eq_right (mem_sdiff.mp hx).2] }
  have eq := Fintype.card_congr equiv
  change Fintype.card {m : M s // active m r = u} = Fintype.card (M u × {p : M (s \ u) //
      B (R p) r = ∅}) at eq
  rw [Fintype.card_prod, Fintype.card_subtype (p := fun m : M s ↦ active m r = u),
    Fintype.card_subtype (p := fun p : M (s \ u) ↦ B (R p) r = ∅)] at eq
  exact eq

private lemma atom_internal {n r j} (lo : 2 * j ≤ r) (hi : r ≤ n + j) (rn : r ≤ 2 * n) :
    probability (fun s : PASnapshot 1 n ↦ (completed s r).card = j) = ((r.choose (2 * j) : ℝ) *
    O j) * common n j r := by
  classical
  let U := (range r).powersetCard (2 * j)
  have equiv (m : Diagram n) : (completed (snapshot m) r).card = j ↔ active m r ∈ U := by
    rw [completed_R, mem_powersetCard, active_size]
    have sub : active m r ⊆ range r := fun x h ↦ mem_range.mpr (inB.mp (mem_filter.mp h).1).2
    constructor
    · intro e
      exact ⟨sub, by omega⟩
    · rintro ⟨_, e⟩
      omega
  have row (u) (hu : u ∈ U) : count (fun m : Diagram n ↦ active m r = u) = O j * ((2 *
      n - r).descFactorial (r - 2 * j) * O (n + j - r)) := by
    obtain ⟨ur, sz⟩ := mem_powersetCard.mp hu
    have sub := ur.trans (range_mono rn)
    rw [active_count (r := r) (by simpa only [pool, rangeB rn] using ur), total sz]
    congr 1
    apply blank_count
    · have eq : B (pool n \ u) r = range r \ u := by
        ext x
        rw [inB, Finset.mem_sdiff, Finset.mem_sdiff, mem_range, mem_range]
        constructor
        · rintro ⟨⟨_, ne⟩, l⟩
          exact ⟨l, ne⟩
        · rintro ⟨l, no⟩
          exact ⟨⟨by omega, no⟩, l⟩
      rw [eq, card_sdiff_of_subset ur, card_range, sz]
    · rw [card_sdiff_of_subset sub, card_range, sz]
      omega
    · omega
  rw [pr, law]
  unfold count
  have E (m : Diagram n) : (completed (snapshot m) r).card = j ↔ active m r ∈ U := equiv m
  have cc := filter_congr (s := univ) (fun m _ ↦ E m)
  unfold count at row
  rw [cc, ← sum_card_fiberwise_eq_card_filter (g := fun m : Diagram n ↦ active m r) univ U,
    sum_congr rfl row, sum_const, nsmul_eq_mul]
  dsimp [U]
  rw [card_powersetCard, card_range]
  push_cast
  unfold common
  ring

private lemma odd_ratio (N a : ℕ) (le : a ≤ N) :
    (2 * N).descFactorial (2 * a) * O (N - a) = 2 ^ a * N.descFactorial a * O N := by
  induction a with
  | zero =>
    simp
  | succ a ih =>
    have l : a ≤ N := by
      omega
    have e : N - a = (N - (a + 1)) + 1 := by
      omega
    have h := ih l
    rw [e, O] at h
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, pow_succ, show 2 * N - (2 * a + 1) = 2 * (N - (a + 1)) + 1 by omega,
      show 2 * N - 2 * a = 2 * (N - a) by omega]
    calc
      _ = 2 * (N - a) * ((2 * N).descFactorial (2 * a) * ((2 * (N - (a + 1)) + 1) * O (N - (a +
          1)))) := by
        ring
      _ = _ := by
        rw [h]
        ring

private def avoidProb (N a : ℕ) : ℝ := 2 ^ a * (N.descFactorial a : ℝ) / (2 * N).descFactorial a

private lemma common_avoid {n j r} (lo : 2 * j ≤ r) (hi : r ≤ n + j) :
    common n j r = (O (n - j) : ℝ) / O n * avoidProb (n - j) (r - 2 * j) := by
  let N := n - j
  let a := r - 2 * j
  have le : a ≤ N := by
    dsimp [a, N]
    omega
  have b : 2 * n - r = 2 * N - a := by
    dsimp [a, N]
    omega
  have c : n + j - r = N - a := by
    dsimp [a, N]
    omega
  have eq := Nat.descFactorial_mul_descFactorial (n := 2 * N) (k := a) (m := 2 * a) (by omega)
  rw [show 2 * a - a = a by omega] at eq
  have h := odd_ratio N a le
  rw [← eq] at h
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  unfold common
  rw [b, c]
  change ((2 * N - a).descFactorial a : ℝ) * O (N - a) / O n = (O N : ℝ) / O n * avoidProb N a
  unfold avoidProb
  have pos : (0 : ℝ) < (2 * N).descFactorial a :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have odd : (0 : ℝ) < O n := Nat.cast_pos.mpr (O_pos n)
  field_simp
  linear_combination h'

private def avoidTerm (N i : ℕ) : ℝ := (2 * ((N : ℝ) - i)) / (2 * N - i)

private lemma avoid_prod {N a} (le : a ≤ N) : avoidProb N a = ∏ i ∈ range a, avoidTerm N i := by
  induction a with
  | zero =>
    simp [avoidProb]
  | succ a ih =>
    rw [prod_range_succ, ← ih (by omega)]
    unfold avoidProb avoidTerm
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast [Nat.cast_sub (show a ≤ N by omega), Nat.cast_sub (show a ≤ 2 * N by omega)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private lemma triangle (a : ℕ) : (∑ i ∈ range a, (i : ℝ)) = a * (a - 1) / 2 := by
  induction a with
  | zero =>
    norm_num
  | succ a ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring
-- Bound each log factor above by minus i/(2N) and below by minus i/(2(N-a)).

private lemma log_bounds {N a : ℕ} (lt : a < N) :
    -((a : ℝ) * (a - 1)) / (4 * ((N : ℝ) - a)) ≤ Real.log (avoidProb N a) ∧
    Real.log (avoidProb N a) ≤ -((a : ℝ) * (a - 1)) / (4 * N) := by
  have AN : (a : ℝ) < N := by
    exact_mod_cast lt
  have Npos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have divs (i : ℕ) (li : i < a) : -(i : ℝ) / (2 * (N - a : ℝ)) ≤ Real.log (avoidTerm N i) ∧
      Real.log (avoidTerm N i) ≤ -(i : ℝ) / (2 * N) := by
    have ia : (i : ℝ) < a := by
      exact_mod_cast li
    have pos : (0 : ℝ) < 2 * ((N : ℝ) - i) := by
      linarith
    have den : (0 : ℝ) < 2 * (N : ℝ) - i := by
      linarith
    have v := Real.one_sub_inv_le_log_of_pos (div_pos pos den)
    have w := Real.log_le_sub_one_of_pos (div_pos pos den)
    unfold avoidTerm
    constructor
    · apply le_trans _ v
      rw [inv_div, one_sub_div pos.ne', show 2 * ((N : ℝ) - i) - (2 * N - i) = -(i : ℝ) by ring,
        div_le_div_iff₀ (by linarith) pos]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr ia.le)]
    · apply w.trans
      rw [div_sub_one den.ne', div_le_div_iff₀ den (by positivity)]
      nlinarith [sq_nonneg (i : ℝ)]
  have acc := triangle a
  have nz (i) (hi : i ∈ range a) : avoidTerm N i ≠ 0 := by
    have l : (i : ℝ) < N := by
      exact_mod_cast (lt_trans (mem_range.mp hi) lt)
    unfold avoidTerm
    apply ne_of_gt
    apply div_pos <;> linarith
  rw [avoid_prod lt.le, Real.log_prod nz]
  have lower := sum_le_sum (s := range a) (fun i hi ↦ (divs i (mem_range.mp hi)).1)
  have upper := sum_le_sum (s := range a) (fun i hi ↦ (divs i (mem_range.mp hi)).2)
  rw [← sum_div, sum_neg_distrib, acc] at lower upper
  have algebra (b : ℝ) : -(a * (a - 1 : ℝ) / 2) / (2 * b) = -(a * (a - 1 : ℝ)) / (4 * b) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [algebra] at lower upper
  exact ⟨lower, upper⟩

private def scale (n : ℕ) : ℝ := 2 * Real.sqrt n

private lemma scale_limit : Tendsto scale atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)

private lemma scale_sq (n : ℕ) : scale n ^ 2 = 4 * (n : ℝ) := by
  rw [scale, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private lemma scale_ratio : Tendsto (fun n : ℕ ↦ scale n / n) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).sqrt.const_mul 2
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n pos
  have nz : (0 : ℝ) < n := Nat.cast_pos.mpr pos
  change 2 * (Real.sqrt (n : ℝ))⁻¹ = _
  unfold scale
  have sq := Real.sq_sqrt nz.le
  have s := Real.sqrt_pos.mpr nz
  field_simp
  nlinarith only [sq]

private lemma shift_scale {r : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (r n : ℝ) /
    scale n) atTop (𝓝 x)) (d : ℕ) : Tendsto (fun n ↦ ((r n - d : ℕ) :
    ℝ) / scale n) atTop (𝓝 x) := by
  have small := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have small' := tendsto_const_nhds.div_atTop (a := (d : ℝ)) scale_limit
  have lower := h.sub small'
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower h _ _
  · apply Eventually.of_forall
    intro n
    change (r n : ℝ) / scale n - d / scale n ≤ _
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
    exact_mod_cast (show (r n : ℤ) - d ≤ (r n - d : ℕ) by omega)
  · apply Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
    exact_mod_cast Nat.sub_le (r n) d

private lemma avoid_limit {r : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (r n : ℝ) /
    scale n) atTop (𝓝 x)) (j : ℕ) : Tendsto (fun n ↦ avoidProb (n - j) (r n - 2 *
    j)) atTop (𝓝 (Real.exp (-x ^ 2))) := by
  let N (n : ℕ) := n - j
  let a (n : ℕ) := r n - 2 * j
  have scaled := shift_scale h (2 * j)
  change Tendsto (fun n ↦ (a n : ℝ) / scale n) _ _ at scaled
  have a0 := scaled.mul scale_ratio
  rw [mul_zero] at a0
  have aRatio : Tendsto (fun n ↦ (a n : ℝ) / n) atTop (𝓝 0) := by
    apply a0.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0 < scale n := by
      unfold scale
      positivity
    change _ / scale n * (scale n / n) = _
    field_simp
  have Nr : Tendsto (fun n ↦ (N n : ℝ) / n) atTop (𝓝 1) := by
    have q := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat
        (j : ℝ))
    rw [sub_zero] at q
    apply q.congr'
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    unfold N
    rw [Nat.cast_sub (by omega : j ≤ n)]
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have fits := (tendsto_order.mp aRatio).2 (1 / 2) (by norm_num)
  have room := (tendsto_order.mp Nr).1 (1 / 2) (by norm_num)
  have bound : ∀ᶠ n in atTop, a n < N n := by
    filter_upwards [fits, room] with n lo hi
    have z := lt_trans lo hi
    by_contra! no
    have rev : (N n : ℝ) / n ≤ (a n : ℝ) / n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr no) (by positivity)
    exact (not_lt_of_ge rev) z
  have one := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) scale_limit
  have minus := scaled.sub one
  rw [sub_zero] at minus
  have num := scaled.mul minus
  rw [← sq] at num
  have num' : Tendsto (fun n ↦ (a n : ℝ) * (a n - 1) / (4 * n)) atTop (𝓝 (x ^ 2)) := by
    apply num.congr
    intro n
    change _ * ( _ / scale n - 1 / scale n) = _
    rw [← sub_div, div_mul_div_comm, ← sq, scale_sq]
  have upper := num'.neg.div Nr (by norm_num)
  have lower := num'.neg.div (Nr.sub aRatio) (by norm_num)
  norm_num only [sub_zero, div_one] at lower upper
  have logs : Tendsto (fun n ↦ Real.log (avoidProb (N n) (a n))) atTop (𝓝 (-x ^ 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ _ <;> filter_upwards [bound,
        eventually_ge_atTop 1] with n hn np <;> have pos : (0 : ℝ) < n := Nat.cast_pos.mpr np
    · have z := (log_bounds hn).1
      apply le_trans _ z
      apply le_of_eq
      change - (_ / (4 * (n : ℝ))) / ((N n : ℝ) / n - (a n : ℝ) / n) = _
      rw [← sub_div]
      field_simp
    · have z := (log_bounds hn).2
      apply z.trans
      apply le_of_eq
      change _ = -(_ / (4 * (n : ℝ))) / ((N n : ℝ) / n)
      field_simp
  apply (Real.continuous_exp.continuousAt.tendsto.comp logs).congr'
  filter_upwards [bound] with n hn
  apply Real.exp_log
  unfold avoidProb
  apply div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn.le)))
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))

private lemma congr_pr {n} {P Q : PASnapshot 1 n → Prop} (eq : ∀ m : Diagram n, P (snapshot m) ↔
    Q (snapshot m)) : probability P = probability Q := by
  classical
  rw [pr, pr]
  unfold law count
  rw [filter_congr (fun m _ ↦ eq m)]

private lemma sum_events {n} (s : S) (Y : PASnapshot 1 n → ℕ) :
    probability (fun v ↦ Y v ∈ s) = ∑ j ∈ s, probability (fun v ↦ Y v = j) := by
  classical
  simp_rw [pr, law, count]
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

private lemma surv {n k} (pos : 0 < k) (le : k ≤ n) (r : ℕ) :
    probability (fun s : PASnapshot 1 n ↦ r < oldest s k) = ∑ j ∈ range k, probability
    (fun s : PASnapshot 1 n ↦ (completed s r).card = j) := by
  rw [← sum_events]
  apply congr_pr
  intro m
  let i : Fin n := ⟨k - 1, by omega⟩
  have e : k = i.val + 1 := by
    dsimp [i]
    omega
  rw [e, degree_prefix, completed_R, mem_range]
  let z := (close m i).val
  change r < z + 1 ↔ rank (R m) r < i.val + 1
  have rz : rank (R m) z = i.val := rank_ith i
  constructor
  · intro l
    have c := rank_mono (R m) (show r ≤ z by omega)
    omega
  · intro l
    by_contra! q
    have c := rank_lt (show z ∈ R m from (close m i).2) (show z < r by omega)
    omega

private def joint {n k} (v : Fin k → ℕ) (s : PASnapshot 1 n) := ∀ i :
    Fin k, oldest s (i.val + 1) = v i + 1

private instance jointDecidable {n k} (v : Fin k → ℕ) (s : PASnapshot 1 n) :
    Decidable (joint v s) := by
  unfold joint
  infer_instance

private lemma joint_eq {n k} (hn : k + 1 ≤ n) (v : Fin (k + 1) → ℕ) (inc : StrictMono v) :
    probability (joint v : PASnapshot 1 n → Prop) = probability (fun s : PASnapshot 1 n ↦
    completed s (v (Fin.last k) + 1) = univ.image v) := by
  apply congr_pr
  intro m
  rw [completed_R]
  let r := v (Fin.last k) + 1
  let T := B (R m) r
  let emb (i : Fin (k + 1)) : Fin n := ⟨i.val, by omega⟩
  let W (i : Fin (k + 1)) := (close m (emb i)).val
  have mono : StrictMono W := fun _ _ h ↦ (close m).strictMono (show emb _ < emb _ from h)
  have mW (i) : W i ∈ R m := (close m (emb i)).2
  have near (i) : v i < r := Nat.lt_succ_of_le (inc.monotone (Fin.le_last i))
  have deg (i) : oldest (snapshot m) (i.val + 1) = W i + 1 := degree_prefix m (emb i)
  change joint v (snapshot m) ↔ T = univ.image v
  constructor
  · intro h
    have z (i) : W i = v i := Nat.succ.inj ((deg i).symm.trans (h i))
    ext x
    constructor
    · intro hx
      obtain ⟨mem, l⟩ := inB.mp hx
      obtain ⟨j, eq⟩ := (close m).surjective ⟨x, mem⟩
      have eq' := congrArg Subtype.val eq
      change (close m j).val = x at eq'
      have bound : j ≤ emb (Fin.last k) :=
          (close m).le_iff_le.mp (show (close m j).val ≤ W (Fin.last k) by rw [eq', z]; omega)
      let i : Fin (k + 1) := ⟨j.val, by change j.val ≤ k at bound; omega⟩
      exact mem_image.mpr ⟨i, mem_univ _, (z i).symm.trans eq'⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact inB.mpr ⟨z i ▸ mW i, near i⟩
  · intro eq
    have ts : T.card = k + 1 := by
      rw [eq, card_image_of_injective _ inc.injective, card_univ, Fintype.card_fin]
    have vt (i) : v i ∈ T := eq.symm ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have ve := orderEmbOfFin_unique ts vt inc
    intro i
    rw [deg]
    congr 1
    apply Eq.symm
    apply (rank_iff (s := R m) (sz := rs m) (inB.mp (vt i)).1 (emb i)).mp
    have zi : (ith T ts i).val = v i := congrFun ve.symm i
    have rankEq := rank_ith (s := T) (sz := ts) i
    rw [zi] at rankEq
    have e : B T (v i) = B (R m) (v i) := by
      ext x
      simp only [T, inB]
      have a := near i
      constructor
      · rintro ⟨⟨a, _⟩, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, by omega⟩, b⟩
    unfold rank at rankEq ⊢
    rw [e] at rankEq
    exact rankEq

private def coeff (n j : ℕ) := (2 * (n : ℝ)) ^ j * (O (n - j) : ℝ) / O n

private lemma coeff_limit (j : ℕ) : Tendsto (fun n ↦ coeff n j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simp [coeff, show ∀ n : ℕ, (O n : ℝ) ≠ 0 from fun n ↦ Nat.cast_ne_zero.mpr (O_pos n).ne']
  | succ j ih =>
    have small := tendsto_const_div_atTop_nhds_zero_nat ((j : ℝ) + 1 / 2)
    have den := (tendsto_const_nhds (x := (1 : ℝ))).sub small
    have z := ih.div den (by norm_num)
    norm_num only [sub_zero, div_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have l : n - j = n - (j + 1) + 1 := by
      omega
    change coeff n j / (1 - ((j : ℝ) + 1 / 2) / n) = _
    unfold coeff
    rw [l, O, Nat.cast_mul, pow_succ]
    push_cast [Nat.cast_sub hn]
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have u : (j : ℝ) + 1 ≤ n := by
      exact_mod_cast hn
    have r : (n : ℝ) - ((j : ℝ) + 1 / 2) ≠ 0 := by
      linarith
    rw [show (1 : ℝ) - ((j : ℝ) + 1 / 2) / n = (n - (j + 1 / 2)) / n by field_simp]
    have odd : (O n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (O_pos n).ne'
    field_simp
    ring_nf
    have nz : -1 + (n : ℝ) * 2 - j * 2 ≠ 0 := by
      linarith
    linear_combination (O (n - (1 + j)) : ℝ) * mul_inv_cancel₀ nz

private lemma first_order {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) /
    scale n) atTop (𝓝 x)) : Tendsto (fun n ↦ (r n : ℝ) / n) atTop (𝓝 0) := by
  have h := H.mul scale_ratio
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : scale n ≠ 0 := by
    unfold scale
    positivity
  change (_ / scale n) * (scale n / n) = _
  field_simp

private lemma eventually_small {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) /
    scale n) atTop (𝓝 x)) : ∀ᶠ n in atTop, r n ≤ n := by
  filter_upwards [(tendsto_order.mp (first_order H)).2 1 (by norm_num),
      eventually_ge_atTop 1] with n h hn
  have nz : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_one nz] at h
  exact_mod_cast h.le

private lemma grows {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) / scale n) atTop (𝓝 x))
    (pos : 0 < x) : Tendsto r atTop atTop := by
  have z := H.pos_mul_atTop pos scale_limit
  have t : Tendsto (fun n ↦ (r n : ℝ)) atTop atTop := by
    apply z.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (r n : ℝ) / scale n * scale n = _
    exact div_mul_cancel₀ _ (by unfold scale; positivity)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [t.eventually_ge_atTop (b : ℝ)] with n h
  exact_mod_cast h

private lemma normalized {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) / scale n) atTop (𝓝 x))
    (j) (enough : ∀ᶠ n in atTop, 2 * j ≤ r n) :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ j * common n j (r n)) atTop (𝓝 (Real.exp (-x ^ 2))) := by
  have z := (coeff_limit j).mul (avoid_limit H j)
  rw [one_mul] at z
  apply z.congr'
  filter_upwards [enough, eventually_small H] with n h le
  rw [common_avoid h (by omega)]
  unfold coeff
  ring

private lemma falling_normalized {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) /
    scale n) atTop (𝓝 x)) (a : ℕ) : Tendsto (fun n ↦ ((r n).descFactorial a :
    ℝ) / (scale n) ^ a) atTop (𝓝 (x ^ a)) := by
  induction a with
  | zero =>
    simp
  | succ a ih =>
    have z := (shift_scale H a).mul ih
    rw [← pow_succ'] at z
    apply z.congr
    intro n
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    rw [div_mul_div_comm]

private lemma odd_fac (j : ℕ) : O j * (2 ^ j * j.factorial) = (2 * j).factorial := by
  induction j with
  | zero =>
    simp [O]
  | succ j ih =>
    rw [O, pow_succ, Nat.factorial_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), ← ih]
    ring

private lemma atom_lim {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) / scale n) atTop (𝓝 x))
    (j : ℕ) (enough : ∀ᶠ n in atTop, 2 * j ≤ r n) :
    Tendsto (fun n ↦ probability (fun s : PASnapshot 1 n ↦ (completed s (r n)).card =
    j)) atTop (𝓝 (Real.exp (-x ^ 2) * x ^ (2 * j) / j.factorial)) := by
  have z := ((normalized H j enough).mul (falling_normalized H (2 * j))).div_const (j.factorial : ℝ)
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1, enough, eventually_small H] with n nz lo hi
  rw [atom_internal lo (by omega) (by omega)]
  rw [show 2 * j = j * 2 by omega, pow_mul, ← pow_mul (scale n)]
  rw [show j * 2 = 2 * j by omega, pow_mul, scale_sq, show 4 * (n : ℝ) = 2 * (2 * (n : ℝ)) by ring,
    mul_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← odd_fac, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow]
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr nz
  field_simp
  ring_nf
  rw [show (2 : ℝ) ^ (j * 2) = 4 ^ j by rw [mul_comm j 2, pow_mul]; norm_num]

private lemma joint_lim {k} (v : ℕ → Fin (k + 1) → ℕ) (x : Fin (k + 1) → ℝ) (pos : ∀ i,
    0 < x i) (inc : StrictMono x) (H : ∀ i, Tendsto (fun n ↦ ((v n i) : ℝ) / scale n) atTop
    (𝓝 (x i))) : Tendsto (fun n ↦ (scale n) ^ (k + 1) * probability (joint (v n) : PASnapshot 1 n →
    Prop)) atTop (𝓝 (2 ^ (k + 1) * (∏ i, x i) * Real.exp (-(x (Fin.last k)) ^ 2))) := by
  let r (n : ℕ) := v n (Fin.last k) + 1
  have e := (H (Fin.last k)).add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) scale_limit)
  rw [add_zero] at e
  have hr : Tendsto (fun n ↦ (r n : ℝ) / scale n) atTop (𝓝 (x (Fin.last k))) := by
    apply e.congr
    intro n
    change _ / scale n + 1 / scale n = _
    unfold r
    push_cast
    rw [add_div]
  have big := (grows hr (pos _)).eventually_ge_atTop (2 * (k + 1))
  have order : ∀ᶠ n in atTop, StrictMono (v n) := by
    apply (Filter.eventually_all).mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases l : i < j
    · filter_upwards [(H i).eventually_lt (H j) (inc l)] with n h _
      by_contra! no
      exact (not_lt_of_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr no)
          (by unfold scale; positivity))) h
    · exact Eventually.of_forall (fun _ h ↦ (l h).elim)
  have main := normalized hr (k + 1) big
  have pro := tendsto_finsetProd univ (fun (i : Fin (k + 1)) _ ↦ shift_scale (H i) (2 * i.val))
  have z := (pro.mul main).const_mul ((2 : ℝ) ^ (k + 1))
  rw [← mul_assoc] at z
  apply z.congr'
  filter_upwards [order, big, eventually_small hr, eventually_ge_atTop (k + 1),
      eventually_ge_atTop 1] with n o lo hi kn nz
  dsimp only [r] at hi
  rw [joint_eq kn (v n) o, pattern _ o (fun i ↦ Nat.lt_succ_of_le (o.monotone (Fin.le_last i))) lo
    (by omega) (by omega)]
  change 2 ^ (k + 1) * ((∏ i : Fin (k + 1), (_ / scale n)) * ((2 * (n : ℝ)) ^ (k + 1) *
      common n (k + 1) (r n))) = _
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have sc := scale_sq n
  have ap : 0 < scale n := by
    unfold scale
    positivity
  field_simp
  rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, sc, show 4 * (n : ℝ) = 2 * (2 * (n : ℝ)) by ring,
    mul_pow]
  dsimp only [r]
  simp only [Nat.succ_eq_add_one]
  ring_nf
  rw [show (2 : ℝ) ^ (k * 2) = 4 ^ k by rw [mul_comm k 2, pow_mul]; norm_num]

private lemma surv_limit {r : ℕ → ℕ} {x : ℝ} (H : Tendsto (fun n ↦ (r n : ℝ) / scale n) atTop (𝓝 x))
    (xp : 0 < x) {k} (pos : 0 < k) : Tendsto (fun n ↦ probability (fun s : PASnapshot 1 n ↦
    r n < oldest s k)) atTop (𝓝 (Real.exp (-x ^ 2) * ∑ j ∈ range k, x ^ (2 * j) /
    j.factorial)) := by
  rw [mul_sum]
  have z := tendsto_finsetSum (range k) (fun j _ ↦
      atom_lim H j ((grows H xp).eventually_ge_atTop (2 * j)))
  simp only [mul_div_assoc] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (surv pos hn (r n)).symm

private lemma floor_scale {x : ℝ} (xp : 0 ≤ x) :
    Tendsto (fun n ↦ (⌊x * scale n⌋₊:ℝ) / scale n) atTop (𝓝 x) := by
  have low := (tendsto_const_nhds (x := x)).sub (tendsto_const_nhds.div_atTop (a :=
      (1 : ℝ)) scale_limit)
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ _ <;>
      filter_upwards [eventually_ge_atTop 1] with n hn <;> have pos : 0 < scale n := by
    unfold scale
    positivity
  · have h := Nat.lt_floor_add_one (x * scale n)
    change x - 1 / scale n ≤ _
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith
  · exact (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg xp pos.le))

private lemma cdf {k} (kp : 0 < k) {x : ℝ} (xp : 0 ≤ x) :
    Tendsto (fun n ↦ probability (fun s : PASnapshot 1 n ↦ x < (oldest s k : ℝ) / scale n)) atTop
    (𝓝 (Real.exp (-x ^ 2) * ∑ j ∈ range k, x ^ (2 * j) / j.factorial)) := by
  classical
  by_cases zero : x = 0
  · subst x
    have sum : (∑ j ∈ range k, (0 : ℝ) ^ (2 * j) / j.factorial) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr kp)]
      · norm_num
      · intro j _ ne
        rw [zero_pow (by omega : 2 * j ≠ 0), zero_div]
    rw [sum]
    norm_num
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    symm
    rw [pr, law, count, filter_true_of_mem, card_univ, total (s := pool n) (k := n) (card_range _),
      div_self (Nat.cast_ne_zero.mpr (O_pos _).ne')]
    intro m _
    let i : Fin n := ⟨k - 1, by omega⟩
    have e : k = i.val + 1 := by
      dsimp [i]
      omega
    rw [e, degree_prefix]
    apply div_pos (by positivity)
    unfold scale
    have np : 0 < n := by
      omega
    positivity
  · have z := surv_limit (floor_scale xp) (lt_of_le_of_ne xp (Ne.symm zero)) kp
    apply z.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply congr_pr
    intro m
    have sc : 0 < scale n := by
      unfold scale
      positivity
    rw [Nat.floor_lt (mul_nonneg xp sc.le), lt_div_iff₀ sc]

private lemma full_law {t} (P : PASnapshot 1 (t + 1) → Prop) [DecidablePred P] :
    probability P = ∑ s ∈ univ.filter P, ((barabasiAlbert 1 (by decide)).val t s).toReal := by
  classical
  simp_rw [ba_atom]
  rw [pr, law]
  unfold law
  simp only [count]
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  simp

/-- **Closing positions.** Positions are zero-based. The $(i+1)$-st closing position plus
one is the total degree of the oldest $i+1$ vertices, not the degree of just one vertex.

Source: derived for the base `paDegree` LCD model. -/
@[expose] public def closingStubs {n} (m : Diagram n) :=
    (range (2 * n)).filter (fun x ↦ if h : x ∈ range (2 * n) then (m.val ⟨x, h⟩).val < x else False)

private lemma cs_eq {n} (m : Diagram n) : closingStubs m = R m := by
  unfold closingStubs R
  apply filter_congr
  intro x hx
  simp [f, hx]

/-- **Insert a chord at a specified gap.** Open it at the selected gap in the old
ordered stubs and close it at the new rightmost stub. The last gap makes a loop.

Source: constructed here for `paNextTarget` in the base LCD model. -/
public def insertChord {n} (m : Diagram n) (g : Fin (2 * n + 1)) :=
    grow m (Nat.le_of_lt_succ g.isLt)

/-- **Insertion of closing positions.** Earlier closers retain their order; those
at or after the chosen gap shift one position to the right.

Source: derived for the base LCD model. -/
public theorem insert_closers {n} (m : Diagram n) (g : Fin (2 * n + 1)) :
    closingStubs (insertChord m g) =
      insert (2 * n + 1) ((closingStubs m).image (fun x ↦ if x < g.val then x else x + 1)) := by
  rw [cs_eq, cs_eq]
  exact growR _ m

/-- **Uniform insertion counts every pairing once.** The unique chord meeting the
last position recovers the gap and the earlier matching by deletion and relabeling.

Source: derived for the base LCD model. -/
public theorem insertion_census {n} (P : Diagram (n + 1) → Prop) :
    Nat.card {m // P m} =
      ∑ g : Fin (2 * n + 1), Nat.card {m : Diagram n // P (insertChord m g)} := by
  classical
  simp_rw [← count_card]
  exact sum_grow P

/-- **Oldest degrees from chord positions.** The locations of the block closers
are the cumulative degree sums minus one, as sets even after filtering at the cutoff.

Source: derived here from endpoint-incidence degrees in `PreferentialAttachment`. -/
public theorem completed_snapshot {n} (m : Diagram n) (r : ℕ) :
    completed (snapshot m) r = (closingStubs m).filter (· < r) := by
  rw [completed_R, cs_eq]
  rfl

/-- **A degree sum is one specific closing position.** The block ending at the closer with
exactly $i$ earlier closers contains the last stub contributing to the first $i+1$ degrees.

Source: derived for `paDegree` from the ordered LCD diagram representation. -/
public theorem oldest_is_closer {n} (m : Diagram n) (i : Fin n) :
    ∃ z ∈ closingStubs m, ((closingStubs m).filter (· < z)).card = i.val ∧
      oldest (snapshot m) (i.val + 1) = z + 1 := by
  rw [cs_eq]
  exact ⟨(close m i).val, (close m i).2, rank_ith i, degree_prefix m i⟩

/-- **Single insertion uses the LCD kernel.** Old edges keep their labels; the new
edge points from the arriving vertex to a target sampled by the base `paNextTarget`.
The statement conditions on the entire old pairing, not just the degree sequence.

Source: `paNextTarget_weights` in the base LCD model for the kernel. The uniform-gap
realization is derived here. -/
public theorem insertion_kernel {t} (m : Diagram (t + 1)) :
    (∀ g, IsExtension (snapshot m) (snapshot (insertChord m g)) ∧
      NewEdgesOriented (m := 1) (t := t) (snapshot (insertChord m g))) ∧ ∀ v : Fin (t + 2),
    (Nat.card {g : Fin (2 * (t + 1) + 1) // (snapshot (insertChord m g)).2 (paNewEdge 0) = v} : ℝ) /
        (2 * (t + 1) + 1 : ℕ) = (paNextTarget (snapshot m) (fun i : Fin 0 ↦ i.elim0) v).toReal := by
  classical
  refine ⟨fun g ↦ ⟨(growth m (Nat.le_of_lt_succ g.isLt)).1,
      (growth m (Nat.le_of_lt_succ g.isLt)).2.1⟩, fun v ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← target_counts]
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro g _
  have eq : (snapshot (insertChord m g)).2 (paNewEdge 0) = target m g :=
      Fin.ext (growth m (Nat.le_of_lt_succ g.isLt)).2.2
  rw [eq]

/-- **Equality with the base snapshot law.** The uniform chord representation
computes every event for the existing `barabasiAlbert 1` PMF, not only expected degrees.

Source: the base `paTargetHistory_transition` is used for its labeled snapshot law. -/
public theorem lcd_law {t} (P : PASnapshot 1 (t + 1) → Prop) [DecidablePred P] :
    probability P = ∑ s ∈ univ.filter P, ((barabasiAlbert 1 (by decide)).val t s).toReal :=
    full_law P

/-- **Number of pairings.** The empty pool has one pairing and $2h$ ordered stubs
have $(2h-1)!!$ unrestricted perfect pairings.

Source: counting by choosing the mate of the last stub, for the LCD representation here. -/
@[expose] public def pairings (h : ℕ) := ∏ i ∈ range h, (2 * i + 1)

private lemma op (h) : O h = pairings h := by
  induction h with
  | zero =>
    simp [O, pairings]
  | succ h ih =>
    rw [O, ih, pairings, pairings, prod_range_succ]
    exact mul_comm ..

/-- **Size of the uniform sample space.** Every unordered matching is counted once,
with neither an orientation choice nor an extra ordering of its chords.

Source: derived here by deleting the chord meeting the last stub. -/
public theorem diagram_count (n : ℕ) : Fintype.card (Diagram n) = pairings n :=
  (total (s := pool n) (k := n) (card_range _)).trans (op n)

/-- **Probability of exactly $j$ closers in a stub prefix.** For $2j\le r\le n+j$, choose
which $2j$ of the first $r$ stubs pair internally. Each other prefix stub needs a distinct
suffix partner. Divide the count of all such pairings by the total number of diagrams.
The formula is not for arbitrary cutoffs: past the last stub the observed set stops changing.

Source: derived here for the base LCD process from the uniform diagram representation. -/
public theorem completed_mass {n r j} (lo : 2 * j ≤ r) (hi : r ≤ n + j) :
    probability (fun s : PASnapshot 1 n ↦ (completed s r).card = j) = (r.choose (2 * j) : ℝ) *
    pairings j * (2 * n - r).descFactorial (r - 2 * j) * pairings (n + j - r) / pairings n := by
  rw [atom_internal lo hi (by omega)]
  unfold common
  simp only [op]
  ring

/-- **Exact labeled degree-prefix atom.** Specify all of the first $k+1$ prefix degree
sums as $v_i+1$, with strictly increasing zero-based closers $v_i$. At closer $v_i$
use the natural-number factor $v_i-2i$ (zero if too early). With
$r=v_k+1$ in the range $2(k+1)\le r\le n+k+1$, the remaining prefix stubs must cross into
the suffix. These endpoint bounds are part of the formula.

Source: derived here for the base LCD snapshot law, not the old-target-only process. -/
public theorem oldest_joint {n k} (v : Fin (k + 1) → ℕ) (inc : StrictMono v)
    (r : ℕ) (last : r = v (Fin.last k) + 1) (lo : 2 * (k + 1) ≤ r) (hi : r ≤ n + (k + 1)) :
    probability (fun s : PASnapshot 1 n ↦ ∀ i, oldest s (i.val + 1) = v i + 1) =
      (∏ i : Fin (k + 1), ((v i - 2 * i.val : ℕ) : ℝ)) *
        ((2 * n - r).descFactorial (r - 2 * (k + 1)) : ℝ) * pairings (n + (k + 1) - r) /
        pairings n := by
  change probability (joint v : PASnapshot 1 n → Prop) = _
  have earlier (i) : v i < r := by rw [last]; exact Nat.lt_succ_of_le (inc.monotone (Fin.le_last i))
  rw [joint_eq (by omega) v inc, ← last, pattern v inc earlier lo hi (by omega)]
  unfold common
  rw [op, op]
  ring

/-- **Local limit of the joint degree-prefix mass.** At strictly ordered positive
limits, the lattice atom times $(2\sqrt n)^{k+1}$ tends to the density
$2^{k+1}(\prod_i x_i)\exp(-x_k^2)$. The result concerns a fixed number of oldest vertices.

Source: derived for the base LCD process using finite pairing counts and logarithmic bounds. -/
public theorem oldest_local_limit {k} (v : ℕ → Fin (k + 1) → ℕ) (x : Fin (k + 1) → ℝ)
    (pos : ∀ i, 0 < x i) (inc : StrictMono x)
    (h : ∀ i, Tendsto (fun n ↦ (v n i : ℝ) / (2 * Real.sqrt n)) atTop (𝓝 (x i))) :
    Tendsto (fun n : ℕ ↦ (2 * Real.sqrt n) ^ (k + 1) *
      probability (fun s : PASnapshot 1 n ↦ ∀ i, oldest s (i.val + 1) = v n i + 1)) atTop
      (𝓝 ((2 : ℝ) ^ (k + 1) * (∏ i, x i) * Real.exp (-(x (Fin.last k)) ^ 2))) :=
  joint_lim v x pos inc h

/-- **Marginal survival at square-root scale.** For fixed $k\ge1$, the sum of the first $k$ degrees,
divided by $2\sqrt n$, has limiting survival $e^{-x^2}\sum_{j < k}x^{2j}/j!$ at every
$x\ge0$. Its square has the integer-shape gamma limit; for $k=1$ this is Rayleigh scaling.

Source: derived here for the base's sequential loop-allowing LCD process. -/
public theorem oldest_survival {k} (kp : 0 < k) {x : ℝ} (xp : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ probability (fun s : PASnapshot 1 n ↦
      x < (oldest s k : ℝ) / (2 * Real.sqrt n))) atTop
      (𝓝 (Real.exp (-x ^ 2) * ∑ j ∈ range k, x ^ (2 * j) / j.factorial)) :=
    cdf kp xp

end MathlibExt.Probability.PreferentialAttachmentOldestDegrees
