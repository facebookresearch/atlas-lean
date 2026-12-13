/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Cyclic core and connectivity of bipartite random mappings

Choose independent uniform functions between two sets of $m,n$ labels, one in each
direction. A two-step turn is an endofunction, but its images need not be independent.
In a specified $a$-by-$b$ rectangle, a directed cycle must stay inside both subsets,
including the turns through the right labels. The probability of no such cycle is
$1-ab/(mn)$. This counts a mutual pair as a directed cycle.

The two maps restrict to bijections between the left and right periodic labels. For
a specified cyclic rectangle of size $k$ on each side, fix the first bijection and
the permutation describing the return on the left. The remaining no-cycle condition
reads only map entries outside that rectangle. Summing the possible restrictions
gives a recursion for the empty-core probability; its factors telescope, yielding
the survival $P(K\ge k)=(m)_k(n)_k/(mn)^k$ for $K$ cyclic labels per side.

Weak components correspond to cycles of the return permutation. Conditional on $K=k$,
the probability of connectivity is $1/k$. Put $s^2=mn/(m+n)$. For diverging sides,
the combined log-survival at $k/s\to x$ tends to $-x^2/2$, regardless of aspect ratio.
The exact connected masses become a Riemann sum on this scale. A Gaussian bound on
the step functions permits integration on the entire half-line, giving the constant
$\sqrt{\pi/2}$ and the conditional half-normal law.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[Exercise 21.3.12, printed p. 489](https://www.math.cmu.edu/~af1p/Book.pdf#page=499), for
the model and bipartite Burtin–Ross problem;
[Lemma 21.7](https://www.math.cmu.edu/~af1p/Book.pdf#page=495)
is its one-type analogue. The rectangular core laws and limits are derived here.
-/

noncomputable section
open Finset Function Equiv Filter Topology MeasureTheory
namespace MathlibExt.Probability.BipartiteRandomMappingCore

/-- **A two-map outcome.** One function is sampled in each direction.

Source: Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public abbrev Draw (L R : Type*) := (L → R) × (R → L)

private def H {L R} (p : Draw L R) := p.2 ∘ p.1

private def Good {L R} [DecidableEq L] (p : Draw L R) (A : Finset L) (B : Finset R)
    (C : Finset L) := C ⊆ A ∧ (∀ x ∈ C, p.1 x ∈ B) ∧ C.image (H p) = C

open scoped Classical in
/-- **Left cyclic labels inside a rectangle.** Take the union of all sets of left
labels carried bijectively onto themselves by a two-step turn inside the specified
sides. A mutual pair is a directed cycle even if it gives only one undirected edge.

Source: Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499)
for the bipartite mapping model and the acyclicity question. -/
public def leftCore {L R : Type*} [DecidableEq L] (p : Draw L R) (A : Finset L)
    (B : Finset R) := (A.powerset.filter (Good p A B)).biUnion id

private lemma inCore {L R} [DecidableEq L] (p : Draw L R) (A B x) :
    x ∈ leftCore p A B ↔ ∃ C, Good p A B C ∧ x ∈ C := by
  classical
  simp only [leftCore, mem_biUnion, mem_filter, mem_powerset, id_eq]
  constructor
  · rintro ⟨C, ⟨_, g⟩, x⟩
    exact ⟨C, g, x⟩
  · rintro ⟨C, g, x⟩
    exact ⟨C, ⟨g.1, g⟩, x⟩

private lemma good_max {L R} [DecidableEq L] {p : Draw L R} {A B C} (h : Good p A B C) :
    C ⊆ leftCore p A B := fun _ hx ↦ (inCore ..).mpr ⟨C, h, hx⟩

private lemma max_good {L R} [DecidableEq L] (p : Draw L R) (A B) :
    Good p A B (leftCore p A B) := by
  let T := leftCore p A B
  constructor
  · intro x hx
    obtain ⟨C, h, c⟩ := (inCore ..).mp hx
    exact h.1 c
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨C, h, c⟩ := (inCore ..).mp hx
    exact h.2.1 _ c
  ext x
  constructor
  · rintro hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨C, h, c⟩ := (inCore ..).mp hv
    exact good_max h (h.2.2 ▸ mem_image_of_mem (H p) c)
  · intro hx
    obtain ⟨C, h, c⟩ := (inCore ..).mp hx
    have cx : x ∈ C.image (H p) := h.2.2.symm ▸ c
    obtain ⟨v, hv, e⟩ := mem_image.mp cx
    exact mem_image.mpr ⟨v, good_max h hv, e⟩

private def permOf {L} [DecidableEq L] {h : L → L} {C : Finset L} (eq : C.image h = C) :
    Equiv.Perm C := by
  let f (v : C) : C := ⟨h v, by simpa only [eq] using mem_image_of_mem h v.2⟩
  have sur : Surjective f := by
    intro y
    have z : y.val ∈ C.image h := by
      simpa only [eq] using y.2
    obtain ⟨v, b, e⟩ := mem_image.mp z
    exact ⟨⟨v, b⟩, Subtype.ext e⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur, sur⟩

private lemma injGood {L R} [DecidableEq L] {p : Draw L R} {A B C} (h : Good p A B C) :
    Set.InjOn (H p) C := by
  intro x hx y hy e
  exact congrArg Subtype.val ((permOf h.2.2).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y,
      hy⟩) (Subtype.ext e))

private lemma injFirst {L R} [DecidableEq L] {p : Draw L R} {A B C} (h : Good p A B C) :
    Set.InjOn p.1 C := fun _ hx _ hy e ↦ injGood h hx hy (congrArg p.2 e)

/-- **Right cyclic labels.** The first map sends the left core bijectively onto this
set; the second map carries it back. Thus periodic labels occur equally on both sides.

Source: derived here for the
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499)
of Frieze–Karoński. -/
public def rightCore {L R} [DecidableEq L] [DecidableEq R] (p : Draw L R) (A : Finset L)
    (B : Finset R) := (leftCore p A B).image p.1

private lemma right_sz {L R} [DecidableEq L] [DecidableEq R] (p : Draw L R) (A B) :
    (rightCore p A B).card = (leftCore p A B).card :=
    card_image_of_injOn (injFirst (max_good p A B))

private lemma subset_avoid {L R} [DecidableEq L] [DecidableEq R] {p : Draw L R} {A B C}
    (h : Good p A B C) : Good p (A \ C) (B \ (C.image p.1)) (leftCore p A B \ C) := by
  let T := leftCore p A B
  have t := max_good p A B
  have sub := good_max h
  have close {v} (hv : v ∈ C) : H p v ∈ C := h.2.2 ▸ mem_image_of_mem _ hv
  have backH {v} (hv : v ∈ T) (hc : H p v ∈ C) : v ∈ C := by
    rw [← h.2.2] at hc
    obtain ⟨w, hw, eq⟩ := mem_image.mp hc
    exact injGood t (sub hw) hv eq ▸ hw
  have backF {v} (hv : v ∈ T) (hc : p.1 v ∈ C.image p.1) : v ∈ C := by
    obtain ⟨w, hw, eq⟩ := mem_image.mp hc
    exact injFirst t (sub hw) hv eq ▸ hw
  refine ⟨fun x hx ↦ mem_sdiff.mpr ⟨t.1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩, fun x hx ↦
      mem_sdiff.mpr ⟨t.2.1 _ (mem_sdiff.mp hx).1, mt (backF (mem_sdiff.mp hx).1)
      (mem_sdiff.mp hx).2⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨t.2.2 ▸ mem_image_of_mem _ (mem_sdiff.mp hv).1,
        mt (backH (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2⟩
  · intro hx
    obtain ⟨xt, xc⟩ := mem_sdiff.mp hx
    rw [← t.2.2] at xt
    obtain ⟨v, hv, e⟩ := mem_image.mp xt
    exact mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hv, fun hc ↦ xc (e ▸ close hc)⟩, e⟩

private lemma empty_iff {L R} [DecidableEq L] (p : Draw L R) (A B) :
    leftCore p A B = ∅ ↔ ∀ C, Good p A B C → C = ∅ := by
  constructor
  · intro e C h
    exact subset_empty.mp (e ▸ good_max h)
  · intro h
    exact h _ (max_good ..)

private lemma full_iff {L R} [DecidableEq L] [DecidableEq R] {p : Draw L R} {A B C}
    (g : Good p A B C) : leftCore p A B = C ↔ leftCore p (A \ C) (B \ C.image p.1) = ∅ := by
  rw [empty_iff]
  constructor
  · intro h s hs
    have t : Good p A B s := ⟨fun _ hx ↦ (mem_sdiff.mp (hs.1 hx)).1, fun _ hx ↦
        (mem_sdiff.mp (hs.2.1 _ hx)).1, hs.2.2⟩
    have sub := good_max t
    rw [h] at sub
    exact eq_empty_iff_forall_notMem.mpr (fun x hx ↦ (mem_sdiff.mp (hs.1 hx)).2 (sub hx))
  · intro h
    have e := h _ (subset_avoid g)
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp e) (good_max g)

private def pr {α} [Fintype α] (P : α → Prop) := (Nat.card {a // P a} : ℝ) / Fintype.card α

private lemma eq_pr {α} [Fintype α] {P Q : α → Prop} (e : ∀ a, P a ↔ Q a) : pr P = pr Q :=
    congrArg pr (funext fun a ↦ propext (e a))

private lemma pr_sum {α} [Fintype α] (P : α → Prop) [DecidablePred P] :
    pr P = (∑ a, if P a then (1 : ℝ) else 0) / Fintype.card α := by
  classical
  unfold pr
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma union_eq {α ι} [Fintype α] (s : Finset ι) (P : ι → α → Prop) (d : ∀ a, ∀ i ∈ s,
    ∀ j ∈ s, P i a → P j a → i = j) : pr (fun a ↦ ∃ i ∈ s, P i a) = ∑ i ∈ s, pr (P i) := by
  classical
  simp_rw [pr_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, v⟩ := h
    symm
    exact (sum_eq_single_of_mem i hi (f := fun j ↦ if P j a then (1 : ℝ) else 0) (fun j hj ne ↦
        ite_eq_right (fun p ↦ ne (d a j hj i hi p v)))).trans (ite_eq_left v)
  · push Not at h
    exact (sum_eq_zero (fun j hj ↦ ite_eq_right (h j hj))).symm

private lemma core_local {L R} [DecidableEq L] {p q : Draw L R} {A : Finset L} {B : Finset R}
    (f : ∀ x ∈ A, p.1 x = q.1 x) (g : ∀ y ∈ B, p.2 y = q.2 y) :
    leftCore p A B = leftCore q A B := by
  have one {v w : Draw L R} (f : ∀ x ∈ A, v.1 x = w.1 x) (g : ∀ y ∈ B, v.2 y =
      w.2 y) {C} (h : Good v A B C) : Good w A B C := by
    refine ⟨h.1, fun x hx ↦ f x (h.1 hx) ▸ h.2.1 x hx, ?_⟩
    apply Eq.trans _ h.2.2
    apply image_congr
    intro x hx
    change w.2 (w.1 x) = v.2 (v.1 x)
    rw [← f x (h.1 hx), g _ (h.2.1 x hx)]
  exact Subset.antisymm (good_max (one f g (max_good ..))) (good_max (one (fun x h ↦
      (f x h).symm) (fun x h ↦ (g x h).symm) (max_good ..)))

private abbrev Stamp {L R} (C : Finset L) (D : Finset R) := (C ≃ D) × Perm C

private def fixed {L R} {C : Finset L} {D : Finset R} (p : Draw L R) (z : Stamp C D) :=
    (∀ x : C, p.1 x = (z.1 x).val) ∧ ∀ y : D, p.2 y = (z.2 (z.1.symm y)).val

private lemma uniq {L R} {C : Finset L} {D : Finset R} {p : Draw L R} {z w : Stamp C D}
    (a : fixed p z) (b : fixed p w) : z = w := by
  have e : z.1 = w.1 := Equiv.ext (fun x ↦ Subtype.ext ((a.1 x).symm.trans (b.1 x)))
  apply Prod.ext e
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h := (a.2 (z.1 x)).symm.trans (b.2 (z.1 x))
  simpa only [Equiv.symm_apply_apply, e] using h

private lemma ontoImg {X Y} [DecidableEq Y] {s : Finset X} {t : Finset Y} (f : X → Y) (e : s ≃ t)
    (hf : ∀ x : s, f x = (e x).val) : s.image f = t := by
  ext y
  constructor
  · intro b
    obtain ⟨x, hx, rfl⟩ := mem_image.mp b
    exact (hf ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).2
  · intro b
    obtain ⟨x, e'⟩ := e.surjective ⟨y, b⟩
    exact mem_image.mpr ⟨_, x.2, (hf x).trans (congrArg Subtype.val e')⟩

private lemma forced {L R} [DecidableEq L] [DecidableEq R] {p : Draw L R} {C : Finset L}
    {D : Finset R} {z : Stamp C D} (h : fixed p z) : C.image p.1 = D ∧ C.image (H p) = C := by
  refine ⟨ontoImg _ _ h.1, ontoImg _ z.2 (fun x ↦ ?_)⟩
  change p.2 (p.1 x) = _
  rw [h.1 x, h.2 (z.1 x), Equiv.symm_apply_apply]

private lemma exists_stamp {L R} [DecidableEq L] [DecidableEq R] (p : Draw L R) (A B) : ∃ z :
    Stamp (leftCore p A B) (rightCore p A B), fixed p z := by
  let C := leftCore p A B
  let D := rightCore p A B
  have g := max_good p A B
  let j (x : C) : D := ⟨p.1 x, mem_image_of_mem _ x.2⟩
  let e : C ≃ D := Equiv.ofBijective j ⟨fun x y eq ↦
    Subtype.ext (injFirst g x.2 y.2 (congrArg Subtype.val eq)), fun y ↦ by
      obtain ⟨x, hx, eq⟩ := mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext eq⟩⟩
  refine ⟨(e, permOf g.2.2), fun _ ↦ rfl, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  change p.2 (e x).val = (permOf g.2.2 (e.symm (e x))).val
  rw [Equiv.symm_apply_apply]
  rfl

private abbrev Table {L R} (C : Finset L) (D : Finset R) := (C → R) × (D → L)

private def view {L R} (C : Finset L) (D : Finset R) (p : Draw L R) : Table C D :=
    (fun x ↦ p.1 x, fun y ↦ p.2 y)

private def ink {L R} {C : Finset L} {D : Finset R} (z : Stamp C D) : Table C D :=
    (fun x ↦ (z.1 x).val, fun y ↦ (z.2 (z.1.symm y)).val)

private lemma fix_view {L R} {C : Finset L} {D : Finset R} (p : Draw L R) (z : Stamp C D) :
    fixed p z ↔ view C D p = ink z := ⟨fun h ↦ Prod.ext (funext h.1) (funext h.2), fun h ↦
    ⟨congrFun (congrArg Prod.fst h), congrFun (congrArg Prod.snd h)⟩⟩

private def parts {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (C : Finset L)
    (D : Finset R) : Draw L R ≃ Table C D × Table Cᶜ Dᶜ where
  toFun p := (view C D p, view Cᶜ Dᶜ p)
  invFun z := (fun x ↦ if h : x ∈ C then z.1.1 ⟨x, h⟩ else z.2.1 ⟨x, mem_compl.mpr h⟩, fun y ↦
      if h : y ∈ D then z.1.2 ⟨y, h⟩ else z.2.2 ⟨y, mem_compl.mpr h⟩)
  left_inv p := by
    apply Prod.ext <;> funext x <;> simp [view]
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext x <;> simp only [view, x.2, mem_compl.mp,
        dite_eq_left] <;> simp

private lemma pr_equiv {X Y} [Fintype X] [Fintype Y] (e : X ≃ Y) (P : Y → Prop) :
    pr (fun x ↦ P (e x)) = pr P := by
  unfold pr
  rw [Nat.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl)), Fintype.card_congr e]

private lemma pr_fix {X Y} [Fintype X] [Fintype Y] (x : X) (P : Y → Prop) :
    pr (fun z : X × Y ↦ z.1 = x ∧ P z.2) = pr (fun z : X × Y ↦ P z.2) / (Fintype.card X : ℝ) := by
  classical
  simp_rw [pr_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod]
  have h (a : X) : (∑ y, if a = x ∧ P y then (1 : ℝ) else 0) = (if a = x then (∑ y,
      if P y then 1 else 0) else 0) := by
    by_cases b : a = x <;> simp [b]
  rw [sum_congr rfl (fun a _ ↦ h a)]
  have nz : (Fintype.card X : ℝ) ≠ 0 := by
    have : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, nz]

private def noneInside {L R} [DecidableEq L] (p : Draw L R) (A B) := leftCore p A B = ∅

private def emptyMass {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (A : Finset L)
    (B : Finset R) := pr (fun p : Draw L R ↦ noneInside p A B)
-- Core bijections constrain only rows indexed by C and D; the residual rectangle
-- is a function of the complementary rows.

private lemma cell {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] {A C : Finset L}
    {B D : Finset R} (ca : C ⊆ A) (db : D ⊆ B) (z : Stamp C D) :
    pr (fun p : Draw L R ↦ leftCore p A B = C ∧ fixed p z) = emptyMass (A \ C) (B \ D) /
    ((Fintype.card R : ℝ) ^ C.card * (Fintype.card L : ℝ) ^ D.card) := by
  let e := parts C D
  let P (t : Table Cᶜ Dᶜ) := noneInside (e.symm (ink z, t)) (A \ C) (B \ D)
  have changeP (p : Draw L R) : noneInside p (A \ C) (B \ D) ↔ P (e p).2 := by
    have a (x) (hx : x ∈ A \ C) : p.1 x = (e.symm (ink z, (e p).2)).1 x := by
      simp [e, parts, view, (mem_sdiff.mp hx).2]
    have b (y) (hy : y ∈ B \ D) : p.2 y = (e.symm (ink z, (e p).2)).2 y := by
      simp [e, parts, view, (mem_sdiff.mp hy).2]
    exact congrArg (·=∅) (core_local a b) |> Iff.of_eq
  have iff (p : Draw L R) : (leftCore p A B = C ∧ fixed p z) ↔ (e p).1 = ink z ∧ P (e p).2 := by
    change _ ↔ view C D p = ink z ∧ _
    rw [← fix_view]
    constructor
    · rintro ⟨eq, h⟩
      have fr := forced h
      have g : Good p A B C := ⟨ca, fun x hx ↦ db (fr.1 ▸ mem_image_of_mem _ hx), fr.2⟩
      exact ⟨h, (changeP p).mp (fr.1 ▸ (full_iff g).mp eq)⟩
    · rintro ⟨h, c⟩
      have fr := forced h
      have g : Good p A B C := ⟨ca, fun x hx ↦ db (fr.1 ▸ mem_image_of_mem _ hx), fr.2⟩
      refine ⟨(full_iff g).mpr ?_, h⟩
      rw [fr.1]
      exact (changeP p).mpr c
  have eq := pr_equiv e (fun q ↦ q.1 = ink z ∧ P q.2)
  rw [eq_pr iff, eq, pr_fix, ← pr_equiv e (fun q ↦ P q.2), ← eq_pr changeP]
  simp [emptyMass, Table, Fintype.card_prod]

private lemma paired {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] {A C : Finset L}
    {B D : Finset R} (ca : C ⊆ A) (db : D ⊆ B) (sz : C.card = D.card) :
    pr (fun p : Draw L R ↦ leftCore p A B = C ∧ rightCore p A B = D) = (C.card.factorial : ℝ) ^ 2 *
    emptyMass (A \ C) (B \ D) / ((Fintype.card R : ℝ) ^ C.card *
    (Fintype.card L : ℝ) ^ C.card) := by
  classical
  let E (z : Stamp C D) (p : Draw L R) := leftCore p A B = C ∧ fixed p z
  have iff (p : Draw L R) : (leftCore p A B = C ∧ rightCore p A B = D) ↔ ∃ z ∈ univ, E z p := by
    constructor
    · rintro ⟨rfl, rfl⟩
      obtain ⟨z, h⟩ := exists_stamp p A B
      exact ⟨z, mem_univ _, rfl, h⟩
    · rintro ⟨z, _, q, f⟩
      exact ⟨q, by unfold rightCore; rw [q, (forced f).1]⟩
  have e : C ≃ D := Fintype.equivOfCardEq (by simpa using sz)
  rw [eq_pr iff, union_eq univ E (fun _ _ _ _ _ x y ↦ uniq x.2 y.2)]
  simp_rw [show ∀ z, pr (E z) = _ from fun z ↦ cell ca db z]
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_equiv e,
    Fintype.card_perm, Fintype.card_coe, ← sz]
  push_cast
  ring

private lemma layer {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] (A : Finset L)
    (B : Finset R) (k : ℕ) (Q : Draw L R → Prop) :
    pr (fun p : Draw L R ↦ (leftCore p A B).card = k ∧ Q p) = ∑ C ∈ A.powersetCard k,
    ∑ D ∈ B.powersetCard k, pr (fun p : Draw L R ↦ (leftCore p A B = C ∧ rightCore p A B = D) ∧
    Q p) := by
  classical
  let E (C : Finset L) (D : Finset R) (p : Draw L R) :=
      (leftCore p A B = C ∧ rightCore p A B = D) ∧ Q p
  have iff (p : Draw L R) : ((leftCore p A B).card = k ∧ Q p) ↔ ∃ C ∈ A.powersetCard k,
      ∃ D ∈ B.powersetCard k, E C D p := by
    constructor
    · rintro ⟨sz, h⟩
      have g := max_good p A B
      have sub : rightCore p A B ⊆ B := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        exact g.2.1 _ hv
      exact ⟨_, mem_powersetCard.mpr ⟨g.1, sz⟩, _, mem_powersetCard.mpr ⟨sub,
          (right_sz ..).trans sz⟩, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨C, h, _, _, ⟨eq, _⟩, v⟩
      exact ⟨eq ▸ (mem_powersetCard.mp h).2, v⟩
  rw [eq_pr iff, union_eq]
  · apply sum_congr rfl
    intro C _
    exact union_eq _ (E C) (fun _ _ _ _ _ a b ↦ a.1.2.symm.trans b.1.2)
  · rintro p C _ D _ ⟨_, _, x⟩ ⟨_, _, y⟩
    exact x.1.1.symm.trans y.1.1

private def W (m n a b j : ℕ) : ℝ :=
    (a.descFactorial j : ℝ) * (b.descFactorial j : ℝ) / ((m : ℝ) * n) ^ j

private def beta (m n a b : ℕ) : ℝ := 1 - (a : ℝ) * b / ((m : ℝ) * n)

private lemma gap {m n} (mm : 0 < m) (nn : 0 < n) (a b j : ℕ) :
    W m n a b j * beta m n (a - j) (b - j) = W m n a b j - W m n a b (j + 1) := by
  unfold W beta
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
  push_cast
  field_simp

private lemma layer_eq {m n} {A : Finset (Fin m)} {B : Finset (Fin n)} (k : ℕ)
    (e : ∀ C ∈ A.powersetCard k, ∀ D ∈ B.powersetCard k, emptyMass (A \ C) (B \ D) =
    beta m n (A.card - k) (B.card - k)) : pr (fun p :
    Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = k) = W m n A.card B.card k *
    beta m n (A.card - k) (B.card - k) := by
  let P := fun p : Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = k
  have z := layer A B k (fun _ ↦ True)
  simp only [and_true] at z
  rw [z]
  let T := (k.factorial : ℝ) ^ 2 * beta m n (A.card - k) (B.card - k) / ((n : ℝ) ^ k * (m : ℝ) ^ k)
  have pair (C) (hc : C ∈ A.powersetCard k) (D) (hd : D ∈ B.powersetCard k) :
      pr (fun p : Draw (Fin m) (Fin n) ↦ leftCore p A B = C ∧ rightCore p A B = D) = T := by
    obtain ⟨sc, cc⟩ := mem_powersetCard.mp hc
    obtain ⟨sd, cd⟩ := mem_powersetCard.mp hd
    rw [paired sc sd (cc.trans cd.symm), e C hc D hd, cc, Fintype.card_fin, Fintype.card_fin]
  rw [sum_congr rfl (fun C hc ↦ sum_congr rfl (fun D hd ↦ pair C hc D hd)), sum_const,
    card_powersetCard, nsmul_eq_mul]
  simp [T, W, Nat.descFactorial_eq_factorial_mul_choose, mul_pow, div_eq_mul_inv]
  ring

private lemma all_layers {m n} (mm : 0 < m) (nn : 0 < n) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (∑ j ∈ range (A.card + 1), pr (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = j)) =
    1 := by
  classical
  simp_rw [pr_sum]
  rw [← sum_div, sum_comm]
  have row (p : Draw (Fin m) (Fin n)) :
      (∑ j ∈ range (A.card + 1), if (leftCore p A B).card = j then (1 : ℝ) else 0) = 1 := by
    simp [mem_range, Nat.lt_succ_of_le (card_le_card (max_good p A B).1)]
  rw [sum_congr rfl (fun p _ ↦ row p), sum_const, card_univ, nsmul_eq_mul, mul_one, div_self]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp mm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp nn
  exact_mod_cast Fintype.card_ne_zero
-- Partition by the nonempty cyclic rectangle and telescope the consecutive weights.

private lemma empty_law {m n} (mm : 0 < m) (nn : 0 < n) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    emptyMass A B = beta m n A.card B.card := by
  generalize eq : A.card = a
  induction a using Nat.strong_induction_on generalizing A B with
  | ind a ih =>
    have row (j : ℕ) (hj : j ∈ range a) :
        pr (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = j + 1) = W m n a B.card (j +
        1) - W m n a B.card (j + 1 + 1) := by
      rw [← gap mm nn, ← eq]
      apply layer_eq
      intro C hc D hd
      obtain ⟨c, sz⟩ := mem_powersetCard.mp hc
      obtain ⟨d, ds⟩ := mem_powersetCard.mp hd
      have l := card_le_card c
      rw [sz] at l
      have z := ih (A.card - (j + 1)) (by omega) (A \ C) (B \ D) (by rw [card_sdiff_of_subset c,
          sz])
      simpa only [card_sdiff_of_subset d, ds] using z
    have sum := all_layers mm nn A B
    rw [eq, sum_range_succ', sum_congr rfl row] at sum
    have tel : (∑ j ∈ range a, (W m n a B.card (j + 1) - W m n a B.card (j + 1 + 1))) =
        W m n a B.card 1 - W m n a B.card (a + 1) :=
        sum_range_sub' (fun j ↦ W m n a B.card (j + 1)) a
    rw [tel, show W m n a B.card (a + 1) = 0 by simp [W], sub_zero] at sum
    have zero : pr (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = 0) = emptyMass A B :=
        eq_pr (fun _ ↦ card_eq_zero)
    rw [zero] at sum
    unfold beta
    simpa [W] using (eq_sub_of_add_eq' sum)

private lemma size_law {m n} (mm : 0 < m) (nn : 0 < n) (A : Finset (Fin m)) (B : Finset (Fin n))
    (k : ℕ) : pr (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p A B).card = k) =
    W m n A.card B.card k - W m n A.card B.card (k + 1) := by
  rw [← gap mm nn]
  apply layer_eq
  intro C hc D hd
  rw [empty_law mm nn, card_sdiff_of_subset (mem_powersetCard.mp hc).1,
    card_sdiff_of_subset (mem_powersetCard.mp hd).1, (mem_powersetCard.mp hc).2,
    (mem_powersetCard.mp hd).2]

private lemma core_period {L R} [DecidableEq L] (p : Draw L R) (A B x) : x ∈ leftCore p A B ↔ ∃ t :
    ℕ, 0 < t ∧ (H p)^[t] x = x ∧ ∀ i < t, (H p)^[i] x ∈ A ∧ p.1 ((H p)^[i] x) ∈ B := by
  classical
  constructor
  · intro hx
    let C := leftCore p A B
    have g := max_good p A B
    let e := permOf g.2.2
    let v : C := ⟨x, hx⟩
    have comm : Semiconj Subtype.val e (H p) := fun _ ↦ rfl
    refine ⟨orderOf e, orderOf_pos _, ?_, fun i _ ↦ ?_⟩
    · have z := comm.iterate_right (orderOf e) v
      rw [← Perm.coe_pow, pow_orderOf_eq_one] at z
      exact z.symm
    · have z := comm.iterate_right i v
      change ((e^[i] v) : L) = (H p)^[i] x at z
      rw [← z]
      exact ⟨g.1 (e^[i] v).2, g.2.1 _ (e^[i] v).2⟩
  · rintro ⟨t, pos, loop, inside⟩
    let v (j : ℕ) := (H p)^[j] x
    let C := (range t).image v
    have mk (j : ℕ) (h : j < t) : v j ∈ C := mem_image_of_mem _ (mem_range.mpr h)
    have next (j) : H p (v j) = v (j + 1) := (iterate_succ_apply' ..).symm
    have first : v 0 = x := rfl
    apply (inCore ..).mpr
    refine ⟨C, ⟨?_, ?_, ?_⟩, first ▸ mk 0 pos⟩
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact (inside j (mem_range.mp hj)).1
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact (inside j (mem_range.mp hj)).2
    · ext y
      constructor
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        rw [next]
        have lt := mem_range.mp hj
        by_cases e : j + 1 = t
        · rw [e, show v t = v 0 from loop]
          exact mk _ pos
        · exact mk _ (by omega)
      · intro hy
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
        cases j with
        | zero =>
          refine mem_image.mpr ⟨v (t - 1), mk _ (by omega), (next _).trans ?_⟩
          rw [show t - 1 + 1 = t by omega]; exact loop
        | succ j =>
          exact mem_image.mpr ⟨v j, mk _ (by have h := mem_range.mp hj; omega), next _⟩

/-- **Alternating directed graph with orientation forgotten.** Each label points to
its image on the other side. Weak connectivity is reachability in this graph, not
connectedness of the graph induced solely by the cyclic labels.

Source: Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499)
for the two-type mapping model. -/
@[expose] public def graph {L R : Type*} (p : Draw L R) :=
    SimpleGraph.fromRel (fun x y : L ⊕ R ↦ Sum.elim (Sum.inr ∘ p.1) (Sum.inl ∘ p.2) x = y)

private abbrev conn {L R} (p : Draw L R) := ∀ x y, (graph p).Reachable x y

private def meet {V} (f : V → V) (x y : V) := ∃ i j : ℕ, f^[i] x = f^[j] y

private lemma meet_trans {V : Type*} {f : V → V} {x y z} :
    meet f x y → meet f y z → meet f x z := by
  rintro ⟨i, j, a⟩ ⟨k, l, b⟩
  exact ⟨k + i, j + l, by rw [iterate_add_apply, a, ← iterate_add_apply, add_comm k j,
      iterate_add_apply, b, iterate_add_apply]⟩

private def turn {L R} (p : Draw L R) : L ⊕ R → L := Sum.elim id p.2

private lemma weak_meet {L R} (p : Draw L R) (x y) :
    (graph p).Reachable x y ↔ meet (H p) (turn p x) (turn p y) := by
  let f : L ⊕ R → L ⊕ R := Sum.elim (Sum.inr ∘ p.1) (Sum.inl ∘ p.2)
  have step (z) : (graph p).Reachable z (f z) := by
    by_cases e : z = f z
    · exact e ▸ .refl _
    · exact (show (graph p).Adj z (f z) from ⟨e, Or.inl rfl⟩).reachable
  have m (z) : meet (H p) (turn p z) (turn p (f z)) := by
    cases z with
    | inl x =>
      exact ⟨1, 0, rfl⟩
    | inr y =>
      exact ⟨0, 0, rfl⟩
  have sym {a b} : meet (H p) a b → meet (H p) b a := fun ⟨i, j, h⟩ ↦ ⟨j, i, h.symm⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil =>
      exact ⟨0, 0, rfl⟩
    | @cons u v w e _ ih =>
      apply meet_trans _ ih
      rcases e.2 with h | h
      · exact h ▸ m u
      · exact h ▸ sym (m v)
  · rintro ⟨i, j, e⟩
    have st (a : L) : (graph p).Reachable (.inl a) (.inl (H p a)) :=
        (step (.inl a)).trans (step (.inr (p.1 a)))
    have path (k : ℕ) (a) : (graph p).Reachable (.inl a) (.inl ((H p)^[k] a)) := by
      induction k with
      | zero =>
        exact .refl _
      | succ k ih =>
        rw [iterate_succ_apply']
        exact ih.trans (st _)
    have anchor (z) : (graph p).Reachable z (.inl (turn p z)) := by
      cases z with
      | inl x =>
        exact .refl _
      | inr y =>
        exact step (.inr y)
    exact (anchor x).trans ((path i _).trans (e.symm ▸ ((path j _).symm.trans (anchor y).symm)))

private lemma reaches_core {L R} [Fintype L] [Fintype R] [DecidableEq L] (p : Draw L R) (x : L) :
    ∃ k : ℕ, (H p)^[k] x ∈ leftCore p univ univ := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card L + 1) ↦
      (H p)^[i.val] x) (by simp)
  have found (a b : ℕ) (lt : a < b) (eq : (H p)^[a] x = (H p)^[b] x) :
      (H p)^[a] x ∈ leftCore p univ univ := by
    refine (core_period ..).mpr ⟨b - a, by omega, ?_, fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]; exact eq.symm
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨_, found _ _ h eq⟩
  · exact ⟨_, found _ _ h eq.symm⟩

private lemma turns_meet {L R} (p : Draw L R) {C D} {z : Stamp C D} (h : fixed p z) (u v : C) :
    meet (H p) u.val v.val ↔ z.2.SameCycle u v := by
  have comm : Semiconj Subtype.val z.2 (H p) := fun x ↦ by
    change _ = p.2 (p.1 x)
    rw [h.1 x, h.2 (z.1 x), Equiv.symm_apply_apply]
  have power (j : ℕ) (x : C) : (H p)^[j] x.val = ((z.2 ^ j) x).val := by
    rw [Perm.coe_pow]
    exact (comm.iterate_right j x).symm
  constructor
  · rintro ⟨i, j, eq⟩
    rw [power, power] at eq
    have e := Subtype.ext eq
    rw [← Perm.sameCycle_pow_left (n := i), e]
    exact Perm.sameCycle_pow_left.mpr (Perm.SameCycle.refl _ _)
  · intro s
    obtain ⟨j, eq⟩ := s.exists_nat_pow_eq
    exact ⟨j, 0, (power j u).trans (congrArg Subtype.val eq)⟩

private lemma conn_iff {L R} [Fintype L] [Fintype R] [DecidableEq L] (p : Draw L R) {C D}
    (core : leftCore p univ univ = C) {z : Stamp C D} (h : fixed p z) :
    conn p ↔ z.2.IsCycleOn Set.univ := by
  constructor
  · intro connected
    refine ⟨z.2.bijOn fun _ ↦ Iff.rfl, fun u _ v _ ↦ (turns_meet p h u v).mp ((weak_meet p
        (.inl u.val) (.inl v.val)).mp (connected ..))⟩
  · intro cyc x y
    obtain ⟨i, hi⟩ := reaches_core p (turn p x)
    obtain ⟨j, hj⟩ := reaches_core p (turn p y)
    rw [core] at hi hj
    obtain ⟨u, v, e⟩ := (turns_meet p h ⟨_, hi⟩ ⟨_,
        hj⟩).mpr (cyc.2 (Set.mem_univ _) (Set.mem_univ _))
    apply (weak_meet ..).mpr
    exact ⟨u + i, v + j, by rw [iterate_add_apply, iterate_add_apply]; exact e⟩

open Equiv.Perm

private theorem cycle_count (α : Type*) [Fintype α] (hn : 0 < Fintype.card α) :
    Nat.card {σ : Perm α // σ.IsCycleOn Set.univ} = (Fintype.card α - 1).factorial := by
  classical
  by_cases h : 2 ≤ Fintype.card α
  · have hiff (σ : Perm α) : σ.IsCycleOn Set.univ ↔ σ.cycleType = {Fintype.card α} := by
      constructor
      · intro hs
        let : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h
        have hnt : (Set.univ : Set α).Nontrivial := Set.nontrivial_univ
        have hm (x : α) : σ x ≠ x := hs.apply_ne hnt (Set.mem_univ x)
        have hc : σ.IsCycle := by
          obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
          exact ⟨x, hm x, fun y _ ↦ hs.2 (Set.mem_univ x) (Set.mem_univ y)⟩
        have hu : σ.support = univ := by
          ext x
          simp [Perm.mem_support, hm]
        simp [hc.cycleType, hu]
      · intro ht
        have hc : σ.IsCycle := card_cycleType_eq_one.mp (by simp [ht])
        have hu : σ.support = univ := eq_univ_of_card _ (by
          simpa [ht] using σ.sum_cycleType.symm)
        exact ⟨σ.bijOn fun _ ↦ Iff.rfl, fun x _ y _ ↦ hc.sameCycle
          (Perm.mem_support.mp (hu ▸ mem_univ x)) (Perm.mem_support.mp (hu ▸ mem_univ y))⟩
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, hiff] using
      card_of_cycleType_singleton (α := α) h le_rfl
  · have hc : Fintype.card α = 1 := by
      omega
    let : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hc.le
    have : ∀ σ : Perm α, σ.IsCycleOn Set.univ := fun σ ↦ isCycleOn_of_subsingleton σ _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, this, hc]


private lemma tagged {L R} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] {A C : Finset L}
    {B D : Finset R} (ca : C ⊆ A) (db : D ⊆ B) (T : Stamp C D → Prop) :
    pr (fun p : Draw L R ↦ leftCore p A B = C ∧ ∃ z : Stamp C D, T z ∧ fixed p z) =
    (Nat.card {z : Stamp C D // T z} : ℝ) * emptyMass (A \ C) (B \ D) /
    ((Fintype.card R : ℝ) ^ C.card * (Fintype.card L : ℝ) ^ D.card) := by
  classical
  let S := univ.filter T
  have iff (p : Draw L R) : (leftCore p A B = C ∧ ∃ z, T z ∧ fixed p z) ↔ ∃ z ∈ S, leftCore p A B =
      C ∧ fixed p z := by
    simp [S]
    tauto
  rw [eq_pr iff, union_eq _ _ (fun _ _ _ _ _ a b ↦ uniq a.2 b.2), sum_congr rfl (fun z _ ↦
    cell ca db z), sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp [S]
  ring

private lemma conn_pair {m n} {C : Finset (Fin m)} {D : Finset (Fin n)} (pos : 0 < C.card)
    (sz : C.card = D.card) : pr (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p univ univ = C ∧
    rightCore p univ univ = D) ∧ conn p) * (C.card : ℝ) = pr (fun p : Draw (Fin m) (Fin n) ↦
    leftCore p univ univ = C ∧ rightCore p univ univ = D) := by
  classical
  let T (z : Stamp C D) := z.2.IsCycleOn Set.univ
  have iff (p : Draw (Fin m) (Fin n)) :
      ((leftCore p univ univ = C ∧ rightCore p univ univ = D) ∧ conn p) ↔ leftCore p univ univ = C ∧
      ∃ z, T z ∧ fixed p z := by
    constructor
    · rintro ⟨⟨rfl, rfl⟩, c⟩
      obtain ⟨z, h⟩ := exists_stamp p univ univ
      exact ⟨rfl, z, (conn_iff p rfl h).mp c, h⟩
    · rintro ⟨l, z, t, h⟩
      exact ⟨⟨l, by unfold rightCore; rw [l, (forced h).1]⟩, (conn_iff p l h).mpr t⟩
  let iso : {z : Stamp C D // T z} ≃ (C ≃ D) × {j : Perm C // j.IsCycleOn Set.univ} :=
      ⟨fun z ↦ (z.1.1, ⟨z.1.2, z.2⟩), fun z ↦ ⟨(z.1, z.2.1), z.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : C ≃ D := Fintype.equivOfCardEq (by simpa using sz)
  have z := cycle_count C (by simpa using pos)
  rw [Fintype.card_coe] at z
  rw [eq_pr iff, tagged (subset_univ C) (subset_univ D), paired (subset_univ C) (subset_univ D) sz,
    Nat.card_congr iso, Nat.card_prod, Nat.card_eq_fintype_card (α := C ≃ D), Fintype.card_equiv e,
    Fintype.card_coe, z, ← sz]
  push_cast
  have fac : (C.card : ℝ) * (C.card - 1).factorial = C.card.factorial := by
    exact_mod_cast Nat.mul_factorial_pred pos.ne'
  linear_combination (norm := ring_nf) (C.card.factorial : ℝ) * emptyMass (univ \ C) (univ \ D) /
      ((Fintype.card (Fin n) : ℝ) ^ C.card * (Fintype.card (Fin m) : ℝ) ^ C.card) * fac

private abbrev K {m n} (p : Draw (Fin m) (Fin n)) := (leftCore p univ univ).card

private def tail (m n k : ℕ) := W m n m n k

private def joint (m n k : ℕ) := pr (fun p : Draw (Fin m) (Fin n) ↦ K p = k ∧ conn p)

private lemma Kpos {m n} (mm : 0 < m) (p : Draw (Fin m) (Fin n)) : 0 < K p := by
  obtain ⟨j, h⟩ := reaches_core p ⟨0, mm⟩
  exact card_pos.mpr ⟨_, h⟩

private lemma k_law {m n} (mm : 0 < m) (nn : 0 < n) (k) :
    pr (fun p : Draw (Fin m) (Fin n) ↦ K p = k) = tail m n k - tail m n (k + 1) := by
  simpa [K, tail] using size_law mm nn univ univ k

private lemma cut_law {m n} (mm : 0 < m) (nn : 0 < n) (k) :
    pr (fun p : Draw (Fin m) (Fin n) ↦ k ≤ K p) = tail m n k := by
  classical
  let P (j : ℕ) (p : Draw (Fin m) (Fin n)) := K p = j
  let t := m + 1 - k
  have iff (p : Draw (Fin m) (Fin n)) : k ≤ K p ↔ ∃ j ∈ range t, P (k + j) p := by
    have hi : K p ≤ m := by
      simpa using card_le_univ (leftCore p univ univ)
    constructor
    · intro h
      exact ⟨K p - k, mem_range.mpr (by dsimp [t]; omega), by dsimp [P]; omega⟩
    · rintro ⟨j, _, q⟩
      dsimp only [P] at q
      omega
  rw [eq_pr iff, union_eq _ _ (fun p i _ j _ h g ↦ by dsimp [P] at h g; omega),
    sum_congr rfl (fun j _ ↦ k_law mm nn (k + j))]
  have tel := sum_range_sub' (fun j ↦ tail m n (k + j)) t
  simp only [Nat.add_zero, ← Nat.add_assoc] at tel
  rw [tel]
  have hi : m < k + t := by
    dsimp [t]
    omega
  simp [tail, W, Nat.descFactorial_eq_zero_iff_lt.mpr hi]

private lemma joint_mul {m n} (k : ℕ) (pos : 0 < k) :
    joint m n k * (k : ℝ) = pr (fun p : Draw (Fin m) (Fin n) ↦ K p = k) := by
  let A : Finset (Fin m) := univ
  let B : Finset (Fin n) := univ
  have rhs := layer A B k (fun _ ↦ True)
  simp only [and_true] at rhs
  rw [joint, layer A B k conn, rhs, sum_mul]
  apply sum_congr rfl
  intro C hc
  rw [sum_mul]
  apply sum_congr rfl
  intro D hd
  have c := (mem_powersetCard.mp hc).2
  have d := (mem_powersetCard.mp hd).2
  rw [← c]
  exact conn_pair (by omega) (c.trans d.symm)

private def rate (m n k : ℕ) : ℝ := 1 / m + 1 / n - (k : ℝ) / ((m : ℝ) * n)

private lemma joint_exact {m n} (mm : 0 < m) (nn : 0 < n) {k} (kk : 0 < k) :
    joint m n k = tail m n k * rate m n k := by
  have eq := joint_mul (m := m) (n := n) k kk
  rw [k_law mm nn] at eq
  unfold tail at eq
  rw [← gap mm nn] at eq
  change joint m n k * (k : ℝ) = tail m n k * beta m n (m - k) (n - k) at eq
  by_cases fit : k ≤ m ∧ k ≤ n
  · have b : beta m n (m - k) (n - k) = rate m n k * k := by
      unfold beta rate
      rw [Nat.cast_sub fit.1, Nat.cast_sub fit.2]
      field_simp
      ring
    rw [b, ← mul_assoc] at eq
    exact (mul_left_inj' (Nat.cast_ne_zero.mpr kk.ne' : (k : ℝ) ≠ 0)).mp eq
  · have zero : tail m n k = 0 := by
      rcases not_and_or.mp fit with x | x <;> simp [tail, W, Nat.descFactorial_eq_zero_iff_lt.mpr
          (Nat.lt_of_not_ge x)]
    rw [zero, zero_mul] at eq ⊢
    exact (mul_eq_zero.mp eq).resolve_right (Nat.cast_ne_zero.mpr kk.ne')

/-- **Effective scale for the two birthdays.** The inverse squared scale adds the
collision rates $1/m$ and $1/n$, even for very different side sizes.

Source: derived here for Frieze–Karoński's
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public def scale (m n : ℕ) := Real.sqrt ((m : ℝ) * n / (m + n : ℝ))

private lemma spos {m n} (mm : 0 < m) (nn : 0 < n) : 0 < scale m n := by
  unfold scale
  positivity

private lemma ssq (m n) : scale m n ^ 2 = (m : ℝ) * n / (m + n : ℝ) := Real.sq_sqrt (by positivity)

private lemma invsq {m n} (mm : 0 < m) (nn : 0 < n) :
    1 / (scale m n) ^ 2 = 1 / (m : ℝ) + 1 / (n : ℝ) := by
  rw [ssq]
  field_simp
  ring

private lemma scale_inf {M N : ℕ → ℕ} (minf : Tendsto M atTop atTop)
    (ninf : Tendsto N atTop atTop) : Tendsto (fun i ↦ scale (M i) (N i)) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop.mpr
  intro b
  have t : Tendsto (fun i ↦ (M i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp minf
  have u : Tendsto (fun i ↦ (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ninf
  filter_upwards [t.eventually_ge_atTop (2*|b|+1), u.eventually_ge_atTop (2*|b|+1)] with i h g
  change b ≤ (M i : ℝ) * N i / (M i + N i : ℝ)
  have pp : (0 : ℝ) < M i + N i := by
    linarith [abs_nonneg b]
  apply (le_div_iff₀ pp).mpr
  have v := mul_nonneg (show 0 ≤ (M i : ℝ) - 2 * b by linarith [le_abs_self b])
      (Nat.cast_nonneg (N i) : (0 : ℝ) ≤ N i)
  have w := mul_nonneg (show 0 ≤ (N i : ℝ) - 2 * b by linarith [le_abs_self b])
      (Nat.cast_nonneg (M i) : (0 : ℝ) ≤ M i)
  nlinarith

private def white (m k : ℕ) := (m.descFactorial k : ℝ) / (m : ℝ) ^ k

private def haz (m k : ℕ) := (k : ℝ) * (k - 1 : ℝ) / (2 * m)

private lemma haz_sum (m k : ℕ) : (∑ j ∈ range k, (j : ℝ) / m) = haz m k := by
  have row (k : ℕ) : 2 * (∑ j ∈ range k, (j : ℝ)) = (k : ℝ) * (k - 1) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  unfold haz
  rw [← sum_div, ← row k]
  ring

private lemma hpos (m k : ℕ) : 0 ≤ haz m k := by
  rw [← haz_sum]
  exact sum_nonneg (fun _ _ ↦ by positivity)

private lemma white_prod {m k : ℕ} (fit : k ≤ m) :
    white m k = ∏ j ∈ range k, (1 - (j : ℝ) / m) := by
  induction k with
  | zero =>
    simp [white]
  | succ k ih =>
    rw [prod_range_succ, ← ih (by omega)]
    unfold white
    rw [Nat.descFactorial_succ, pow_succ]
    push_cast [Nat.cast_sub (by omega : k ≤ m)]
    have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

private lemma white_exp (m k : ℕ) : white m k ≤ Real.exp (-haz m k) := by
  by_cases fit : k ≤ m
  · rw [white_prod fit, ← haz_sum, ← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro j hj
      have le : (j : ℝ) ≤ m := by
        exact_mod_cast (le_trans (mem_range.mp hj).le fit)
      have pos : (0 : ℝ) < m := by
        exact_mod_cast (show 0 < m by have := mem_range.mp hj; omega)
      exact sub_nonneg.mpr ((div_le_one pos).mpr le)
    · intro j _
      linarith only [Real.add_one_le_exp (-((j : ℝ) / m))]
  · simp [white, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge fit), (Real.exp_pos _).le]

private lemma white_log {m k : ℕ} (mm : 0 < m) (fit : k ≤ m) (small : (k : ℝ) / m ≤ 1 / 2) :
    |Real.log (white m k) + haz m k| ≤ 2 * ((k : ℝ) / m) * haz m k := by
  let v := (k : ℝ) / m
  have frac (j : ℕ) (h : j ∈ range k) : 0 ≤ (j : ℝ) / m ∧ (j : ℝ) / m ≤ v := by
    refine ⟨by positivity, ?_⟩
    unfold v
    gcongr
    exact_mod_cast (mem_range.mp h).le
  have pos (j : ℕ) (h : j ∈ range k) : 0 < 1 - (j : ℝ) / m := by
    have b := (frac j h).2
    change v ≤ 1 / 2 at small
    linarith
  rw [white_prod fit, Real.log_prod (fun j hj ↦ (pos j hj).ne'), ← haz_sum, ← sum_add_distrib,
    mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j hj
  let u := (j : ℝ) / m
  obtain ⟨lo, up⟩ := frac j hj
  change u ≤ v at up
  change 0 ≤ u at lo
  change v ≤ 1 / 2 at small
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg lo]; linarith) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_of_nonneg lo] at h
  change |Real.log (1 - u) + u| ≤ 2 * v * u
  rw [add_comm]
  apply h.trans
  apply (div_le_iff₀ (pos j hj)).mpr
  change u ^ 2 ≤ 2 * v * u * (1 - u)
  nlinarith only [mul_nonneg (sub_nonneg.mpr up) lo, mul_nonneg lo (mul_nonneg (lo.trans up)
      (show 0 ≤ 1 - 2 * u by linarith))]

private lemma tail_white (m n k) : tail m n k = white m k * white n k := by
  simp [tail, W, white, mul_pow, div_mul_div_comm]

private lemma haz_eq {m n} (mm : 0 < m) (nn : 0 < n) (k : ℕ) :
    haz m k + haz n k = ((k : ℝ) / scale m n) * (((k : ℝ) - 1) / scale m n) / 2 := by
  unfold haz
  rw [div_mul_div_comm, ← sq, div_eq_mul_one_div _ (scale m n ^ 2), invsq mm nn]
  ring

private lemma coeff_eq {m n} (mm : 0 < m) (nn : 0 < n) (k : ℕ) :
    (k : ℝ) / m + (k : ℝ) / n = ((k : ℝ) / scale m n) * (scale m n)⁻¹ := by
  rw [div_eq_mul_inv (k : ℝ) (scale m n), mul_assoc, ← mul_inv, ← sq, ← one_div, invsq mm nn]
  ring
-- Combine the two logarithmic hazards before taking limits. Individually they
-- need not converge when the aspect ratio oscillates.

private lemma window {M N T : ℕ → ℕ} {x : ℝ} (minf : Tendsto M atTop atTop)
    (ninf : Tendsto N atTop atTop) (sc : Tendsto (fun i ↦ (T i : ℝ) /
    scale (M i) (N i)) atTop (𝓝 x)) : Tendsto (fun i ↦ tail (M i) (N i) (T i)) atTop (𝓝 (Real.exp
    (-(x ^ 2 / 2)))) := by
  let s (i) := scale (M i) (N i)
  let a (i) := (T i : ℝ) / M i
  let b (i) := (T i : ℝ) / N i
  let h (i) := haz (M i) (T i) + haz (N i) (T i)
  have inv := tendsto_inv_atTop_zero.comp (scale_inf minf ninf)
  have pos := (minf.eventually_gt_atTop 0).and (ninf.eventually_gt_atTop 0)
  have zero : Tendsto (fun i ↦ a i + b i) atTop (𝓝 0) := by
    have z := sc.mul inv
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [pos] with i ok
    exact (coeff_eq ok.1 ok.2 _).symm
  have sh := sc.sub inv
  rw [sub_zero] at sh
  have hz : Tendsto h atTop (𝓝 (x ^ 2 / 2)) := by
    have z := (sc.mul sh).div_const 2
    rw [← sq] at z
    apply z.congr'
    filter_upwards [pos] with i ok
    unfold h
    rw [haz_eq ok.1 ok.2]
    change _ * ((T i : ℝ) / s i - (s i)⁻¹) / 2 = _
    ring
  have good : ∀ᶠ i in atTop, (0 < M i ∧ 0 < N i) ∧ (T i ≤ M i ∧ T i ≤ N i) ∧ a i ≤ 1 / 2 ∧ b i ≤ 1 /
      2 := by
    filter_upwards [pos, zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i ok small
    have aa : 0 ≤ a i := by
      unfold a
      positivity
    have bb : 0 ≤ b i := by
      unfold b
      positivity
    have ma : a i ≤ 1 := by
      linarith
    have mb : b i ≤ 1 := by
      linarith
    refine ⟨ok, ⟨?_, ?_⟩, by linarith, by linarith⟩
    · exact_mod_cast (div_le_one (Nat.cast_pos.mpr ok.1)).mp ma
    · exact_mod_cast (div_le_one (Nat.cast_pos.mpr ok.2)).mp mb
  have err : Tendsto (fun i ↦ Real.log (tail (M i) (N i) (T i)) + h i) atTop (𝓝 0) := by
    have z := (zero.const_mul 2).mul hz
    rw [mul_zero, zero_mul] at z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
    filter_upwards [good] with i ⟨ok, fit, sm⟩
    have Wpos (n k : ℕ) (p : 0 < n) (f : k ≤ n) : 0 < white n k := by
      unfold white
      exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr f)) (pow_pos
          (Nat.cast_pos.mpr p) _)
    rw [Real.norm_eq_abs, tail_white, Real.log_mul (Wpos _ _ ok.1 fit.1).ne'
      (Wpos _ _ ok.2 fit.2).ne']
    unfold h
    rw [add_add_add_comm]
    apply (abs_add_le ..).trans
    apply (add_le_add (white_log ok.1 fit.1 sm.1) (white_log ok.2 fit.2 sm.2)).trans
    change _ ≤ 2 * (a i + b i) * (haz (M i) (T i) + haz (N i) (T i))
    change 2 * a i * _ + 2 * b i * _ ≤ _
    have aa : 0 ≤ a i := by
      unfold a
      positivity
    have bb : 0 ≤ b i := by
      unfold b
      positivity
    nlinarith only [mul_nonneg aa (hpos (N i) (T i)), mul_nonneg bb (hpos (M i) (T i))]
  have z := err.sub hz
  rw [zero_sub] at z
  apply ((Real.continuous_exp.tendsto _).comp z).congr'
  filter_upwards [good] with i ⟨ok, fit, _⟩
  change Real.exp ((Real.log _ + _) - _) = _
  rw [add_sub_cancel_right, Real.exp_log]
  unfold tail W
  apply div_pos
  · exact mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr fit.1)) (Nat.cast_pos.mpr
        (Nat.descFactorial_pos.mpr fit.2))
  · exact pow_pos (mul_pos (Nat.cast_pos.mpr ok.1) (Nat.cast_pos.mpr ok.2)) _

private def jointTail (m n k : ℕ) := pr (fun p : Draw (Fin m) (Fin n) ↦ k < K p ∧ conn p)

private lemma joint_sum {m n} (k : ℕ) :
    jointTail m n k = ∑ j ∈ range (m + 1), joint m n (k + j + 1) := by
  let E (j : ℕ) (p : Draw (Fin m) (Fin n)) := K p = k + j + 1 ∧ conn p
  have iff (p : Draw (Fin m) (Fin n)) : (k < K p ∧ conn p) ↔ ∃ j ∈ range (m + 1), E j p := by
    constructor
    · rintro ⟨h, c⟩
      have hi : K p ≤ m := by
        simpa using card_le_univ (leftCore p univ univ)
      exact ⟨K p - k - 1, mem_range.mpr (by omega), by omega, c⟩
    · rintro ⟨j, _, e, c⟩
      exact ⟨by omega, c⟩
  unfold jointTail
  rw [eq_pr iff, union_eq _ _ (fun p i _ j _ a b ↦ by have h := a.1.symm.trans b.1; omega)]
  rfl

private def kernel (m n j : ℕ) := tail m n j * (1 - (j : ℝ) / (m + n : ℝ))

private def grid (s x : ℝ) := ⌊s * x⌋₊

private lemma kernel_zero {m n j} (lt : m < j) : kernel m n j = 0 := by
  simp [kernel, tail, W, Nat.descFactorial_eq_zero_iff_lt.mpr lt]
-- A mesh cell of index j has length 1/s. All sums here have finite support.

private lemma integral_step (s : ℝ) (pos : 0 < s) (M : ℕ) (f : ℕ → ℝ) (cut : ∀ j, M ≤ j → f j = 0) :
    (∫ y in Set.Ici (0 : ℝ), f (grid s y)) = (∑ j ∈ range M, f j) / s := by
  let I (j : ℕ) := Set.Ico ((j : ℝ) / s) ((j + 1 : ℝ) / s)
  let F (j : ℕ) := (I j).indicator (fun _ : ℝ ↦ f j)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have char (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y ∈ I j ↔ grid s y = j := by
    rw [grid, Nat.floor_eq_iff (mul_nonneg pos.le hy)]
    dsimp [I]
    rw [Set.mem_Ico, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm s y]
  have eq : (fun y : ℝ ↦ f (grid s y)) =ᵐ[μ] (fun y ↦ ∑ j ∈ range M, F j y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    have row (j : ℕ) : F j y = if j = grid s y then f j else 0 := by
      simp [F, Set.indicator_apply, char y hy, eq_comm]
    simp_rw [row]
    by_cases h : grid s y < M
    · simp [mem_range, h]
    · simp [mem_range, h, cut _ (Nat.le_of_not_gt h)]
  have subset (j : ℕ) : I j ⊆ Set.Ici (0 : ℝ) :=
      fun _ h ↦ (div_nonneg (Nat.cast_nonneg _) pos.le).trans h.1
  have int (j : ℕ) : Integrable (F j) μ := by
    apply Integrable.integrableOn
    apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
    exact measure_Ico_lt_top.ne
  have val (j : ℕ) : (∫ y, F j y ∂μ) = f j / s := by
    have le : (j : ℝ) / s ≤ (j + 1 : ℝ) / s := by
      gcongr; linarith
    dsimp only [F, μ]
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (subset j), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr le), smul_eq_mul]
    ring
  rw [integral_congr_ae eq, integral_finsetSum _ (fun j _ ↦ int j), sum_congr rfl (fun j _ ↦ val j),
    sum_div]

private lemma joint_integral {m n} (mm : 0 < m) (nn : 0 < n) (k : ℕ) :
    scale m n * jointTail m n k=∫ y in Set.Ici (0 : ℝ), kernel m n (k + grid (scale m n) y +
    1) := by
  let s := scale m n
  rw [integral_step (s := scale m n) (spos mm nn) (m + 1) (fun i ↦ kernel m n (k + i +
    1)) (fun i hi ↦ kernel_zero (by omega)), joint_sum]
  have h (i : ℕ) : s ^ 2 * joint m n (k + i + 1) = kernel m n (k + i + 1) := by
    rw [joint_exact mm nn (by omega), kernel]
    dsimp only [s]
    rw [ssq]
    unfold rate
    push_cast
    field_simp
    ring
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro j _
  have e := h j
  apply (eq_div_iff (spos mm nn).ne').mpr
  change s * _ * s = _
  linear_combination e

private lemma floor_scale {M N : ℕ → ℕ} (mi : Tendsto M atTop atTop) (ni : Tendsto N atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun i ↦ (grid (scale (M i) (N i)) x : ℝ) /
    scale (M i) (N i)) atTop (𝓝 x) := by
  let s (i) := scale (M i) (N i)
  have inv := tendsto_inv_atTop_zero.comp (scale_inf mi ni)
  have lo := (tendsto_const_nhds (x := x)).sub inv
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _ <;>
      filter_upwards [(scale_inf mi ni).eventually_gt_atTop 0] with i hi
  · apply (le_div_iff₀ hi).mpr
    have h := Nat.lt_floor_add_one (scale (M i) (N i) * x)
    change (x - (scale (M i) (N i))⁻¹) * scale (M i) (N i) ≤ _
    rw [sub_mul, inv_mul_cancel₀ hi.ne']
    unfold grid
    linarith only [h]
  · apply (div_le_iff₀ hi).mpr
    simpa [grid, mul_comm] using Nat.floor_le (mul_nonneg hi.le hx)

private lemma kernel_bound {m n k : ℕ} (mm : 0 < m) (nn : 0 < n) (one : 1 ≤ scale m n) (y : ℝ)
    (y0 : 0 ≤ y) (ge : grid (scale m n) y < k) :
    ‖kernel m n k‖≤Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  by_cases fit : k ≤ m ∧ k ≤ n
  · let s := scale m n
    have sp : 0 < s := spos mm nn
    have k0 : 0 ≤ 1 - (k : ℝ) / (m + n : ℝ) := by
      apply sub_nonneg.mpr
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show k ≤ m + n by omega)
    have z : 0 ≤ tail m n k := by
      unfold tail W
      positivity
    unfold kernel
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg z k0), ← Real.exp_add]
    apply (mul_le_of_le_one_right z (sub_le_self 1 (by positivity))).trans
    rw [tail_white]
    apply (mul_le_mul (white_exp m k) (white_exp n k) (by unfold white; positivity)
        (Real.exp_pos _).le).trans
    rw [← Real.exp_add, ← neg_add, haz_eq mm nn]
    apply Real.exp_le_exp.mpr
    have gy := Nat.lt_floor_add_one (s * y)
    have kg : (grid s y : ℝ) + 1 ≤ k := by
      exact_mod_cast Nat.succ_le_of_lt ge
    have yk : y ≤ (k : ℝ) / s := by
      apply (le_div_iff₀ sp).mpr
      change s * y < (grid s y : ℝ) + 1 at gy
      linarith
    have sq : y ^ 2 ≤ ((k : ℝ) / s) ^ 2 := by
      gcongr
    have iv : s⁻¹ ≤ 1 := (inv_le_one₀ sp).mpr one
    have iv0 : 0 ≤ s⁻¹ := inv_nonneg.mpr sp.le
    have a := sq_nonneg ((k : ℝ) / s - s⁻¹)
    have b := mul_nonneg iv0 (sub_nonneg.mpr iv)
    change - ((k : ℝ) / s * (((k : ℝ) - 1) / s) / 2) ≤ _
    rw [sub_div, one_div]
    nlinarith only [sq, a, b, iv, iv0]
  · have zero : tail m n k = 0 := by
      rcases not_and_or.mp fit with h | h <;> simp [tail, W,
          Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp [kernel, zero, (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]

private lemma kernel_limit {M N : ℕ → ℕ} (mi : Tendsto M atTop atTop) (ni : Tendsto N atTop atTop)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun i ↦ kernel (M i) (N i) (grid (scale (M i) (N i)) x + grid (scale (M i) (N i)) y +
    1)) atTop (𝓝 (Real.exp (-((x + y) ^ 2 / 2)))) := by
  let s (i) := scale (M i) (N i)
  let k (i) := grid (s i) x + grid (s i) y + 1
  have inv := tendsto_inv_atTop_zero.comp (scale_inf mi ni)
  have sc : Tendsto (fun i ↦ (k i : ℝ) / s i) atTop (𝓝 (x + y)) := by
    have h := ((floor_scale mi ni hx).add (floor_scale mi ni hy)).add inv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with i
    dsimp [k, s]
    push_cast
    ring
  have sm := sc.mul inv
  rw [mul_zero] at sm
  have ratio : Tendsto (fun i ↦ (k i : ℝ) / (M i + N i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) _ sm
    filter_upwards [mi.eventually_gt_atTop 0, ni.eventually_gt_atTop 0] with i m n
    change _ ≤ ((k i : ℝ) / s i) * (s i)⁻¹
    rw [← coeff_eq m n]
    have le : (k i : ℝ) / (M i + N i : ℝ) ≤ (k i : ℝ) / M i := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr m)
      linarith [Nat.cast_nonneg (N i) (α := ℝ)]
    have w : 0 ≤ (k i : ℝ) / N i := by
      positivity
    linarith
  have both := (window mi ni sc).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ratio)
  simpa only [kernel, k, s, sub_zero, mul_one] using both

private lemma scaled_tail_lim {M N : ℕ → ℕ} (mi : Tendsto M atTop atTop)
    (ni : Tendsto N atTop atTop) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i ↦ scale (M i) (N i) * jointTail (M i) (N i) (grid (scale (M i) (N i)) x)) atTop
    (𝓝 (∫ y in Set.Ici (0 : ℝ), Real.exp (-((x + y) ^ 2 / 2)))) := by
  let s (i) := scale (M i) (N i)
  let F (i : ℕ) (y : ℝ) := kernel (M i) (N i) (grid (s i) x + grid (s i) y + 1)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have pos := (mi.eventually_gt_atTop 0).and (ni.eventually_gt_atTop 0)
  have lim : Tendsto (fun i ↦ ∫ y, F i y ∂μ) atTop (𝓝 (∫ y in Set.Ici (0 : ℝ), Real.exp (-((x +
      y) ^ 2 / 2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun y : ℝ ↦ Real.exp 1 *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2))
    · apply Eventually.of_forall
      intro i
      apply Measurable.aestronglyMeasurable
      apply (measurable_of_countable (kernel (M i) (N i))).comp
      dsimp only [grid]
      exact (measurable_const.add ((Nat.measurable_floor).comp
          (measurable_const.mul measurable_id))).add_const 1
    · filter_upwards [pos, (scale_inf mi ni).eventually_ge_atTop 1] with i h one
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
      exact kernel_bound h.1 h.2 one y hy (by dsimp [s]; omega)
    · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).integrableOn
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
      exact kernel_limit mi ni hx hy
  apply lim.congr'
  filter_upwards [pos] with i h
  exact (joint_integral h.1 h.2 _).symm

/-- **Uniform two-map law.** All ordered pairs of functions between the fixed
sides are equally likely. In particular, the two-step map is not sampled uniformly.

Source: Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public def probability {m n : ℕ} (P : ((Fin m → Fin n) × (Fin n → Fin m)) → Prop) := pr P

/-- **Directed-cycle test.** Starting from a left label, completing a positive
number of two-step turns inside the rectangle is precisely membership in its core.
All the intervening right labels, not just the left return locations, are tested.

Source: derived for the Frieze–Karoński
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem mem_leftCore {L R} [DecidableEq L] (p : Draw L R) (A : Finset L)
    (B : Finset R) (x : L) :
    x ∈ leftCore p A B ↔ ∃ t : ℕ, 0 < t ∧ (p.2 ∘ p.1)^[t] x = x ∧
      ∀ i < t, (p.2 ∘ p.1)^[i] x ∈ A ∧ p.1 ((p.2 ∘ p.1)^[i] x) ∈ B := core_period ..

private lemma swap_good {L R} [DecidableEq L] [DecidableEq R] (p : Draw L R) {A B C}
    (h : Good p A B C) : Good p.swap B A (C.image p.1) := by
  have img : (C.image p.1).image p.2 = C := by
    rw [image_image]
    exact h.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact h.2.1 _ hv
  · intro y hy
    exact h.1 (img ▸ mem_image_of_mem p.2 hy)
  · change (C.image p.1).image (p.1 ∘ p.2) = _
    rw [← image_image, img]

/-- **Cores on the two sides.** The right image is the left core of the reversed
pair in the transposed rectangle. There are exactly as many cyclic labels of each type.

Source: derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem right_core_eq {L R} [DecidableEq L] [DecidableEq R] (p : Draw L R)
    (A : Finset L) (B : Finset R) : rightCore p A B = leftCore p.swap B A ∧
      (rightCore p A B).card = (leftCore p A B).card := by
  refine ⟨Subset.antisymm (good_max (swap_good p (max_good p A B))) ?_, right_sz ..⟩
  have h := max_good p.swap B A
  have sub := good_max (swap_good p.swap h)
  intro x hx
  rw [← h.2.2] at hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem p.1 (sub (mem_image_of_mem p.2 hv))

/-- **Bipartite Burtin–Ross formula.** In an $a$-by-$b$ rectangle the probability
of having no directed cycle is $1-ab/(mn)$. In particular a mutual pair is forbidden,
although forgetting orientation merges its arcs into one undirected edge.

Source: Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499),
which asks for the bipartite extension of
[Lemma 21.7](https://www.math.cmu.edu/~af1p/Book.pdf#page=495).
The explicit rectangular formula and its proof are given here. -/
public theorem rectangle_acyclic {m n : ℕ} (mm : 0 < m) (nn : 0 < n) (A : Finset (Fin m))
    (B : Finset (Fin n)) : probability (fun p ↦ leftCore p A B = ∅) = 1 - (A.card : ℝ) * B.card /
    ((m : ℝ) * n) := empty_law mm nn A B

/-- **Core-size survival.** For $K$ cyclic labels on each side, the two falling
factorials give $P(K\ge k)$. The formula applies to $k=0$ and vanishes beyond the smaller side.

Source: derived here for Frieze–Karoński's
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem core_tail {m n} (mm : 0 < m) (nn : 0 < n) (k : ℕ) :
    probability (fun p : Draw (Fin m) (Fin n) ↦ k ≤ (leftCore p univ univ).card) =
    (m.descFactorial k : ℝ) * (n.descFactorial k : ℝ) / ((m : ℝ) * n) ^ k := cut_law mm nn k

/-- **Weak components on the core.** If the restrictions are prescribed bijections,
two cyclic left labels communicate in the undirected graph exactly when they lie in
the same cycle of the composed permutation. Every label reaches such a cyclic label.

Source: derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem component_cycles {L R} [Fintype L] [Fintype R] [DecidableEq L] (p : Draw L R)
    {D : Finset R} (e : leftCore p univ univ ≃ D) (u : D ≃ leftCore p univ univ)
    (f : ∀ x : leftCore p univ univ, p.1 x = (e x).val) (g : ∀ y : D, p.2 y = (u y).val) :
    (∀ a b : leftCore p univ univ, (graph p).Reachable (.inl a.val) (.inl b.val) ↔
      Equiv.Perm.SameCycle (e.trans u) a b) ∧
      ∀ v : L ⊕ R, ∃ a : leftCore p univ univ, (graph p).Reachable v (.inl a.val) := by
  have h : fixed p (e, e.trans u) := ⟨f, fun y ↦ by simpa using g y⟩
  refine ⟨fun a b ↦ (weak_meet ..).trans (turns_meet p h a b), fun v ↦ ?_⟩
  obtain ⟨i, b⟩ := reaches_core p (turn p v)
  exact ⟨⟨_, b⟩, (weak_meet ..).mpr ⟨i, 0, rfl⟩⟩

private def stampEq {L R} (C : Finset L) (D : Finset R) : Stamp C D ≃ (C ≃ D) × (D ≃ C) where
  toFun z := (z.1, z.1.symm.trans z.2)
  invFun z := (z.1, z.1.trans z.2)
  left_inv z := by
    apply Prod.ext
    · rfl
    · apply Equiv.ext
      intro x
      simp
  right_inv z := by
    apply Prod.ext
    · rfl
    · apply Equiv.ext
      intro x
      simp

/-- **Conditional uniform bijections.** Given the two specified nonempty core sets,
the alternating cyclic restrictions form a uniform pair of independent bijections.
The denominator is $(k!)^2$, and the test on the pair is arbitrary.

Source: derived here for the
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499)
of Frieze–Karoński. -/
public theorem conditional_restrictions {m n} (mm : 0 < m) (nn : 0 < n) (C : Finset (Fin m))
    (D : Finset (Fin n)) (pos : 0 < C.card) (sz : C.card = D.card) (P : (C ≃ D) × (D ≃ C) → Prop) :
    probability (fun p : Draw (Fin m) (Fin n) ↦ leftCore p univ univ = C ∧
      ∃ (e : C ≃ D) (u : D ≃ C), P (e, u) ∧
        (∀ x : C, p.1 x = (e x).val) ∧ ∀ y : D, p.2 y = (u y).val) /
      probability (fun p : Draw (Fin m) (Fin n) ↦
        leftCore p univ univ = C ∧ rightCore p univ univ = D) =
      (Nat.card {z : (C ≃ D) × (D ≃ C) // P z} : ℝ) / (C.card.factorial : ℝ) ^ 2 := by
  let T (z : Stamp C D) := P (stampEq C D z)
  have iff (p : Draw (Fin m) (Fin n)) :
      (leftCore p univ univ = C ∧ ∃ (e : C ≃ D) (u : D ≃ C), P (e, u) ∧ (∀ x : C, p.1 x =
      (e x).val) ∧ ∀ y : D, p.2 y = (u y).val) ↔ leftCore p univ univ = C ∧ ∃ z, T z ∧
      fixed p z := by
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨e, u, h, f, g⟩
      refine ⟨(e, e.trans u), ?_, f, fun y ↦ by simpa using g y⟩
      change P (stampEq C D ((stampEq C D).symm (e, u)))
      rw [Equiv.apply_symm_apply]
      exact h
    · rintro ⟨z, t, f, g⟩
      exact ⟨z.1, z.1.symm.trans z.2, t, f, g⟩
  change pr _ / pr _ = _
  rw [eq_pr iff, tagged (subset_univ C) (subset_univ D), paired (subset_univ C) (subset_univ D) sz,
    Nat.card_congr ((stampEq C D).subtypeEquiv (fun _ ↦ Iff.rfl : ∀ z, T z ↔ P (stampEq C D z)))]
  simp only [Fintype.card_fin, ← sz]
  have cm : C.card ≤ m := by
    simpa using card_le_univ C
  have dn : D.card ≤ n := by
    simpa using card_le_univ D
  have ep : 0 < emptyMass (univ \ C) (univ \ D) := by
    rw [empty_law mm nn]
    unfold beta
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_sub cm, Nat.cast_sub dn]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (m : ℝ) - C.card ≤
        m by simp) (sub_nonneg.mpr (show (D.card : ℝ) ≤ n by exact_mod_cast dn))) _
    have dp : 0 < (D.card : ℝ) := by
      exact_mod_cast (show 0 < D.card by omega)
    nlinarith [mul_pos (Nat.cast_pos.mpr mm : (0 : ℝ) < m) dp]
  field_simp

/-- **Connectivity given the core size.** Exactly one in $k$ permutations of
the cyclic left labels consists of a single cycle, including the case $k=1$.

Source: derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499);
[Theorem 21.5](https://www.math.cmu.edu/~af1p/Book.pdf#page=493) is the one-type comparison. -/
public theorem connected_given_size {m n k} (mm : 0 < m) (nn : 0 < n) (kk : 0 < k)
    (km : k ≤ m) (kn : k ≤ n) :
    probability (fun p : Draw (Fin m) (Fin n) ↦
      (leftCore p univ univ).card = k ∧ (graph p).Connected) /
    probability (fun p : Draw (Fin m) (Fin n) ↦ (leftCore p univ univ).card = k) = 1 / (k : ℝ) := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, mm⟩⟩
  have iff (p : Draw (Fin m) (Fin n)) : (K p = k ∧ (graph p).Connected) ↔ K p = k ∧ conn p :=
      and_congr_right (fun _ ↦ ⟨fun g ↦ g.preconnected, fun g ↦ ⟨g⟩⟩)
  have mul := joint_mul (m := m) (n := n) k kk
  have h : 0 < joint m n k := by
    rw [joint_exact mm nn kk]
    unfold tail W rate
    apply mul_pos (by have a := Nat.descFactorial_pos.mpr km; have b :=
        Nat.descFactorial_pos.mpr kn; positivity) _
    field_simp
    have le : (k : ℝ) ≤ m := by
      exact_mod_cast km
    linarith [(Nat.cast_pos.mpr nn : (0 : ℝ) < n)]
  change pr _ / pr _ = _
  rw [eq_pr iff, ← mul]
  change joint m n k / (joint m n k * k) = _
  field_simp

private lemma connected_iff_all {m n} (mm : 0 < m) (p : Draw (Fin m) (Fin n)) :
    (graph p).Connected ↔ conn p := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, mm⟩⟩
  exact ⟨fun h ↦ h.preconnected, fun h ↦ ⟨h⟩⟩

private lemma conn0 {m n} (mm : 0 < m) :
    probability (fun p : Draw (Fin m) (Fin n) ↦ (graph p).Connected) = jointTail m n 0 :=
    eq_pr (fun p ↦ by rw [connected_iff_all mm]; exact (and_iff_right (Kpos mm p)).symm)

/-- **Exact weak connectivity probability.** Add the one-cycle mass over all possible
core sizes. Each size contributes its probability divided by that size; expanding the difference
of successive core-size survival probabilities gives the displayed sum.

Source: derived for Frieze–Karoński's
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499);
[Theorem 21.5](https://www.math.cmu.edu/~af1p/Book.pdf#page=493) treats one type. -/
public theorem connectivity_sum {m n} (mm : 0 < m) (nn : 0 < n) :
    probability (fun p : Draw (Fin m) (Fin n) ↦ (graph p).Connected) = ∑ i ∈ range (min m n),
    let k := i + 1
(m.descFactorial k : ℝ) * (n.descFactorial k : ℝ) / ((m : ℝ) * n) ^ k * (1 / (m : ℝ) + 1 /
    (n : ℝ) - (k : ℝ) / ((m : ℝ) * n)) := by
  have zeros (i : ℕ) (_ : i ∈ range (m + 1)) (hi : i ∉ range (min m n)) :
      joint m n (i + 1) = 0 := by
    have hmin : min m n ≤ i := Nat.le_of_not_gt (mt mem_range.mpr hi)
    rw [joint_exact mm nn (by omega)]
    rcases le_total m n with h | h
    · rw [min_eq_left h] at hmin
      simp [tail, W, Nat.sub_eq_zero_of_le hmin]
    · rw [min_eq_right h] at hmin
      simp [tail, W, Nat.sub_eq_zero_of_le hmin]
  rw [conn0 mm, joint_sum]
  simp only [zero_add]
  rw [← sum_subset (range_mono (by omega : min m n ≤ m + 1)) zeros]
  apply sum_congr rfl
  intro i _
  exact joint_exact mm nn (by omega)

private lemma event_grid {m n} (mm : 0 < m) (nn : 0 < n) (x : ℝ) (hx : 0 ≤
    x) (p : Draw (Fin m) (Fin n)) : x < (K p : ℝ) / scale m n ↔ grid (scale m n) x < K p := by
  rw [lt_div_iff₀ (spos mm nn), grid, Nat.floor_lt (mul_nonneg (spos mm nn).le hx), mul_comm]

/-- **Rayleigh core-size limit.** When both side sizes diverge, the number of cyclic
labels on either side divided by the effective scale has survival $e^{-x^2/2}$.
No convergence of the aspect ratio is assumed.

Source: this rectangular limit is derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem core_rayleigh (M N : ℕ → ℕ) (mi : Tendsto M atTop atTop) (ni : Tendsto N atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i ↦ probability (fun p : Draw (Fin (M i)) (Fin (N i)) ↦
      x < ((leftCore p univ univ).card : ℝ) / scale (M i) (N i))) atTop
      (𝓝 (Real.exp (-(x ^ 2 / 2)))) := by
  let s (i) := scale (M i) (N i)
  let k (i) := grid (s i) x + 1
  have lim : Tendsto (fun i ↦ (k i : ℝ) / s i) atTop (𝓝 x) := by
    have z := (floor_scale mi ni hx).add (tendsto_inv_atTop_zero.comp (scale_inf mi ni))
    rw [add_zero] at z
    apply z.congr'
    filter_upwards with i
    dsimp [s, k]
    push_cast
    ring
  apply (window mi ni lim).congr'
  filter_upwards [mi.eventually_gt_atTop 0, ni.eventually_gt_atTop 0] with i mm nn
  rw [← cut_law mm nn]
  symm
  exact eq_pr (fun p ↦ (event_grid mm nn x hx p).trans (by rfl))

private lemma gaussian_half : (∫ y in Set.Ici (0 : ℝ), Real.exp (-((0 + y) ^ 2 / 2))) =
    Real.sqrt (Real.pi / 2) := by
  rw [integral_Ici_eq_integral_Ioi]
  simp only [zero_add]
  have eq (y : ℝ) : -(y ^ 2 / 2) = -(1 / 2 : ℝ) * y ^ 2 := by
    ring
  simp_rw [eq]
  rw [integral_gaussian_Ioi]
  norm_num
  field_simp
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact h

/-- **Rectangular connectivity equivalent.** At effective scale $s$, the weak
connectivity probability is asymptotic to $\sqrt{\pi/2}/s$, including arbitrarily
unbalanced growing sides.

Source: the two-type constant is derived here for the uniform bipartite maps of
Frieze–Karoński [Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem connectivity_limit (M N : ℕ → ℕ) (mi : Tendsto M atTop atTop)
    (ni : Tendsto N atTop atTop) :
    Tendsto (fun i ↦ scale (M i) (N i) *
      probability (fun p : Draw (Fin (M i)) (Fin (N i)) ↦ (graph p).Connected)) atTop
      (𝓝 (Real.sqrt (Real.pi / 2))) := by
  have z := scaled_tail_lim mi ni 0 le_rfl
  rw [gaussian_half] at z
  apply z.congr'
  filter_upwards [mi.eventually_gt_atTop 0] with i mm
  rw [conn0 mm]
  simp [grid]

/-- **Half-normal core given connectivity.** Conditioning on one weak component
weights each core size by its reciprocal. The conditional survival limit is the
Gaussian tail from $x$ to infinity divided by its half-line integral, written with
the integration origin translated to $x$.

Source: the conditional limit is derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem connected_core_halfNormal (M N : ℕ → ℕ) (mi : Tendsto M atTop atTop)
    (ni : Tendsto N atTop atTop) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i ↦ probability (fun p : Draw (Fin (M i)) (Fin (N i)) ↦
      x < ((leftCore p univ univ).card : ℝ) / scale (M i) (N i) ∧ (graph p).Connected) /
      probability (fun p : Draw (Fin (M i)) (Fin (N i)) ↦ (graph p).Connected)) atTop
      (𝓝 ((∫ y in Set.Ici (0 : ℝ), Real.exp (-((x + y) ^ 2 / 2))) / Real.sqrt (Real.pi / 2))) := by
  apply ((scaled_tail_lim mi ni x hx).div (connectivity_limit M N mi ni) (by positivity)).congr'
  filter_upwards [mi.eventually_gt_atTop 0, ni.eventually_gt_atTop 0] with i mm nn
  dsimp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ (spos mm nn).ne']
  congr 1
  unfold jointTail probability
  apply eq_pr
  intro p
  rw [event_grid mm nn x hx p, connected_iff_all mm]

/-- **Finite subset test for periodicity in a rectangle.** A label belongs to its
core iff it lies in a left subset permuted by the two-step return map and using only
allowed right labels. This tests actual cycles without deciding an unbounded return time.

Source: derived here for Frieze–Karoński's
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem mem_core_set {L R} [DecidableEq L] (p : Draw L R) (A : Finset L) (B : Finset R)
    (x : L) : x ∈ leftCore p A B ↔ ∃ C ∈ A.powerset, x ∈ C ∧ (∀ v ∈ C, p.1 v ∈ B) ∧
    C.image (p.2 ∘ p.1) = C := by
  rw [inCore]
  simp only [mem_powerset, Good, H]
  constructor
  · rintro ⟨C, ⟨s, f, g⟩, c⟩
    exact ⟨C, s, c, f, g⟩
  · rintro ⟨C, s, c, f, g⟩
    exact ⟨C, ⟨s, f, g⟩, c⟩

/-- **Finite cut test for weak connectivity.** It suffices to test left subsets.
Membership in a union of weak components is unchanged by a two-step turn. Both the
empty and full subsets must be excluded when searching for a separating cut.

Source: derived here for Frieze–Karoński
[Exercise 21.3.12](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem connected_iff_no_cut {L R} [Fintype L] [Nonempty L] (p : Draw L R) :
    (graph p).Connected ↔ ¬ ∃ C : Finset L, C.Nonempty ∧ C ≠ univ ∧
      ∀ v, p.2 (p.1 v) ∈ C ↔ v ∈ C := by
  classical
  have move (v : L) : meet (H p) v (H p v) := ⟨1, 0, rfl⟩
  have back (v : L) : meet (H p) (H p v) v := ⟨0, 1, rfl⟩
  constructor
  · rintro yes ⟨C, ⟨x, hx⟩, proper, closed⟩
    apply proper
    apply eq_univ_of_forall
    intro y
    obtain ⟨i, j, e⟩ := (weak_meet p (.inl x) (.inl y)).mp (yes.preconnected ..)
    have keep (k : ℕ) (v) : (H p)^[k] v ∈ C ↔ v ∈ C := by
      induction k with
      | zero =>
        rfl
      | succ k ih =>
        rw [iterate_succ_apply']
        exact (closed _).trans ih
    exact (keep j y).mp (e ▸ (keep i x).mpr hx)
  · intro no
    constructor
    intro a b
    apply (weak_meet ..).mpr
    by_contra missing
    let C := univ.filter (fun v ↦ meet (H p) (turn p a) v)
    have mem (v) : v ∈ C ↔ meet (H p) (turn p a) v := by
      simp [C]
    exact no ⟨C, ⟨turn p a, (mem _).mpr ⟨0, 0, rfl⟩⟩, fun e ↦
        missing ((mem _).mp (e.symm ▸ mem_univ (turn p b))), fun v ↦ (mem _).trans (Iff.trans
        ⟨fun h ↦ meet_trans h (back v), fun h ↦ meet_trans h (move v)⟩ (mem v).symm)⟩

/-- **Uniform return permutation.** On given nonempty core sets, any predicate of
one full two-step turn on the left has its uniform permutation probability. The
one-step bijection in each direction is not itself an endofunction on the left.

Source: derived here for Frieze–Karoński's
[Exercise 21.3.12 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem conditional_return {m n} (mm : 0 < m) (nn : 0 < n) (C : Finset (Fin m))
    (D : Finset (Fin n)) (pos : 0 < C.card) (sz : C.card = D.card) (P : Perm C → Prop) :
    probability (fun p : Draw (Fin m) (Fin n) ↦ leftCore p univ univ = C ∧
      ∃ (e : C ≃ D) (u : D ≃ C), P (e.trans u) ∧
        (∀ x : C, p.1 x = (e x).val) ∧ ∀ y : D, p.2 y = (u y).val) /
      probability (fun p : Draw (Fin m) (Fin n) ↦
        leftCore p univ univ = C ∧ rightCore p univ univ = D) =
      (Nat.card {u : Perm C // P u} : ℝ) / C.card.factorial := by
  let Q (z : (C ≃ D) × (D ≃ C)) := P (z.1.trans z.2)
  apply (conditional_restrictions mm nn C D pos sz Q).trans
  let e := (stampEq C D).symm.subtypeEquiv (p := Q) (q := fun z ↦ P z.2) (fun _ ↦ Iff.rfl)
  let t : {z : Stamp C D // P z.2} ≃ (C ≃ D) × {u : Perm C // P u} :=
    ⟨fun z ↦ (z.1.1, ⟨z.1.2, z.2⟩), fun z ↦ ⟨(z.1, z.2.1), z.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let iso : C ≃ D := Fintype.equivOfCardEq (by simpa using sz)
  rw [Nat.card_congr (e.trans t), Nat.card_prod, Nat.card_eq_fintype_card (α := C ≃ D),
    Fintype.card_equiv iso, Fintype.card_coe, Nat.cast_mul]
  field_simp

end MathlibExt.Probability.BipartiteRandomMappingCore
