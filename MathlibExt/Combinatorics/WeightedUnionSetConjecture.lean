/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The weighted union-set conjecture

Frankl's conjecture says that if a finite family of sets is closed under unions and has a nonempty
member, then some element lies in at least half of the members. In the Polymath11
discussion Gowers asked whether the half bound holds for admissible weights. Call a weight
`w : Finset V → ℝ` on the subsets of a finite set `V` *admissible* if it is nonnegative, `w ∅ = 0`,
`w (A ∪ B) ≥ min (w A) (w B)` for all `A B`, and `w` is not identically zero. When `w` takes only
the values `0` and `1`, admissibility means that the sets of weight `1` form a nonempty family that
is closed under unions and does not contain `∅`. The
question of Wang (Question 1.2) is whether for every admissible `w` some element `x` carries
at least a fixed fraction `c > 0` of the total weight, `p_x(w) = (∑ A ∋ x, w A) / (∑ A, w A) ≥ c`.

Yimeng Wang, *The weighted union-set conjecture is false* (arXiv:2609.25101v1,
19 September 2026, Theorem 1.3), shows that for every `ε > 0` there is an admissible weight on a
finite set with `p_x(w) < ε` for all `x`. This file formalizes the statement
(`WeightedUnionSetConjecture`) and proves it false
(`weightedUnionSetConjecture_refuted`). It does not affect Frankl's conjecture itself (indicator
weights).

## Main declarations

- `Admissible`, `freq`, `WeightedUnionSetConjecture`: the definitions and the statement.
- `weighted_union_set_false`: for every `ε > 0` there is a finite set and an admissible weight in
  which every element has `∑ A ∋ x, w A < ε * ∑ A, w A`.
- `weightedUnionSetConjecture_refuted`: `¬ WeightedUnionSetConjecture`.

## Proof outline

The proof follows the preprint. A chain `F₁ ⊆ ⋯ ⊆ F_k` of union-closed families not containing `∅`
gives the admissible weight `w A = ∑ {j | A ∈ F_j} 1 / |F_j|` (`mixW`), of total mass `k`, in which
the mass at `x` is `∑ j, |{A ∈ F_j | x ∈ A}| / |F_j|`. If every `x` has a *label* `b x` such that
`x` lies in no member of `F_j` for `j < b x` and in at most a `1 / r` fraction of the members of
`F_j` for `j > b x`, then every element carries mass at most `1 + k / r`, so with `k = r > 2 / ε`
the fraction is below `ε`. Such chains are built by induction on `k` (`stage_exists`): the step
clones the old families (`cl`) and adds a new largest family (`extend_exists`) in which the cloned
points have frequency at most `1 / r`.

The new family lives on `r` blocks, each with `(n + 1) * t` auxiliary points and `t` clones of every
old point (`n` is the old ground-set size). A *block state* is a nonfull set of auxiliary points
with no clone, or the full auxiliary block with any set of clones; `Ufam` is the family of
functions assigning a block state to each block with at least one full auxiliary block. `Gfam F`
consists of `Ufam` itself, the clones of members of `F`, and the unions of both kinds. The count
of members through a cloned point is `(1 / 2 + o (1)) / r` of `|Ufam|` for `t` large (`ext_arith`),
because a full block (prob. about `2^{-t}`) is what makes a set large, so the correction terms
(clones of `F` joined with `Ufam`) are few (`joinimg_card_le`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.WeightedUnionSet

open Finset

/-- A family of subsets of `V` is *good*: nonempty, free of the empty set, closed under union. -/
private structure Good {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Prop where
  nonempty : F.Nonempty
  empty_not_mem : ∅ ∉ F
  union_mem : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- Number of members of `F` containing the point `x`. -/
private def cnt {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  (F.filter (fun A => x ∈ A)).card

/-- The cloned copy of `A` along a clone map `anc : V' → Option V`: all clones of members of `A`. -/
private def cl {V V' : Type*} [DecidableEq V] [Fintype V'] [DecidableEq V']
    (anc : V' → Option V) (A : Finset V) : Finset V' :=
  univ.filter (fun y => ∃ v ∈ A, anc y = some v)

section Ext

variable (V : Type) [Fintype V] [DecidableEq V] (r t : ℕ)

/-- Auxiliary points of one block. -/
private abbrev Aux : Type := Fin ((Fintype.card V + 1) * t)
/-- Clones of the old coordinates in one block. -/
private abbrev Cl : Type := V × Fin t
/-- One block of the new ground set: auxiliary points on the left, clones on the right. -/
private abbrev Zt : Type := Aux V t ⊕ Cl V t
/-- The new ground set: `r` blocks. -/
private abbrev Gnd : Type := Fin r × Zt V t

/-- A block state, as a pair (auxiliary part, clone part). -/
private abbrev Pr : Type := Finset (Aux V t) × Finset (Cl V t)
/-- A function assigning a block state to every block. -/
private abbrev PF : Type := Fin r → Pr V t

/-- Block states with non-full auxiliary part and empty clone part. -/
private def St0 : Finset (Pr V t) :=
  (univ.filter (fun X : Finset (Aux V t) => X ≠ univ)) ×ˢ ({∅} : Finset (Finset (Cl V t)))

/-- Block states with full auxiliary part and any clone part. -/
private def St1 : Finset (Pr V t) :=
  ({univ} : Finset (Finset (Aux V t))) ×ˢ (univ : Finset (Finset (Cl V t)))

/-- All allowed block states. -/
private def St : Finset (Pr V t) := St0 V t ∪ St1 V t

/-- Block-state functions with all blocks allowed and at least one block with full auxiliary
part. -/
private def Ufam : Finset (PF V r t) :=
  (Fintype.piFinset (fun _ : Fin r => St V t)).filter (fun f => ∃ i, (f i).1 = univ)

/-- Membership in the subset of `Gnd` described by a block-state function. -/
private def inT (f : PF V r t) : Gnd V r t → Prop
  | (i, Sum.inl x) => x ∈ (f i).1
  | (i, Sum.inr c) => c ∈ (f i).2

private instance (f : PF V r t) : DecidablePred (inT V r t f) := fun p => by
  rcases p with ⟨i, x | c⟩ <;> simp only [inT] <;> infer_instance

/-- The subset of `Gnd` described by a block-state function. -/
private def T (f : PF V r t) : Finset (Gnd V r t) := univ.filter (inT V r t f)

/-- Blockwise union of two block-state functions. -/
private def joinP (f g : PF V r t) : PF V r t := fun i => ((f i).1 ∪ (g i).1, (f i).2 ∪ (g i).2)

/-- The block-state function of the clone `E(A)` of `A`: no auxiliary points, all clones of `A`. -/
private def EP (A : Finset V) : PF V r t := fun _ => (∅, A ×ˢ (univ : Finset (Fin t)))

/-- The clone map: auxiliary points have no ancestor, clone `(v, k)` has ancestor `v`. -/
private def ancf : Gnd V r t → Option V
  | (_, Sum.inl _) => none
  | (_, Sum.inr c) => some c.1

/-- The extended family. -/
private def Gfam (F : Finset (Finset V)) : Finset (Finset (Gnd V r t)) :=
  (Ufam V r t).image (T V r t) ∪ F.image (fun A => T V r t (EP V r t A)) ∪
    F.biUnion (fun A => (Ufam V r t).image (fun f => T V r t (joinP V r t f (EP V r t A))))

end Ext

section ExtStruct

variable (V : Type) [Fintype V] [DecidableEq V] (r t : ℕ)

/-- Membership of an auxiliary point in `T f`. -/
private theorem mem_T_inl (f : PF V r t) (i : Fin r) (x : Aux V t) :
    (i, Sum.inl x) ∈ T V r t f ↔ x ∈ (f i).1 := by
  simp [T, inT]

/-- Membership of a clone in `T f`. -/
private theorem mem_T_inr (f : PF V r t) (i : Fin r) (c : Cl V t) :
    (i, Sum.inr c) ∈ T V r t f ↔ c ∈ (f i).2 := by
  simp [T, inT]

/-- `T` is injective. -/
private theorem T_injective : Function.Injective (T V r t) := by
  intro f g h
  funext i
  refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun c => ?_)
  · rw [← mem_T_inl V r t f i x, h, mem_T_inl]
  · rw [← mem_T_inr V r t f i c, h, mem_T_inr]

/-- `T` turns blockwise union into union. -/
private theorem T_union (f g : PF V r t) : T V r t f ∪ T V r t g = T V r t (joinP V r t f g) := by
  ext ⟨i, x | c⟩
  · simp [mem_T_inl, joinP]
  · simp [mem_T_inr, joinP]

/-- The set `St` of allowed block states is closed under union. -/
private theorem St_union_mem {p q : Pr V t} (hp : p ∈ St V t) (hq : q ∈ St V t) :
    (p.1 ∪ q.1, p.2 ∪ q.2) ∈ St V t := by
  obtain ⟨X, C⟩ := p
  obtain ⟨X', C'⟩ := q
  simp only [St, St0, St1, mem_union, mem_product, mem_filter, mem_univ, true_and,
    mem_singleton] at hp hq ⊢
  by_cases hXX : X ∪ X' = univ
  · right
    exact ⟨hXX, trivial⟩
  · rcases hp with ⟨hX, hC⟩ | ⟨hX, -⟩
    · rcases hq with ⟨hX', hC'⟩ | ⟨hX', -⟩
      · left
        exact ⟨hXX, by rw [hC, hC', union_empty]⟩
      · exact absurd (by rw [hX']; exact sup_top_eq _) hXX
    · exact absurd (by rw [hX]; exact top_sup_eq _) hXX

/-- Membership in `cl (ancf V r t) A`. -/
private theorem cl_mem (A : Finset V) (y : Gnd V r t) :
    y ∈ cl (ancf V r t) A ↔ ∃ v ∈ A, ancf V r t y = some v := by
  simp [cl]

/-- The clone `cl` of `A` is the set `T` of the clone state function. -/
private theorem cl_eq_T (A : Finset V) : cl (ancf V r t) A = T V r t (EP V r t A) := by
  ext ⟨i, x | c⟩
  · simp [mem_T_inl, EP, cl_mem, ancf]
  · simp [mem_T_inr, EP, cl_mem, ancf]

/-- Clones of a union are the blockwise union of clones. -/
private theorem EP_union (A B : Finset V) :
    joinP V r t (EP V r t A) (EP V r t B) = EP V r t (A ∪ B) := by
  funext i
  simp [joinP, EP, union_product]

/-- Blockwise union is associative. -/
private theorem joinP_assoc (f g h : PF V r t) :
    joinP V r t (joinP V r t f g) h = joinP V r t f (joinP V r t g h) := by
  funext i
  simp [joinP, union_assoc]

/-- Blockwise union is commutative. -/
private theorem joinP_comm (f g : PF V r t) : joinP V r t f g = joinP V r t g f := by
  funext i
  simp [joinP, union_comm]

/-- Membership in `Ufam`. -/
private theorem mem_Ufam (f : PF V r t) :
    f ∈ Ufam V r t ↔ (∀ i, f i ∈ St V t) ∧ ∃ i, (f i).1 = univ := by
  simp [Ufam, Fintype.mem_piFinset]

/-- `Ufam` is closed under blockwise union. -/
private theorem joinP_mem_Ufam {f g : PF V r t} (hf : f ∈ Ufam V r t) (hg : g ∈ Ufam V r t) :
    joinP V r t f g ∈ Ufam V r t := by
  rw [mem_Ufam] at hf hg ⊢
  obtain ⟨hf1, i, hi⟩ := hf
  refine ⟨fun j => St_union_mem V t (hf1 j) (hg.1 j), i, ?_⟩
  simp [joinP, hi]

omit [DecidableEq V] in
/-- Every old coordinate has a clone. -/
private theorem ancf_surj (hr : 1 ≤ r) (ht : 1 ≤ t) (v : V) : ∃ y, ancf V r t y = some v :=
  ⟨(⟨0, hr⟩, Sum.inr (v, ⟨0, ht⟩)), rfl⟩

/-- Membership in `Gfam`, unfolded into its three pieces. -/
private theorem mem_Gfam_iff (F : Finset (Finset V)) (S : Finset (Gnd V r t)) :
    S ∈ Gfam V r t F ↔ (∃ f ∈ Ufam V r t, T V r t f = S) ∨
      (∃ A ∈ F, T V r t (EP V r t A) = S) ∨
      ∃ A ∈ F, ∃ f ∈ Ufam V r t, T V r t (joinP V r t f (EP V r t A)) = S := by
  simp only [Gfam, mem_union, mem_image, mem_biUnion]
  rw [or_assoc]

/-- The clone of a member of `F` lies in `Gfam`. -/
private theorem cl_mem_Gfam (F : Finset (Finset V)) {A : Finset V} (hA : A ∈ F) :
    cl (ancf V r t) A ∈ Gfam V r t F := by
  rw [cl_eq_T, mem_Gfam_iff]
  exact Or.inr (Or.inl ⟨A, hA, rfl⟩)

/-- The `T` of a member of `Ufam` lies in `Gfam`. -/
private theorem T_mem_Gfam_left (F : Finset (Finset V)) {f : PF V r t} (hf : f ∈ Ufam V r t) :
    T V r t f ∈ Gfam V r t F := by
  rw [mem_Gfam_iff]
  exact Or.inl ⟨f, hf, rfl⟩

/-- The `T` of a join of a member of `Ufam` with a clone lies in `Gfam`. -/
private theorem T_join_mem_Gfam (F : Finset (Finset V)) {f : PF V r t} (hf : f ∈ Ufam V r t)
    {A : Finset V} (hA : A ∈ F) : T V r t (joinP V r t f (EP V r t A)) ∈ Gfam V r t F := by
  rw [mem_Gfam_iff]
  exact Or.inr (Or.inr ⟨A, hA, f, hf, rfl⟩)

/-- A clone element of `T (EP A)` for nonempty `A`. -/
private theorem exists_mem_T_EP (hr : 1 ≤ r) (ht : 1 ≤ t) {A : Finset V} (hA : A ≠ ∅) :
    ∃ p, p ∈ T V r t (EP V r t A) ∧ ∀ f : PF V r t, p ∈ T V r t (joinP V r t f (EP V r t A)) := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  refine ⟨(⟨0, hr⟩, Sum.inr (v, ⟨0, ht⟩)), ?_, fun f => ?_⟩
  · rw [mem_T_inr]
    simp [EP, hv]
  · rw [mem_T_inr]
    simp [joinP, EP, hv]

/-- The union of two members of `Gfam` of the first kind. -/
private theorem Gfam_union_aux (F : Finset (Finset V)) (hF : Good F) {S S' : Finset (Gnd V r t)}
    (hS : S ∈ Gfam V r t F) (hS' : S' ∈ Gfam V r t F) : S ∪ S' ∈ Gfam V r t F := by
  have h11 : ∀ f ∈ Ufam V r t, ∀ g ∈ Ufam V r t, T V r t f ∪ T V r t g ∈ Gfam V r t F := by
    intro f hf g hg
    rw [T_union]
    exact T_mem_Gfam_left V r t F (joinP_mem_Ufam V r t hf hg)
  have h12 : ∀ f ∈ Ufam V r t, ∀ A ∈ F, T V r t f ∪ T V r t (EP V r t A) ∈ Gfam V r t F := by
    intro f hf A hA
    rw [T_union]
    exact T_join_mem_Gfam V r t F hf hA
  have h13 : ∀ f ∈ Ufam V r t, ∀ g ∈ Ufam V r t, ∀ A ∈ F,
      T V r t f ∪ T V r t (joinP V r t g (EP V r t A)) ∈ Gfam V r t F := by
    intro f hf g hg A hA
    rw [T_union, ← joinP_assoc]
    exact T_join_mem_Gfam V r t F (joinP_mem_Ufam V r t hf hg) hA
  have h22 : ∀ A ∈ F, ∀ B ∈ F,
      T V r t (EP V r t A) ∪ T V r t (EP V r t B) ∈ Gfam V r t F := by
    intro A hA B hB
    rw [T_union, EP_union, ← cl_eq_T]
    exact cl_mem_Gfam V r t F (hF.union_mem A hA B hB)
  have h23 : ∀ A ∈ F, ∀ g ∈ Ufam V r t, ∀ B ∈ F,
      T V r t (EP V r t A) ∪ T V r t (joinP V r t g (EP V r t B)) ∈ Gfam V r t F := by
    intro A hA g hg B hB
    rw [T_union, joinP_comm V r t (EP V r t A), joinP_assoc, EP_union]
    exact T_join_mem_Gfam V r t F hg (hF.union_mem B hB A hA)
  have h33 : ∀ f ∈ Ufam V r t, ∀ A ∈ F, ∀ g ∈ Ufam V r t, ∀ B ∈ F,
      T V r t (joinP V r t f (EP V r t A)) ∪ T V r t (joinP V r t g (EP V r t B)) ∈
        Gfam V r t F := by
    intro f hf A hA g hg B hB
    rw [T_union]
    have : joinP V r t (joinP V r t f (EP V r t A)) (joinP V r t g (EP V r t B)) =
        joinP V r t (joinP V r t f g) (EP V r t (A ∪ B)) := by
      rw [← EP_union, joinP_assoc, ← joinP_assoc V r t (EP V r t A),
        joinP_comm V r t (EP V r t A) g, joinP_assoc V r t g, ← joinP_assoc]
    rw [this]
    exact T_join_mem_Gfam V r t F (joinP_mem_Ufam V r t hf hg) (hF.union_mem A hA B hB)
  rw [mem_Gfam_iff] at hS hS'
  rcases hS with ⟨f, hf, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, hA, f, hf, rfl⟩ <;>
    rcases hS' with ⟨g, hg, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨B, hB, g, hg, rfl⟩
  · exact h11 f hf g hg
  · exact h12 f hf B hB
  · exact h13 f hf g hg B hB
  · rw [union_comm]
    exact h12 g hg A hA
  · exact h22 A hA B hB
  · exact h23 A hA g hg B hB
  · rw [union_comm]
    exact h13 g hg f hf A hA
  · rw [union_comm]
    exact h23 B hB f hf A hA
  · exact h33 f hf A hA g hg B hB

/-- The extended family built from a good family is good. -/
private theorem Gfam_good (hr : 1 ≤ r) (ht : 1 ≤ t) (F : Finset (Finset V)) (hF : Good F) :
    Good (Gfam V r t F) := by
  refine ⟨?_, ?_, fun A hA B hB => Gfam_union_aux V r t F hF hA hB⟩
  · obtain ⟨A, hA⟩ := hF.nonempty
    exact ⟨_, cl_mem_Gfam V r t F hA⟩
  · intro h0
    rw [mem_Gfam_iff] at h0
    rcases h0 with ⟨f, hf, h⟩ | ⟨A, hA, h⟩ | ⟨A, hA, f, hf, h⟩
    · obtain ⟨-, i, hi⟩ := (mem_Ufam V r t f).1 hf
      have hne : Nonempty (Aux V t) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) ht⟩⟩
      obtain ⟨x⟩ := hne
      have hx : (i, Sum.inl x) ∈ T V r t f := by
        rw [mem_T_inl, hi]
        exact mem_univ x
      rw [h] at hx
      exact notMem_empty _ hx
    · have hA0 : A ≠ ∅ := fun h' => hF.empty_not_mem (h' ▸ hA)
      obtain ⟨p, hp, -⟩ := exists_mem_T_EP V r t hr ht hA0
      rw [h] at hp
      exact notMem_empty _ hp
    · have hA0 : A ≠ ∅ := fun h' => hF.empty_not_mem (h' ▸ hA)
      obtain ⟨p, -, hp⟩ := exists_mem_T_EP V r t hr ht hA0
      have := hp f
      rw [h] at this
      exact notMem_empty _ this

end ExtStruct

section ExtCountU

variable (V : Type) [Fintype V] [DecidableEq V] (r t : ℕ)

omit [DecidableEq V] in
/-- Number of auxiliary points of one block. -/
private theorem card_Aux_eq : Fintype.card (Aux V t) = (Fintype.card V + 1) * t := by
  simp

omit [DecidableEq V] in
/-- Number of clones of one block. -/
private theorem card_Cl_eq : Fintype.card (Cl V t) = Fintype.card V * t := by
  simp

omit [DecidableEq V] in
/-- The number of block states with non-full auxiliary part and empty clone part. -/
private theorem St0_card : (St0 V t).card = 2 ^ ((Fintype.card V + 1) * t) - 1 := by
  unfold St0
  rw [card_product, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset, card_Aux_eq, card_singleton, mul_one]

omit [DecidableEq V] in
/-- The number of block states with full auxiliary part. -/
private theorem St1_card : (St1 V t).card = 2 ^ (Fintype.card V * t) := by
  unfold St1
  rw [card_product, card_singleton, one_mul, card_univ, Fintype.card_finset, card_Cl_eq]

omit [DecidableEq V] in
/-- Membership in `St0`. -/
private theorem mem_St0 (p : Pr V t) : p ∈ St0 V t ↔ p.1 ≠ univ ∧ p.2 = ∅ := by
  obtain ⟨X, C⟩ := p
  simp [St0, eq_comm]

omit [DecidableEq V] in
/-- Membership in `St1`. -/
private theorem mem_St1 (p : Pr V t) : p ∈ St1 V t ↔ p.1 = univ := by
  obtain ⟨X, C⟩ := p
  simp [St1, eq_comm]

omit [DecidableEq V] in
/-- The two kinds of block states are disjoint. -/
private theorem St0_disjoint_St1 : Disjoint (St0 V t) (St1 V t) := by
  rw [disjoint_left]
  intro p hp0 hp1
  exact ((mem_St0 V t p).1 hp0).1 ((mem_St1 V t p).1 hp1)

/-- The number of allowed block states. -/
private theorem St_card : (St V t).card = (St0 V t).card + (St1 V t).card := by
  unfold St
  exact card_union_of_disjoint (St0_disjoint_St1 V t)

/-- `St0` is contained in `St`. -/
private theorem St0_subset_St : St0 V t ⊆ St V t := subset_union_left

/-- A block state with a nonempty clone part, allowed, lies in `St1`. -/
private theorem mem_St1_of_mem_St (p : Pr V t) (hp : p ∈ St V t) (hne : p.2 ≠ ∅) : p ∈ St1 V t := by
  rcases mem_union.1 hp with h | h
  · exact absurd ((mem_St0 V t p).1 h).2 hne
  · exact h

/-- Description of `Ufam` as a difference of two product sets. -/
private theorem Ufam_eq_sdiff :
    Ufam V r t = Fintype.piFinset (fun _ : Fin r => St V t) \
      Fintype.piFinset (fun _ : Fin r => St0 V t) := by
  ext f
  simp only [Ufam, mem_filter, Fintype.mem_piFinset, mem_sdiff, not_forall]
  constructor
  · rintro ⟨hf, i, hi⟩
    refine ⟨hf, i, fun h0 => ?_⟩
    exact ((mem_St0 V t (f i)).1 h0).1 hi
  · rintro ⟨hf, i, hi⟩
    refine ⟨hf, i, ?_⟩
    rcases mem_union.1 (hf i) with h | h
    · exact absurd h hi
    · exact (mem_St1 V t (f i)).1 h

/-- The number of block-state functions with all blocks allowed and at least one block full. -/
private theorem Ufam_card : (Ufam V r t).card = (St V t).card ^ r - (St0 V t).card ^ r := by
  rw [Ufam_eq_sdiff, card_sdiff_of_subset
    (Fintype.piFinset_subset _ _ (fun _ => St0_subset_St V t)),
    Fintype.card_piFinset, Fintype.card_piFinset]
  simp

/-- Membership of a clone in the subset described by a block-state function. -/
private theorem mem_T_inr' (f : PF V r t) (i : Fin r) (c : Cl V t) :
    ((i, Sum.inr c) : Gnd V r t) ∈ T V r t f ↔ c ∈ (f i).2 := by
  simp [T, inT]

omit [DecidableEq V] in
/-- The number of subsets of a finite type containing a given element. -/
private theorem card_filter_mem_univ {α : Type} [Fintype α] [DecidableEq α] (c : α) :
    ((univ : Finset (Finset α)).filter (fun C => c ∈ C)).card = 2 ^ (Fintype.card α - 1) := by
  have h : (univ : Finset (Finset α)).filter (fun C => c ∈ C) =
      (univ.erase c).powerset.image (insert c) := by
    ext C
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hc
      refine ⟨C.erase c, fun x hx => ?_, insert_erase hc⟩
      simp only [mem_erase] at hx ⊢
      exact ⟨hx.1, mem_univ _⟩
    · rintro ⟨D, _, rfl⟩
      exact mem_insert_self _ _
  rw [h, card_image_of_injOn, card_powerset, card_erase_of_mem (mem_univ _), card_univ]
  intro D hD E hE hDE
  have hD' : c ∉ D := fun hc => by simpa using (mem_powerset.1 hD) hc
  have hE' : c ∉ E := fun hc => by simpa using (mem_powerset.1 hE) hc
  rw [← erase_insert hD', ← erase_insert hE', hDE]

/-- Block states with full auxiliary part whose clone part contains the clone `c`. -/
private def St1c (c : Cl V t) : Finset (Pr V t) :=
  ({univ} : Finset (Finset (Aux V t))) ×ˢ
    ((univ : Finset (Finset (Cl V t))).filter (fun C => c ∈ C))

/-- The number of block states in `St1c`. -/
private theorem St1c_card (c : Cl V t) : (St1c V t c).card = 2 ^ (Fintype.card V * t - 1) := by
  unfold St1c
  rw [card_product, card_singleton, one_mul, card_filter_mem_univ, card_Cl_eq]

/-- A block state in `St` whose clone part contains `c` lies in `St1c`. -/
private theorem mem_St1c_of_mem_St (c : Cl V t) (p : Pr V t) (hp : p ∈ St V t) (hc : c ∈ p.2) :
    p ∈ St1c V t c := by
  have h1 := (mem_St1 V t p).1 (mem_St1_of_mem_St V t p hp (fun h => by simp [h] at hc))
  obtain ⟨X, C⟩ := p
  simp only at h1 hc
  simp [St1c, h1, hc]

/-- Each clone lies in at most `2 ^ (n t - 1) * |St| ^ (r - 1)` of the sets `T f`, `f ∈ Ufam`. -/
private theorem cnt_U_le (i : Fin r) (c : Cl V t) :
    (((Ufam V r t).image (T V r t)).filter (fun S => ((i, Sum.inr c) : Gnd V r t) ∈ S)).card ≤
      2 ^ (Fintype.card V * t - 1) * (St V t).card ^ (r - 1) := by
  rw [filter_image]
  refine card_image_le.trans ?_
  have hsub : (Ufam V r t).filter (fun f => ((i, Sum.inr c) : Gnd V r t) ∈ T V r t f) ⊆
      Fintype.piFinset (fun j : Fin r => if j = i then St1c V t c else St V t) := by
    intro f hf
    rw [mem_filter, mem_T_inr'] at hf
    obtain ⟨hfU, hcf⟩ := hf
    have hfSt : ∀ j, f j ∈ St V t := by
      have := (mem_filter.1 hfU).1
      exact Fintype.mem_piFinset.1 this
    rw [Fintype.mem_piFinset]
    intro j
    by_cases h : j = i
    · have e : (if j = i then St1c V t c else St V t) = St1c V t c := by simp [h]
      rw [e, h]
      exact mem_St1c_of_mem_St V t c _ (hfSt _) hcf
    · have e : (if j = i then St1c V t c else St V t) = St V t := by simp [h]
      rw [e]
      exact hfSt j
  refine (card_le_card hsub).trans ?_
  have e : (if i = i then St1c V t c else St V t) = St1c V t c := by simp
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), e, St1c_card]
  have hprod : ∏ j ∈ univ.erase i, (if j = i then St1c V t c else St V t).card =
      (St V t).card ^ (r - 1) := by
    rw [prod_congr rfl (g := fun _ => (St V t).card) (fun j hj => by simp [ne_of_mem_erase hj]),
      prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [hprod]

end ExtCountU

section ExtCountR

variable (V : Type) [Fintype V] [DecidableEq V] (r t : ℕ)

/-- Counting block-state functions with at least one block of full auxiliary part, when the
allowed block states split into a part `Q0` with non-full auxiliary part and a part `Q1` with
full auxiliary part. -/
private theorem card_piFinset_filter_exists_full (Q0 Q1 : Finset (Pr V t))
    (h0 : ∀ q ∈ Q0, q.1 ≠ univ) (h1 : ∀ q ∈ Q1, q.1 = univ) :
    ((Fintype.piFinset (fun _ : Fin r => Q0 ∪ Q1)).filter
        (fun g : PF V r t => ∃ i, (g i).1 = univ)).card =
      (Q0.card + Q1.card) ^ r - Q0.card ^ r := by
  have hdisj : Disjoint Q0 Q1 := by
    rw [Finset.disjoint_left]
    intro q hq0 hq1
    exact h0 q hq0 (h1 q hq1)
  have hsub : Fintype.piFinset (fun _ : Fin r => Q0) ⊆
      Fintype.piFinset (fun _ : Fin r => Q0 ∪ Q1) := by
    intro g hg
    rw [Fintype.mem_piFinset] at hg ⊢
    intro i
    exact Finset.mem_union_left _ (hg i)
  have heq : (Fintype.piFinset (fun _ : Fin r => Q0 ∪ Q1)).filter
        (fun g : PF V r t => ∃ i, (g i).1 = univ) =
      Fintype.piFinset (fun _ : Fin r => Q0 ∪ Q1) \ Fintype.piFinset (fun _ : Fin r => Q0) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_union]
    constructor
    · rintro ⟨hg, i, hi⟩
      refine ⟨hg, fun hg0 => h0 _ (hg0 i) hi⟩
    · rintro ⟨hg, hn⟩
      refine ⟨hg, ?_⟩
      by_contra hcon
      push Not at hcon
      apply hn
      intro i
      rcases hg i with h | h
      · exact h
      · exact absurd (h1 _ h) (hcon i)
  rw [heq, Finset.card_sdiff_of_subset hsub, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj]

/-- The sets `T (f ∨ E(A))`, for `f` in `Ufam`, are at most `(|St0| + 2^((n-1)t))^r - |St0|^r`
many: each block is either in `St0 × {E(A)}` or in a clone interval above `E(A)`. -/
private theorem joinimg_card_le (A : Finset V) (hA : A.Nonempty) :
    ((Ufam V r t).image (fun f => T V r t (joinP V r t f (EP V r t A)))).card ≤
      ((St0 V t).card + 2 ^ ((Fintype.card V - 1) * t)) ^ r - (St0 V t).card ^ r := by
  set cA : Finset (Cl V t) := A ×ˢ (univ : Finset (Fin t)) with hcA
  set Q0 : Finset (Pr V t) :=
    (univ.filter (fun X : Finset (Aux V t) => X ≠ univ)) ×ˢ ({cA} : Finset (Finset (Cl V t)))
    with hQ0
  set Q1 : Finset (Pr V t) :=
    ({univ} : Finset (Finset (Aux V t))) ×ˢ (Finset.Icc cA (univ : Finset (Cl V t))) with hQ1
  have hQ0c : Q0.card = (St0 V t).card := by
    simp only [hQ0, St0, Finset.card_product, Finset.card_singleton]
  have hcAc : cA.card = A.card * t := by
    simp only [hcA, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hQ1c : Q1.card ≤ 2 ^ ((Fintype.card V - 1) * t) := by
    have hcard : (Finset.Icc cA (univ : Finset (Cl V t))).card =
        2 ^ (Fintype.card V * t - A.card * t) := by
      rw [Finset.card_Icc_finset (Finset.subset_univ _), hcAc, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have ht : t ≤ A.card * t := Nat.le_mul_of_pos_left t hA.card_pos
    have hexp : Fintype.card V * t - A.card * t ≤ (Fintype.card V - 1) * t := by
      rw [Nat.sub_one_mul]
      omega
    simp only [hQ1, Finset.card_product, Finset.card_singleton, one_mul, hcard]
    exact Nat.pow_le_pow_right Nat.two_pos hexp
  have h0 : ∀ q ∈ Q0, q.1 ≠ univ := by
    intro q hq
    simp only [hQ0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq.1
  have h1 : ∀ q ∈ Q1, q.1 = univ := by
    intro q hq
    simp only [hQ1, Finset.mem_product, Finset.mem_singleton] at hq
    exact hq.1
  have hsubW : (Ufam V r t).image (fun f => joinP V r t f (EP V r t A)) ⊆
      (Fintype.piFinset (fun _ : Fin r => Q0 ∪ Q1)).filter
        (fun g : PF V r t => ∃ i, (g i).1 = univ) := by
    intro g hg
    simp only [Finset.mem_image] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    simp only [Ufam, Finset.mem_filter, Fintype.mem_piFinset] at hf
    obtain ⟨hfSt, i0, hi0⟩ := hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_union]
    refine ⟨fun i => ?_, i0, ?_⟩
    · have hi := hfSt i
      simp only [St, Finset.mem_union, St0, St1, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton] at hi
      rcases hi with ⟨hne, hemp⟩ | ⟨hfull, -⟩
      · left
        simp only [hQ0, joinP, EP, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Finset.union_empty, hemp, Finset.empty_union]
        exact ⟨hne, rfl⟩
      · right
        simp only [hQ1, joinP, EP, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc,
          Finset.union_empty, hfull]
        exact ⟨trivial, Finset.subset_union_right, Finset.subset_univ _⟩
    · simp only [joinP, EP, Finset.union_empty]
      exact hi0
  have hW := card_piFinset_filter_exists_full V r t Q0 Q1 h0 h1
  calc ((Ufam V r t).image (fun f => T V r t (joinP V r t f (EP V r t A)))).card
      = (((Ufam V r t).image (fun f => joinP V r t f (EP V r t A))).image (T V r t)).card := by
        rw [Finset.image_image]; rfl
    _ ≤ ((Ufam V r t).image (fun f => joinP V r t f (EP V r t A))).card :=
        Finset.card_image_le
    _ ≤ _ := Finset.card_le_card hsubW
    _ = (Q0.card + Q1.card) ^ r - Q0.card ^ r := hW
    _ ≤ ((St0 V t).card + 2 ^ ((Fintype.card V - 1) * t)) ^ r - (St0 V t).card ^ r := by
        rw [hQ0c]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) r) _

end ExtCountR

/-- Upper Bernoulli inequality, written without subtraction. -/
private theorem bern_upper (x y : ℕ) :
    ∀ n : ℕ, (x + y) ^ (n + 1) ≤ x ^ (n + 1) + (n + 1) * y * (x + y) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern_upper x y n
    have h1 : x ^ (n + 1) ≤ (x + y) ^ (n + 1) :=
      Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    calc (x + y) ^ (n + 1 + 1) = (x + y) * (x + y) ^ (n + 1) := by ring
      _ ≤ (x + y) * (x ^ (n + 1) + (n + 1) * y * (x + y) ^ n) := Nat.mul_le_mul_left _ ih
      _ = x ^ (n + 1 + 1) + y * x ^ (n + 1) + (n + 1) * y * (x + y) ^ (n + 1) := by ring
      _ ≤ x ^ (n + 1 + 1) + y * (x + y) ^ (n + 1) + (n + 1) * y * (x + y) ^ (n + 1) := by
        have := Nat.mul_le_mul_left y h1
        omega
      _ = x ^ (n + 1 + 1) + (n + 1 + 1) * y * (x + y) ^ (n + 1) := by ring

/-- Lower Bernoulli inequality, written without subtraction. -/
private theorem bern_lower (x y : ℕ) :
    ∀ n : ℕ, x ^ (n + 1) + (n + 1) * y * x ^ n ≤ (x + y) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := bern_lower x y n
    calc x ^ (n + 1 + 1) + (n + 1 + 1) * y * x ^ (n + 1)
        ≤ (x + y) * (x ^ (n + 1) + (n + 1) * y * x ^ n) := by
          have e : (x + y) * (x ^ (n + 1) + (n + 1) * y * x ^ n)
              = x ^ (n + 1 + 1) + (n + 1 + 1) * y * x ^ (n + 1)
                + (n + 1) * y * y * x ^ n := by ring
          omega
      _ ≤ (x + y) * (x + y) ^ (n + 1) := Nat.mul_le_mul_left _ ih
      _ = (x + y) ^ (n + 1 + 1) := by ring

/-- Arithmetic core of the extension step. -/
private theorem ext_arith (r : ℕ) (hr : 2 ≤ r) (a b' c F K : ℕ) (hb' : 1 ≤ b')
    (hbK : 2 * c = K * b')
    (haK : a + 1 = K * (2 * c)) (hK1 : 4 * r + 1 ≤ K) (hK2 : 8 * r * F ≤ K) :
    r * (c * (a + 2 * c) ^ (r - 1) + F * ((a + b') ^ r - a ^ r + 1)) ≤
      (a + 2 * c) ^ r - a ^ r := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have hq : q + 2 - 1 = q + 1 := by omega
  rw [hq]
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * c := ⟨_, rfl⟩
  rw [← hb] at hbK haK ⊢
  have hK0 : 1 ≤ K := by omega
  have hb1 : 1 ≤ b := by rw [hbK]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbb : b' ≤ b := by rw [hbK]; exact Nat.le_mul_of_pos_left _ (by omega)
  have ha : 4 * (q + 2) * b ≤ a := by
    have : (4 * (q + 2) + 1) * b ≤ K * b := Nat.mul_le_mul_right _ hK1
    nlinarith
  -- abbreviations
  obtain ⟨m, hm⟩ : ∃ m, m = a + b := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : 1 ≤ m := by omega
  have hM1 : 1 ≤ m ^ (q + 1) := Nat.one_le_pow _ _ (by omega)
  -- (i)
  have hD : (a + b') ^ (q + 2) - a ^ (q + 2) ≤ (q + 2) * b' * m ^ (q + 1) := by
    have h1 : (a + b') ^ (q + 2) ≤ a ^ (q + 2) + (q + 2) * b' * (a + b') ^ (q + 1) :=
      bern_upper a b' (q + 1)
    have h2 : (a + b') ^ (q + 1) ≤ m ^ (q + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 := Nat.mul_le_mul_left ((q + 2) * b') h2
    omega
  -- (ii)
  have hL : (q + 2) * b * a ^ (q + 1) ≤ m ^ (q + 2) - a ^ (q + 2) := by
    have h1 : a ^ (q + 2) + (q + 2) * b * a ^ (q + 1) ≤ (a + b) ^ (q + 2) :=
      bern_lower a b (q + 1)
    rw [← hm] at h1
    omega
  -- (iii)
  have h3 : 3 * m ^ (q + 1) ≤ 4 * a ^ (q + 1) := by
    have h1 : m ^ (q + 1) ≤ a ^ (q + 1) + (q + 1) * b * m ^ q := by
      have := bern_upper a b q
      rwa [← hm] at this
    have h2 : 4 * ((q + 1) * b) ≤ m := by nlinarith
    have h4 := Nat.mul_le_mul_right (m ^ q) h2
    have e : m * m ^ q = m ^ (q + 1) := by ring
    have e2 : 4 * ((q + 1) * b) * m ^ q = 4 * ((q + 1) * b * m ^ q) := by ring
    omega
  -- (iv)
  have key : 4 * F * ((a + b') ^ (q + 2) - a ^ (q + 2) + 1) ≤ b * m ^ (q + 1) := by
    generalize hMdef : m ^ (q + 1) = M at hM1 hD h3 ⊢
    generalize hDdef : (a + b') ^ (q + 2) - a ^ (q + 2) = D at hD ⊢
    have h5 : 4 * F ≤ 4 * F * ((q + 2) * b' * M) := by
      apply Nat.le_mul_of_pos_right
      positivity
    have h6 : 4 * F * D ≤ 4 * F * ((q + 2) * b' * M) := Nat.mul_le_mul_left _ hD
    have h7 : 8 * (q + 2) * F * (b' * M) ≤ K * (b' * M) := Nat.mul_le_mul_right _ hK2
    rw [hbK]
    calc 4 * F * (D + 1) = 4 * F * D + 4 * F := by ring
      _ ≤ 4 * F * ((q + 2) * b' * M) + 4 * F * ((q + 2) * b' * M) := Nat.add_le_add h6 h5
      _ = 8 * (q + 2) * F * (b' * M) := by ring
      _ ≤ K * (b' * M) := h7
      _ = K * b' * M := by ring
  -- final
  generalize hMdef : m ^ (q + 1) = M at hM1 h3 key hL ⊢
  generalize hDdef : (a + b') ^ (q + 2) - a ^ (q + 2) = D at key ⊢
  generalize hAdef : a ^ (q + 1) = A at h3 hL
  generalize hSdef : m ^ (q + 2) - a ^ (q + 2) = S at hL ⊢
  have h8 := Nat.mul_le_mul_left ((q + 2) * b) h3
  have h9 := Nat.mul_le_mul_left (q + 2) key
  subst hb
  linarith

section
variable {V : Type} [Fintype V] [DecidableEq V] (r t : ℕ)

/-- The count of members of `Gfam` through a clone coordinate. -/
private theorem cnt_Gfam_le (F : Finset (Finset V)) (hF : Good F) (i : Fin r) (c : Cl V t) :
    cnt (Gfam V r t F) ((i, Sum.inr c) : Gnd V r t) ≤
      2 ^ (Fintype.card V * t - 1) * (St V t).card ^ (r - 1) +
        F.card * (((St0 V t).card + 2 ^ ((Fintype.card V - 1) * t)) ^ r -
          (St0 V t).card ^ r + 1) := by
  have h1 := cnt_U_le V r t i c
  have hB : ∀ A ∈ F, ((Ufam V r t).image
      (fun f => T V r t (joinP V r t f (EP V r t A)))).card ≤
      ((St0 V t).card + 2 ^ ((Fintype.card V - 1) * t)) ^ r - (St0 V t).card ^ r := by
    intro A hA
    refine joinimg_card_le V r t A (Finset.nonempty_iff_ne_empty.2 ?_)
    rintro rfl
    exact hF.empty_not_mem hA
  have h2 : ((F.image (fun A => T V r t (EP V r t A))).filter
      (fun S => ((i, Sum.inr c) : Gnd V r t) ∈ S)).card ≤ F.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le
  have h3 : ((F.biUnion (fun A => (Ufam V r t).image
      (fun f => T V r t (joinP V r t f (EP V r t A))))).filter
      (fun S => ((i, Sum.inr c) : Gnd V r t) ∈ S)).card ≤
      F.card * (((St0 V t).card + 2 ^ ((Fintype.card V - 1) * t)) ^ r -
        (St0 V t).card ^ r) := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_card_nsmul _ _ _ hB
  unfold cnt Gfam
  rw [Finset.filter_union, Finset.filter_union]
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := by
      rw [mul_add, mul_one]
      omega

/-- The size of `Gfam`. -/
private theorem card_Gfam_ge (F : Finset (Finset V)) :
    (St V t).card ^ r - (St0 V t).card ^ r ≤ (Gfam V r t F).card := by
  rw [← Ufam_card, ← Finset.card_image_of_injective _ (T_injective V r t)]
  refine Finset.card_le_card (fun S hS => ?_)
  unfold Gfam
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hS)

end

/-- Arithmetic glue: the numbers of the construction satisfy the hypotheses of `ext_arith`. -/
private theorem extend_numbers (r n F : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (hF : F ≤ 2 ^ n) :
    1 ≤ 2 ^ ((n - 1) * (n + r + 5)) ∧
      2 * 2 ^ (n * (n + r + 5) - 1) = 2 ^ (n + r + 5) * 2 ^ ((n - 1) * (n + r + 5)) ∧
      2 ^ ((n + 1) * (n + r + 5)) = 2 ^ (n + r + 5) * (2 * 2 ^ (n * (n + r + 5) - 1)) ∧
      4 * r + 1 ≤ 2 ^ (n + r + 5) ∧ 8 * r * F ≤ 2 ^ (n + r + 5) := by
  set t := n + r + 5 with ht
  have hnt : 1 ≤ n * t := Nat.mul_pos hn (by omega)
  have e1 : 2 * 2 ^ (n * t - 1) = 2 ^ (n * t) := by
    rw [← pow_succ']
    congr 1
    omega
  have e2 : n * t = t + (n - 1) * t := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have e3 : (n + 1) * t = t + n * t := by ring
  have h2r : r < 2 ^ r := Nat.lt_two_pow_self
  have h2t : 2 ^ t = 2 ^ n * 2 ^ r * 32 := by
    rw [ht, pow_add, pow_add]
    norm_num
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨Nat.one_le_two_pow, ?_, ?_, ?_, ?_⟩
  · rw [e1, ← pow_add, ← e2]
  · rw [e1, ← pow_add, ← e3]
  · rw [h2t]; nlinarith
  · rw [h2t]; nlinarith

set_option linter.unusedFintypeInType false in
/-- The extension step: from a good family `F` build a good family `G` on a bigger ground set
containing a clone of `F`, in which every cloned coordinate has frequency at most `1/r`. -/
private theorem extend_exists (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hF : Good F) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (anc : V' → Option V)
      (G : Finset (Finset V')),
      (∀ v, ∃ y, anc y = some v) ∧ Good G ∧ (∀ A ∈ F, cl anc A ∈ G) ∧
      ∀ y, (anc y).isSome → r * cnt G y ≤ G.card := by
  obtain ⟨A0, hA0⟩ := hF.nonempty
  have hA0ne : A0.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 ?_
    rintro rfl
    exact hF.empty_not_mem hA0
  obtain ⟨v0, -⟩ := hA0ne
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v0⟩
  have hFc : F.card ≤ 2 ^ Fintype.card V := by
    have := Finset.card_le_univ F
    rwa [Fintype.card_finset] at this
  obtain ⟨t, ht⟩ : ∃ t, t = Fintype.card V + r + 5 := ⟨_, rfl⟩
  refine ⟨Gnd V r t, inferInstance, inferInstance, ancf V r t, Gfam V r t F,
    ancf_surj V r _ (by omega) (by omega), Gfam_good V r _ (by omega) (by omega) F hF,
    fun A hA => cl_mem_Gfam V r _ F hA, ?_⟩
  intro y hy
  obtain ⟨i, z⟩ := y
  cases z with
  | inl x => simp [ancf] at hy
  | inr c =>
    have h1 := cnt_Gfam_le r t F hF i c
    have h2 := card_Gfam_ge (V := V) r t F
    obtain ⟨n1, n2, n3, n4, n5⟩ := extend_numbers r (Fintype.card V) F.card hr hn hFc
    rw [← ht] at n1 n2 n3 n4 n5
    have hnt : 1 ≤ Fintype.card V * t := Nat.mul_pos hn (by omega)
    have hSt0 : (St0 V t).card + 1 = 2 ^ ((Fintype.card V + 1) * t) := by
      rw [St0_card]
      have := Nat.one_le_two_pow (n := (Fintype.card V + 1) * t)
      omega
    have hSt : (St V t).card = (St0 V t).card + 2 * 2 ^ (Fintype.card V * t - 1) := by
      rw [St_card, St1_card, ← pow_succ']
      congr 2
      omega
    have key := ext_arith r hr (St0 V t).card (2 ^ ((Fintype.card V - 1) * t))
      (2 ^ (Fintype.card V * t - 1)) F.card (2 ^ t) n1 n2 (by rw [hSt0]; exact n3) n4 n5
    rw [← hSt] at key
    exact le_trans (le_trans (Nat.mul_le_mul_left r h1) key) h2

section CloneLemmas

variable {V V' : Type} [DecidableEq V] [Fintype V'] [DecidableEq V'] {anc : V' → Option V}

/-- Membership in a clone copy, by definition of `cl`. -/
private theorem mem_cl {A : Finset V} {y : V'} : y ∈ cl anc A ↔ ∃ v ∈ A, anc y = some v := by
  simp [cl]

/-- A point whose ancestor is `v` lies in `cl anc A` exactly when `v ∈ A`. -/
private theorem mem_cl_of_anc {A : Finset V} {y : V'} {v : V} (h : anc y = some v) :
    y ∈ cl anc A ↔ v ∈ A := by
  rw [mem_cl]
  constructor
  · rintro ⟨w, hw, hyw⟩
    rw [h] at hyw
    cases hyw
    exact hw
  · intro hv
    exact ⟨v, hv, h⟩

/-- A point with no ancestor lies in no clone copy. -/
private theorem not_mem_cl_of_anc_none {A : Finset V} {y : V'} (h : anc y = none) :
    y ∉ cl anc A := by
  rw [mem_cl]
  rintro ⟨w, _, hyw⟩
  rw [h] at hyw
  cases hyw

/-- The clone map is injective on subsets when every point of `V` has a clone. -/
private theorem cl_injective (hsurj : ∀ v, ∃ y, anc y = some v) :
    Function.Injective (cl anc) := by
  intro A B hAB
  ext v
  obtain ⟨y, hy⟩ := hsurj v
  rw [← mem_cl_of_anc (A := A) hy, ← mem_cl_of_anc (A := B) hy, hAB]

/-- The clone copy of a union is the union of the clone copies. -/
private theorem cl_union (A B : Finset V) : cl anc (A ∪ B) = cl anc A ∪ cl anc B := by
  ext y
  simp only [mem_cl, mem_union]
  constructor
  · rintro ⟨v, hv | hv, hy⟩
    · exact Or.inl ⟨v, hv, hy⟩
    · exact Or.inr ⟨v, hv, hy⟩
  · rintro (⟨v, hv, hy⟩ | ⟨v, hv, hy⟩)
    · exact ⟨v, Or.inl hv, hy⟩
    · exact ⟨v, Or.inr hv, hy⟩

/-- The clone copy of the empty set is empty. -/
private theorem cl_empty : cl anc (∅ : Finset V) = ∅ := by
  ext y
  simp [mem_cl]

/-- The clone copy is monotone. -/
private theorem cl_mono {A B : Finset V} (h : A ⊆ B) : cl anc A ⊆ cl anc B := by
  intro y hy
  rw [mem_cl] at hy ⊢
  obtain ⟨v, hv, hyv⟩ := hy
  exact ⟨v, h hv, hyv⟩

/-- Cloning a good family gives a good family. -/
private theorem good_image_cl (hsurj : ∀ v, ∃ y, anc y = some v)
    {F : Finset (Finset V)} (hF : Good F) :
    Good (F.image (cl anc)) where
  nonempty := hF.nonempty.image _
  empty_not_mem := by
    intro h
    obtain ⟨A, hA, hA0⟩ := mem_image.mp h
    have : A = ∅ := cl_injective hsurj (hA0.trans cl_empty.symm)
    exact hF.empty_not_mem (this ▸ hA)
  union_mem := by
    intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    exact mem_image.mpr ⟨A ∪ B, hF.union_mem A hA B hB, cl_union A B⟩

/-- Cloning a family preserves its cardinality. -/
private theorem card_image_cl (hsurj : ∀ v, ∃ y, anc y = some v) (F : Finset (Finset V)) :
    (F.image (cl anc)).card = F.card :=
  card_image_of_injective _ (cl_injective hsurj)

/-- The frequency of a cloned point is the frequency of its ancestor. -/
private theorem cnt_image_cl_some (hsurj : ∀ v, ∃ y, anc y = some v) (F : Finset (Finset V))
    {y : V'} {v : V} (h : anc y = some v) : cnt (F.image (cl anc)) y = cnt F v := by
  unfold cnt
  rw [filter_image, card_image_of_injective _ (cl_injective hsurj)]
  congr 1
  apply filter_congr
  intro A _
  exact mem_cl_of_anc h

/-- A point without ancestor has frequency zero in a cloned family. -/
private theorem cnt_image_cl_none (F : Finset (Finset V)) {y : V'} (h : anc y = none) :
    cnt (F.image (cl anc)) y = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A' hA'
  obtain ⟨A, _, rfl⟩ := mem_image.mp hA'
  exact not_mem_cl_of_anc_none h

end CloneLemmas

/-- Staged families: for every `k ≥ 1` there are good families `F 1 ⊆ ... ⊆ F k` on a common
ground set, and a birth stage `b x` of each point, such that a point is absent before its birth
stage and has frequency at most `1/r` from the next stage on. -/
private theorem stage_exists (r : ℕ) (hr : 2 ≤ r) : ∀ k : ℕ, 1 ≤ k →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : ℕ → Finset (Finset V)) (b : V → ℕ),
      (∀ j, 1 ≤ j → j ≤ k → Good (F j)) ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ k → F i ⊆ F j) ∧
      (∀ x, 1 ≤ b x ∧ b x ≤ k) ∧
      (∀ x j, 1 ≤ j → j < b x → cnt (F j) x = 0) ∧
      (∀ x j, b x < j → j ≤ k → r * cnt (F j) x ≤ (F j).card) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => {Finset.univ}, fun _ => 1,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j _ _
      refine ⟨⟨univ, mem_singleton_self _⟩, ?_, ?_⟩
      · simp
      · intro A hA B hB
        rw [mem_singleton] at hA hB ⊢
        rw [hA, hB, union_self]
    · intro i j _ _ _
      exact Subset.refl _
    · intro x
      exact ⟨le_rfl, le_rfl⟩
    · intro x j h1 h2
      dsimp only at h2
      omega
    · intro x j h1 h2
      dsimp only at h1
      omega
  | succ k hk ih =>
    obtain ⟨V, hV, hd, F, b, hgood, hmono, hb, hb0, hbk⟩ := ih
    obtain ⟨V', hV', hd', anc, G, hsurj, hG, hcl, hfreq⟩ :=
      extend_exists r hr (F k) (hgood k hk le_rfl)
    have himg : ∀ i, 1 ≤ i → i ≤ k → (F i).image (cl anc) ⊆ G := by
      intro i hi1 hik A' hA'
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
      exact hcl A (hmono i k hi1 hik le_rfl hA)
    refine ⟨V', hV', hd', fun j => if j ≤ k then (F j).image (cl anc) else G,
      fun y => match anc y with | some v => b v | none => k + 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        exact good_image_cl hsurj (hgood j hj1 hjk)
      · simp only [hjk, ↓reduceIte]
        exact hG
    · intro i j hi hij hj
      by_cases hjk : j ≤ k
      · simp only [hjk, hij.trans hjk, ↓reduceIte]
        exact image_subset_image (hmono i j hi hij hjk)
      · by_cases hik : i ≤ k
        · simp only [hik, hjk, ↓reduceIte]
          exact himg i hi hik
        · simp only [hik, hjk, ↓reduceIte]
          exact Subset.refl _
    · intro y
      rcases hy : anc y with _ | v
      · simp only [hy]
        omega
      · simp only [hy]
        have := hb v
        omega
    · intro y j hj1 hj2
      rcases hy : anc y with _ | v
      · simp only [hy] at hj2
        have hjk : j ≤ k := by omega
        simp only [hjk, ↓reduceIte]
        exact cnt_image_cl_none _ hy
      · simp only [hy] at hj2
        have hjk : j ≤ k := by have := hb v; omega
        simp only [hjk, ↓reduceIte]
        rw [cnt_image_cl_some hsurj _ hy]
        exact hb0 v j hj1 hj2
    · intro y j hj1 hj2
      rcases hy : anc y with _ | v
      · simp only [hy] at hj1
        omega
      · simp only [hy] at hj1
        by_cases hjk : j ≤ k
        · simp only [hjk, ↓reduceIte]
          rw [cnt_image_cl_some hsurj _ hy, card_image_cl hsurj]
          exact hbk v j hj1 hjk
        · simp only [hjk, ↓reduceIte]
          exact hfreq y (by simp [hy])

/-- A weight on subsets of $V$ is admissible if it is nonnegative, vanishes on $\emptyset$,
satisfies $w(A \cup B) \ge \min(w(A), w(B))$, and is not identically zero.
Source: Y. Wang, *The weighted union-set conjecture is false*, arXiv:2609.25101v1,
19 September 2026, (1.1), p. 1. -/
def Admissible {V : Type*} [DecidableEq V] (w : Finset V → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧ w ∅ = 0 ∧ (∀ A B, min (w A) (w B) ≤ w (A ∪ B)) ∧ ∃ A, w A ≠ 0

/-- The mixture weight of the families `F 1, …, F k`: each family `F j` contributes the uniform
probability weight `1 / |F j|` on its members. -/
private noncomputable def mixW {V : Type*} [DecidableEq V] (k : ℕ) (F : ℕ → Finset (Finset V))
    (A : Finset V) : ℝ :=
  ∑ j ∈ Icc 1 k, if A ∈ F j then 1 / ((F j).card : ℝ) else 0

/-- The mixture weight is nonnegative. -/
private theorem mixW_nonneg {V : Type*} [DecidableEq V] (k : ℕ) (F : ℕ → Finset (Finset V))
    (A : Finset V) : 0 ≤ mixW k F A := by
  unfold mixW
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- The mixture weight is a sum over the indices `j` with `A ∈ F j`. -/
private theorem mixW_eq_filter {V : Type*} [DecidableEq V] (k : ℕ) (F : ℕ → Finset (Finset V))
    (A : Finset V) :
    mixW k F A = ∑ j ∈ (Icc 1 k).filter (fun j => A ∈ F j), 1 / ((F j).card : ℝ) := by
  unfold mixW
  rw [Finset.sum_filter]

/-- The mixture weight vanishes on `∅` when no `F j` contains `∅`. -/
private theorem mixW_empty {V : Type*} [DecidableEq V] (k : ℕ) (F : ℕ → Finset (Finset V))
    (hg : ∀ j, 1 ≤ j → j ≤ k → Good (F j)) : mixW k F ∅ = 0 := by
  unfold mixW
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [mem_Icc] at hj
  rw [ite_eq_right (hg j hj.1 hj.2).empty_not_mem]

/-- The mixture weight is positive on some set. -/
private theorem mixW_pos {V : Type*} [DecidableEq V] (k : ℕ) (hk : 1 ≤ k)
    (F : ℕ → Finset (Finset V))
    (hg : ∀ j, 1 ≤ j → j ≤ k → Good (F j)) : ∃ A, mixW k F A ≠ 0 := by
  obtain ⟨A, hA⟩ := (hg k hk le_rfl).nonempty
  refine ⟨A, ne_of_gt ?_⟩
  rw [mixW_eq_filter]
  have hkmem : k ∈ (Icc 1 k).filter (fun j => A ∈ F j) := by
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hk, le_rfl⟩, hA⟩
  have hpos : (0 : ℝ) < ((F k).card : ℝ) := by
    exact_mod_cast (hg k hk le_rfl).nonempty.card_pos
  calc (0 : ℝ) < 1 / ((F k).card : ℝ) := by positivity
    _ ≤ _ := Finset.single_le_sum (f := fun j => 1 / ((F j).card : ℝ))
        (fun j _ => by positivity) hkmem

/-- The mixture weight of a nested family of union-closed families satisfies
`min (w A) (w B) ≤ w (A ∪ B)`. -/
private theorem mixW_min {V : Type*} [DecidableEq V] (k : ℕ) (F : ℕ → Finset (Finset V))
    (hg : ∀ j, 1 ≤ j → j ≤ k → Good (F j))
    (hn : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → F i ⊆ F j) (A B : Finset V) :
    min (mixW k F A) (mixW k F B) ≤ mixW k F (A ∪ B) := by
  have hsub : (Icc 1 k).filter (fun j => A ∈ F j) ⊆ (Icc 1 k).filter (fun j => B ∈ F j) ∨
      (Icc 1 k).filter (fun j => B ∈ F j) ⊆ (Icc 1 k).filter (fun j => A ∈ F j) := by
    by_contra hcon
    rw [not_or, Finset.not_subset, Finset.not_subset] at hcon
    obtain ⟨⟨j, hj, hjn⟩, ⟨i, hi, hin⟩⟩ := hcon
    simp only [mem_filter, mem_Icc] at hj hjn hi hin
    rcases le_total i j with h | h
    · exact hjn ⟨hj.1, hn i j hi.1.1 h hj.1.2 hi.2⟩
    · exact hin ⟨hi.1, hn j i hj.1.1 h hi.1.2 hj.2⟩
  have key : ∀ C D : Finset V, (Icc 1 k).filter (fun j => C ∈ F j) ⊆
      (Icc 1 k).filter (fun j => D ∈ F j) → mixW k F C ≤ mixW k F (C ∪ D) := by
    intro C D h
    rw [mixW_eq_filter, mixW_eq_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
    intro j hj
    have hj' := h hj
    simp only [mem_filter] at hj hj' ⊢
    exact ⟨hj.1, (hg j (mem_Icc.1 hj.1).1 (mem_Icc.1 hj.1).2).union_mem _ hj.2 _ hj'.2⟩
  rcases hsub with h | h
  · exact (min_le_left _ _).trans (key A B h)
  · rw [Finset.union_comm]
    exact (min_le_right _ _).trans (key B A h)

/-- The total mixture weight is `k`. -/
private theorem mixW_total {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (F : ℕ → Finset (Finset V)) (hg : ∀ j, 1 ≤ j → j ≤ k → Good (F j)) :
    ∑ A, mixW k F A = k := by
  unfold mixW
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ Icc 1 k,
      ∑ A : Finset V, (if A ∈ F j then 1 / ((F j).card : ℝ) else 0) = 1 := by
    intro j hj
    rw [mem_Icc] at hj
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < ((F j).card : ℝ) := by
      exact_mod_cast (hg j hj.1 hj.2).nonempty.card_pos
    field_simp
  rw [Finset.sum_congr rfl h1]
  simp

/-- The weight of the sets containing a point `x` is the sum of the proportions of each family
containing `x`. -/
private theorem mixW_star {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (F : ℕ → Finset (Finset V)) (x : V) :
    ∑ A ∈ univ.filter (fun A : Finset V => x ∈ A), mixW k F A =
      ∑ j ∈ Icc 1 k, (cnt (F j) x : ℝ) * (1 / ((F j).card : ℝ)) := by
  unfold mixW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : univ.filter (fun A : Finset V => x ∈ A) ∩ F j = (F j).filter (fun A => x ∈ A) := by
    ext A
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    tauto
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, h1]
  rfl

/-- The proportion bound: if `x` first appears in the family `F (b x)` and afterwards lies in at
most a `1 / r`-fraction of each family, then the weight of the sets containing `x` is at most
`1 + k / r`. -/
private theorem mixW_star_le {V : Type*} [DecidableEq V] (k r : ℕ) (hr : 0 < r)
    (F : ℕ → Finset (Finset V)) (b : V → ℕ) (hg : ∀ j, 1 ≤ j → j ≤ k → Good (F j))
    (hb : ∀ x, 1 ≤ b x ∧ b x ≤ k) (hzero : ∀ x j, 1 ≤ j → j < b x → cnt (F j) x = 0)
    (hbound : ∀ x j, b x < j → j ≤ k → r * cnt (F j) x ≤ (F j).card) (x : V) :
    ∑ j ∈ Icc 1 k, (cnt (F j) x : ℝ) * (1 / ((F j).card : ℝ)) ≤ 1 + (k : ℝ) / r := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hterm : ∀ j ∈ Icc 1 k, (cnt (F j) x : ℝ) * (1 / ((F j).card : ℝ)) ≤
      (if j = b x then (1 : ℝ) else 0) + 1 / (r : ℝ) := by
    intro j hj
    rw [mem_Icc] at hj
    have hpos : (0 : ℝ) < ((F j).card : ℝ) := by
      exact_mod_cast (hg j hj.1 hj.2).nonempty.card_pos
    rw [← div_eq_mul_one_div]
    rcases lt_trichotomy j (b x) with h | h | h
    · rw [hzero x j hj.1 h, ite_eq_right h.ne]
      simp only [Nat.cast_zero, zero_div, zero_add]
      positivity
    · rw [ite_eq_left h]
      have h2 : (cnt (F j) x : ℝ) ≤ ((F j).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have h3 : (cnt (F j) x : ℝ) / ((F j).card : ℝ) ≤ 1 := (div_le_one hpos).2 h2
      have h4 : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      linarith
    · rw [ite_eq_right h.ne', zero_add, div_le_div_iff₀ hpos hrpos]
      have h2 : (r : ℝ) * (cnt (F j) x : ℝ) ≤ ((F j).card : ℝ) := by
        exact_mod_cast hbound x j h hj.2
      linarith
  calc ∑ j ∈ Icc 1 k, (cnt (F j) x : ℝ) * (1 / ((F j).card : ℝ))
      ≤ ∑ j ∈ Icc 1 k, ((if j = b x then (1 : ℝ) else 0) + 1 / (r : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 + (k : ℝ) / r := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (mem_Icc.2 (hb x)),
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_one_div]

/-- **Admissible weights in which every element carries a small fraction** (Y. Wang, *The
weighted union-set conjecture is false*, arXiv:2609.25101v1, 19 September 2026, Theorem 1.3).
For every $\varepsilon > 0$ there are a finite set $V$ and an admissible weight $w$ on its subsets
such that every $x \in V$ has $\sum_{A \ni x} w(A) < \varepsilon \sum_{A \subseteq V} w(A)$. -/
theorem weighted_union_set_false (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℝ),
      Admissible w ∧ ∀ x : V, ∑ A ∈ univ.filter (fun A : Finset V => x ∈ A), w A <
        ε * ∑ A, w A := by
  obtain ⟨r, hr2, hrε⟩ : ∃ r : ℕ, 2 ≤ r ∧ 2 / ε < r := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    refine ⟨max 2 m, le_max_left _ _, lt_of_lt_of_le hm ?_⟩
    exact_mod_cast le_max_right _ _
  have hε2 : 2 < ε * r := by
    rwa [div_lt_iff₀ hε, mul_comm] at hrε
  obtain ⟨V, hFin, hDec, F, b, hgood, hnest, hb, hzero, hbound⟩ :=
    stage_exists r hr2 r (by omega)
  refine ⟨V, hFin, hDec, mixW r F,
    ⟨mixW_nonneg r F, mixW_empty r F hgood, mixW_min r F hgood hnest,
      mixW_pos r (by omega) F hgood⟩, fun x => ?_⟩
  rw [mixW_star, mixW_total r F hgood]
  have h1 := mixW_star_le r r (by omega) F b hgood hb hzero hbound x
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [div_self hrpos.ne'] at h1
  linarith

/-- **Frequency of an element under a weight.** For a weight $w$ on the subsets of a finite set $V$
and $x \in V$, the frequency of $x$ is
$p_x(w) = \bigl(\sum_{A \ni x} w(A)\bigr) / \sum_{A \subseteq V} w(A)$, the fraction of the total
weight on sets containing $x$. It is $0$ when the total weight is $0$, since $a / 0 = 0$.
Source: Y. Wang, *The weighted union-set conjecture is false*, arXiv:2609.25101v1,
19 September 2026, p. 1, the definition of $p_x(w)$ after (1.1). -/
noncomputable def freq {V : Type} [Fintype V] [DecidableEq V] (w : Finset V → ℝ) (x : V) : ℝ :=
  (∑ A ∈ univ.filter (fun A : Finset V => x ∈ A), w A) / ∑ A, w A

/-- The **weighted union-set conjecture** is the statement that there is a constant $c > 0$ such
that every admissible weight on the subsets of a finite ground set has some element carrying at
least a $c$ fraction of its total weight. The bound $1/2$ is Gowers's proposal.

This is Question 1.2 in Y. Wang, *The weighted union-set conjecture is false*
(arXiv:2609.25101v1, 19 September 2026). Gowers proposed the bound $1/2$ in
“Another weighted version”, *FUNC1 — strengthenings, variants, potential counterexamples*,
Gowers’s Weblog, 29 January 2016. -/
def WeightedUnionSetConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Finset V → ℝ),
    Admissible w → ∃ x : V, c ≤ freq w x

/-- **Refutation of the weighted union-set conjecture** (Y. Wang, *The weighted union-set conjecture
is false*, arXiv:2609.25101v1, 19 September 2026, Theorem 1.3). No positive fraction of the total
weight is attained by some element for every admissible weight on every finite ground set. -/
theorem weightedUnionSetConjecture_refuted : ¬ WeightedUnionSetConjecture := by
  rintro ⟨c, hc, h⟩
  obtain ⟨V, _, _, w, hw, hlt⟩ := weighted_union_set_false c hc
  obtain ⟨x, hx⟩ := h V w hw
  obtain ⟨hnn, -, -, A0, hA0⟩ := hw
  have htot : 0 < ∑ A, w A :=
    Finset.sum_pos' (fun A _ => hnn A)
      ⟨A0, Finset.mem_univ _, lt_of_le_of_ne (hnn A0) (Ne.symm hA0)⟩
  have h1 : c * ∑ A, w A ≤ ∑ A ∈ univ.filter (fun A : Finset V => x ∈ A), w A :=
    (le_div_iff₀ htot).1 hx
  exact absurd (hlt x) (not_lt.2 h1)

end MathlibExt.Combinatorics.WeightedUnionSet
