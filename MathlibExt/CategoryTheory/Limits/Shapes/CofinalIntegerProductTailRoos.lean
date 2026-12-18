/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.IntegerProductTailRoosVanishing
public import Mathlib.Data.Nat.Find
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Abel

/-!
# Product tails at monotone cofinal integer cutoffs

Let `A : ℤ → C` be a family in a preadditive category with countable products,
and let `c : ℕ → ℤ` be monotone and cofinal. The bonding maps include the
tail at `c (N + 1)` into the tail at `c N` by inserting zero coordinates.
The identity-minus-bonding-map difference on the product of these tails is
an isomorphism. At factor `s`, its inverse is the sum of coordinates from
`N` to the least cutoff strictly beyond `s`.

The construction allows repeated and sparse cutoffs. It is natural in
family morphisms and pointwise cutoff refinements. Cokernels give vanishing
of the raw `sequentialLimOne`, while kernels give a zero inverse limit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ N : ℕ, s < c N)

/-- The least cutoff strictly beyond an integer factor. -/
def cofinalIntegerTailBound (s : ℤ) : ℕ := Nat.find (hcofinal s)

local notation "B" s:arg => cofinalIntegerTailBound c hcofinal s

/-- The canonical bound lies strictly beyond the factor. -/
theorem cofinalIntegerTailBound_spec (s : ℤ) : s < c (B s) :=
  Nat.find_spec (hcofinal s)

/-- Any cutoff already beyond the factor bounds the canonical least one. -/
theorem cofinalIntegerTailBound_le (s : ℤ) (N : ℕ) (hs : s < c N) : B s ≤ N :=
  Nat.find_min' (hcofinal s) hs

include hc in
/-- A factor retained by a cutoff occurs before its canonical finite bound. -/
theorem cofinalIntegerTailIndex_lt_bound (s : ℤ) (N : ℕ) (hs : c N ≤ s) : N < B s := by
  by_contra hn
  have hN : B s ≤ N := by omega
  have hm := hc hN
  have hb := cofinalIntegerTailBound_spec c hcofinal s
  omega

/-- The cutoff sequence defines a tower with bonding maps that insert zero coordinates. -/
def cofinalIntegerProductTailTower : ℕᵒᵖ ⥤ C where
  obj i := integerProductTail A (c i.unop)
  map {i j} f := integerProductTailMap A (c j.unop) (c i.unop) (hc (leOfHom f.unop))
  map_id i := integerProductTailMap_self A (c i.unop)
  map_comp {i j k} f g := (integerProductTailMap_comp A (c k.unop) (c j.unop) (c i.unop)
    (hc (leOfHom g.unop)) (hc (leOfHom f.unop))).symm

local notation "T" => cofinalIntegerProductTailTower A c hc
local notation "P" => sequentialProduct T
local notation "π" N:arg => Pi.π (fun N : ℕ => T.obj (op N)) N
local notation "μ" N:arg s:arg => integerProductTailCoordinate A (c N) s
local notation "z" N:arg s:arg => π N ≫ μ N s
local notation "D" => sequentialDifference T

/-- The inverse row is a finite sum at each factor. -/
def cofinalIntegerProductTailInverseRow (N : ℕ) : P ⟶ T.obj (op N) :=
  Pi.lift (fun m => ∑ l ∈ Finset.range (B (c N + (m : ℤ))),
    if N ≤ l then z l (c N + (m : ℤ)) else 0)

/-- The product of the finite inverse rows. -/
def cofinalIntegerProductTailRoosInverse : P ⟶ P :=
  Pi.lift (cofinalIntegerProductTailInverseRow A c hc hcofinal)

local notation "U" N:arg => cofinalIntegerProductTailInverseRow A c hc hcofinal N
local notation "I" => cofinalIntegerProductTailRoosInverse A c hc hcofinal

/-- The inverse row has the canonical finite sum at every integer coordinate. -/
@[reassoc]
theorem cofinalIntegerProductTailInverseRow_coordinate (N : ℕ) (s : ℤ) :
    U N ≫ μ N s = ∑ l ∈ Finset.range (B s), if N ≤ l then z l s else 0 := by
  by_cases hs : s < c N
  · rw [integerProductTailCoordinate_below A (c N) s hs, comp_zero]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    have hB := cofinalIntegerTailBound_le c hcofinal s N hs
    have hl' := Finset.mem_range.mp hl
    simp only [if_neg (show ¬ N ≤ l from by omega)]
  · obtain ⟨m, rfl⟩ := Int.le.dest (le_of_not_gt hs)
    rw [integerProductTailCoordinate_nat, cofinalIntegerProductTailInverseRow, Pi.lift_comp_π]

/-- Each coordinate of the product inverse is the canonical finite sum. -/
@[reassoc]
theorem cofinalIntegerProductTailRoosInverse_coordinate (N : ℕ) (s : ℤ) :
    I ≫ π N ≫ μ N s = ∑ l ∈ Finset.range (B s), if N ≤ l then z l s else 0 := by
  rw [← Category.assoc, cofinalIntegerProductTailRoosInverse, Pi.lift_comp_π,
    cofinalIntegerProductTailInverseRow_coordinate]

/-- The difference subtracts the next product coordinate at every retained factor. -/
@[reassoc]
theorem cofinalIntegerProductTailDifference_coordinate (N : ℕ) (s : ℤ) :
    D ≫ π N ≫ μ N s = z N s - z (N + 1) s := by
  rw [← Category.assoc, sequentialDifference_π, Preadditive.sub_comp, Category.assoc]
  change z N s - π (N + 1) ≫ integerProductTailMap A (c N) (c (N + 1))
    (hc (Nat.le_succ N)) ≫ μ N s = _
  rw [integerProductTailMap_coordinate]

private lemma cofinalTailSum_head {V : Type*} [AddCommGroup V]
    (f : ℕ → V) (N B : ℕ) (hNB : N < B) :
    (∑ l ∈ Finset.range B, if N ≤ l then f l else 0) -
        (∑ l ∈ Finset.range B, if N + 1 ≤ l then f l else 0) = f N := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single N]
  · simp only [if_pos (le_refl N), if_neg (show ¬ N + 1 ≤ N from by omega), sub_zero]
  · intro l hl hne
    by_cases hNl : N ≤ l
    · have hN'l : N + 1 ≤ l := by omega
      simp only [if_pos hNl, if_pos hN'l, sub_self]
    · have hN'l : ¬ N + 1 ≤ l := by omega
      simp only [if_neg hNl, if_neg hN'l, sub_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr hNB))

private lemma cofinalTailSum_difference {V : Type*} [AddCommGroup V]
    (f : ℕ → V) (N B : ℕ) (hNB : N ≤ B) :
    (∑ l ∈ Finset.range B, if N ≤ l then f l - f (l + 1) else 0) = f N - f B := by
  induction B generalizing N with
  | zero =>
      have hN : N = 0 := by omega
      subst N
      simp
  | succ B ih =>
      by_cases hN : N ≤ B
      · rw [Finset.sum_range_succ, if_pos hN, ih N hN]
        abel
      · have hN' : N = B + 1 := by omega
        subst N
        have hz : (∑ l ∈ Finset.range B,
            if B + 1 ≤ l then f l - f (l + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hl' := Finset.mem_range.mp hl
          simp only [if_neg (show ¬ B + 1 ≤ l from by omega)]
        rw [Finset.sum_range_succ, hz, if_neg (show ¬ B + 1 ≤ B from by omega)]
        simp only [add_zero, sub_self]

/-- The inverse rows satisfy the identity-minus-bonding-map equation. -/
theorem cofinalIntegerProductTailInverseRow_transition (N : ℕ) :
    U N - U (N + 1) ≫
      integerProductTailMap A (c N) (c (N + 1)) (hc (Nat.le_succ N)) = π N := by
  apply integerProductTail_hom_ext
  intro s
  by_cases hs : s < c N
  · rw [integerProductTailCoordinate_below A (c N) s hs]
    simp only [comp_zero]
  · have hN := cofinalIntegerTailIndex_lt_bound c hc hcofinal s N (le_of_not_gt hs)
    rw [Preadditive.sub_comp, Category.assoc, integerProductTailMap_coordinate,
      cofinalIntegerProductTailInverseRow_coordinate,
      cofinalIntegerProductTailInverseRow_coordinate]
    exact cofinalTailSum_head (fun l => z l s) N (B s) hN

/-- The finite inverse followed by the difference is the identity. -/
theorem cofinalIntegerProductTailInverse_difference : I ≫ D = 𝟙 P := by
  apply Pi.hom_ext
  intro N
  simp only [cofinalIntegerProductTailRoosInverse, Category.assoc, sequentialDifference_π,
    Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
  exact cofinalIntegerProductTailInverseRow_transition A c hc hcofinal N

/-- The difference followed by the finite inverse is the identity. -/
theorem cofinalIntegerProductTailDifference_inverse : D ≫ I = 𝟙 P := by
  apply Pi.hom_ext
  intro N
  apply integerProductTail_hom_ext
  intro s
  by_cases hs : s < c N
  · rw [integerProductTailCoordinate_below A (c N) s hs]
    simp only [comp_zero]
  · have hN := cofinalIntegerTailIndex_lt_bound c hc hcofinal s N (le_of_not_gt hs)
    simp only [Category.assoc, Category.id_comp]
    rw [cofinalIntegerProductTailRoosInverse_coordinate, Preadditive.comp_sum]
    have hsum : (∑ l ∈ Finset.range (B s), D ≫ (if N ≤ l then z l s else 0)) =
        ∑ l ∈ Finset.range (B s), if N ≤ l then z l s - z (l + 1) s else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hNl : N ≤ l
      · simp only [if_pos hNl, cofinalIntegerProductTailDifference_coordinate]
      · simp only [if_neg hNl, comp_zero]
    rw [hsum]
    have hz : z (B s) s = 0 := by
      rw [integerProductTailCoordinate_below A (c (B s)) s
        (cofinalIntegerTailBound_spec c hcofinal s), comp_zero]
    simpa only [hz, sub_zero] using
      cofinalTailSum_difference (fun l => z l s) N (B s) (le_of_lt hN)

/-- The difference on the product of tails is an isomorphism. -/
def cofinalIntegerProductTailDifferenceIso : P ≅ P where
  hom := D
  inv := I
  hom_inv_id := cofinalIntegerProductTailDifference_inverse A c hc hcofinal
  inv_hom_id := cofinalIntegerProductTailInverse_difference A c hc hcofinal

variable {A} {E : ℤ → C} (α : ∀ s, A s ⟶ E s)

/-- A family morphism induces a morphism of cutoff towers. -/
def cofinalIntegerProductTailCoefficientMap : T ⟶ cofinalIntegerProductTailTower E c hc where
  app i := integerProductTailCoefficientMap α (c i.unop)
  naturality i j f :=
    (integerProductTailCoefficientMap_naturality α (c j.unop) (c i.unop)
      (hc (leOfHom f.unop))).symm

/-- The finite inverse is natural in family morphisms. -/
theorem cofinalIntegerProductTailInverse_coefficient_naturality :
    I ≫ sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α) =
      sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α) ≫
        cofinalIntegerProductTailRoosInverse E c hc hcofinal := by
  apply (cancel_mono (cofinalIntegerProductTailDifferenceIso E c hc hcofinal).hom).1
  rw [Category.assoc, sequentialDifference_naturality, ← Category.assoc,
    cofinalIntegerProductTailInverse_difference, Category.id_comp, Category.assoc,
    cofinalIntegerProductTailInverse_difference, Category.comp_id]

section Refinement

variable (d : ℕ → ℤ) (hd : Monotone d) (hdcofinal : ∀ s : ℤ, ∃ N : ℕ, s < d N)
    (hcd : ∀ N, c N ≤ d N)

/-- Pointwise cutoff refinements induce a morphism of towers by inserting zero coordinates. -/
def cofinalIntegerProductTailRefinementMap :
    cofinalIntegerProductTailTower A d hd ⟶ T where
  app i := integerProductTailMap A (c i.unop) (d i.unop) (hcd i.unop)
  naturality i j f := by
    have hij := leOfHom f.unop
    have h₁ := integerProductTailMap_comp A (c j.unop) (d j.unop) (d i.unop)
      (hcd j.unop) (hd hij)
    have h₂ := integerProductTailMap_comp A (c j.unop) (c i.unop) (d i.unop)
      (hc hij) (hcd i.unop)
    exact h₁.trans h₂.symm

/-- The finite inverse is natural under pointwise cofinal cutoff refinements. -/
theorem cofinalIntegerProductTailInverse_refinement_naturality :
    cofinalIntegerProductTailRoosInverse A d hd hdcofinal ≫
        sequentialProductMap (cofinalIntegerProductTailRefinementMap c hc d hd hcd) =
      sequentialProductMap (cofinalIntegerProductTailRefinementMap c hc d hd hcd) ≫ I := by
  apply (cancel_mono (cofinalIntegerProductTailDifferenceIso A c hc hcofinal).hom).1
  rw [Category.assoc, sequentialDifference_naturality, ← Category.assoc,
    cofinalIntegerProductTailInverse_difference, Category.id_comp, Category.assoc,
    cofinalIntegerProductTailInverse_difference, Category.comp_id]

end Refinement

variable (A)

/-- The cutoff tower has zero raw `sequentialLimOne` when cokernels exist. -/
theorem cofinalIntegerProductTailLimOne_isZero [HasCokernels C] : IsZero (sequentialLimOne T) := by
  change IsZero (cokernel D)
  haveI : IsIso D := by
    change IsIso (cofinalIntegerProductTailDifferenceIso A c hc hcofinal).hom
    infer_instance
  exact isZero_cokernel_of_epi D

/-- Kernels give the inverse limit of the cutoff tower. -/
theorem cofinalIntegerProductTailTower_hasLimit [HasKernels C] : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

/-- The inverse limit of the cutoff tower is zero. -/
theorem cofinalIntegerProductTailLimit_isZero [HasKernels C] :
    letI : HasLimit T := cofinalIntegerProductTailTower_hasLimit A c hc
    IsZero (limit T) := by
  letI : HasLimit T := cofinalIntegerProductTailTower_hasLimit A c hc
  haveI : IsIso D := by
    change IsIso (cofinalIntegerProductTailDifferenceIso A c hc hcofinal).hom
    infer_instance
  have hz : IsZero (kernel D) := isZero_kernel_of_mono D
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (sequentialLimitKernelIso T).hom).1
  simp only [Category.id_comp, zero_comp]
  exact hz.eq_of_tgt _ _

end CategoryTheory.Limits
