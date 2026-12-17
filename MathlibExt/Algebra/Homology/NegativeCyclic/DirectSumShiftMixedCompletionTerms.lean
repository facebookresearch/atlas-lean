/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletionClass
public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleModel
meta import Lean.Elab.Tactic.Omega

/-!
# Actual degree charts of the original graded mixed shift completion

Let $V=\mathbb N\to_0k$. For the actual graded mixed complex with
lower term in degree $-2w-1$ and upper term in degree $-2w$, the
negative-cyclic product at weight zero has nonzero terms only in degrees
$-1$ and $0$. The lower product has all original columns; the upper
product has a zero column at weight zero and the original positive-weight
columns thereafter.

The explicit degree chart retains lower coordinate $i$ and sends upper
coordinate $i+1$ to coordinate $i$. Its inverse inserts the actual zero
upper term at column zero. These are native isomorphisms of the actual
product terms, with no supplied model-comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Original weighted support criterion at starting weight zero.**

Column $i$ in total degree $n$ is supported precisely when $n=-1$, or
when $n=0$ and $i>0$. This computes the original weight and degree
labels, including the zero upper column at $i=0$.

Source: derived here. -/
theorem directSumShiftMixed_weighted_support (n : ℤ) (i : ℕ) :
    directSumShiftWeightSupported (i : ℤ) (n - 2 * (i : ℤ)) ↔
      n = -1 ∨ (n = 0 ∧ 0 < i) := by
  unfold directSumShiftWeightSupported
  constructor
  · rintro (⟨hi, hn⟩ | ⟨hi, hn⟩)
    · left; omega
    · right; constructor <;> omega
  · rintro (rfl | ⟨rfl, hi⟩)
    · left; constructor <;> omega
    · right; constructor <;> omega

/-- **Underlying coefficient of an unsupported original product column.**

If total degree $n$ is neither $-1$ nor a supported upper degree, the
actual weight term at column $i$ has underlying vector zero.

Source: derived here. -/
theorem directSumShiftMixed_coefficient_zero (n : ℤ) (i : ℕ)
    (h : ¬ (n = -1 ∨ (n = 0 ∧ 0 < i)))
    (x : directSumShiftWeightSubmodule k (i : ℤ) (n - 2 * (i : ℤ))) :
    (x : ℕ →₀ k) = 0 := by
  apply directSumShiftWeightTerm_val_zero k
  exact (directSumShiftMixed_weighted_support n i).not.mpr h

/-- **Actual original-product term chart to the literal completion degree.**

In total degree $-1$, the chart reads every original lower column.
In degree zero, it reads upper column $i+1$ as completed coordinate $i$.
In all other degrees both completed factors are zero.

Source: derived here. -/
def directSumShiftMixedCompletionTermLinear (n : ℤ) :
    Coefficients (directSumShiftGradedMixed k) 0 n →ₗ[k]
      directSumShiftCompletionDegree k n where
  toFun x := ⟨(fun i => if n = -1 then (x i).val else 0,
      fun i => if n = 0 then (x (i + 1)).val else 0), by
    constructor
    · by_cases h : n = -1
      · exact Or.inl h
      · exact Or.inr (by funext i; simp only [if_neg h]; rfl)
    · by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (by funext i; simp only [if_neg h]; rfl)⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> split_ifs <;> rfl
  map_smul' a x := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> split_ifs <;> rfl

/-- **Inverse actual term chart with the original zero upper column.**

The inverse puts lower coordinate $i$ in original column $i$ at degree
$-1$. At degree zero it inserts zero in column zero and puts completed
coordinate $i$ in original upper column $i+1$. Every other term is zero.

Source: derived here. -/
def directSumShiftCompletionMixedTermLinear (n : ℤ) :
    directSumShiftCompletionDegree k n →ₗ[k]
      Coefficients (directSumShiftGradedMixed k) 0 n where
  toFun z i := ⟨if n = -1 then z.val.1 i else
      if n = 0 then if hi : i = 0 then 0 else z.val.2 (i - 1) else 0, by
    apply (directSumShiftWeight_mem k (i : ℤ) (n - 2 * (i : ℤ)) _).2
    by_cases hn : n = -1
    · left
      exact (directSumShiftMixed_weighted_support n i).2 (Or.inl hn)
    · by_cases hz : n = 0
      · by_cases hi : i = 0
        · right; simp only [if_neg hn, if_pos hz, if_pos hi]
        · left
          exact (directSumShiftMixed_weighted_support n i).2
            (Or.inr ⟨hz, Nat.pos_of_ne_zero hi⟩)
      · right; simp only [if_neg hn, if_neg hz]⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    split_ifs <;> rfl
  map_smul' a x := by
    funext i
    apply Subtype.ext
    split_ifs <;> rfl

/-- **Original product inverse law for the actual term charts.**

Reading the original product and reinserting its supported coordinates
returns the same original vector in every column. The upper column zero
is already an actual zero term.

Source: derived here. -/
theorem directSumShiftMixedCompletionTermLinear_left (n : ℤ)
    (x : Coefficients (directSumShiftGradedMixed k) 0 n) :
    directSumShiftCompletionMixedTermLinear k n
      (directSumShiftMixedCompletionTermLinear k n x) = x := by
  funext i
  apply Subtype.ext
  by_cases hn : n = -1
  · simp [directSumShiftCompletionMixedTermLinear,
      directSumShiftMixedCompletionTermLinear, hn]
  · by_cases hz : n = 0
    · by_cases hi : i = 0
      · subst i
        have hx := directSumShiftMixed_coefficient_zero k n 0 (by omega) (x 0)
        simp [directSumShiftCompletionMixedTermLinear,
          directSumShiftMixedCompletionTermLinear, hn, hz, hx]
      · have hi' : i - 1 + 1 = i := by omega
        simp [directSumShiftCompletionMixedTermLinear,
          directSumShiftMixedCompletionTermLinear, hn, hz, hi, hi']
    · have hx := directSumShiftMixed_coefficient_zero k n i (by omega) (x i)
      simp [directSumShiftCompletionMixedTermLinear,
        directSumShiftMixedCompletionTermLinear, hn, hz, hx]

/-- **Literal completion inverse law for the actual term charts.**

Inserting the completion coordinates into the original weighted product
and reading them back returns the same supported degree vector.
Unsupported factors are zero by their actual degree-submodule membership.

Source: derived here. -/
theorem directSumShiftMixedCompletionTermLinear_right (n : ℤ)
    (z : directSumShiftCompletionDegree k n) :
    directSumShiftMixedCompletionTermLinear k n
      (directSumShiftCompletionMixedTermLinear k n z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    by_cases hn : n = -1
    · simp [directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionMixedTermLinear, hn]
    · have hz : z.val.1 = 0 := z.property.1.resolve_left hn
      simp [directSumShiftMixedCompletionTermLinear, hn, hz]
  · funext i
    by_cases hn : n = 0
    · have hm : n ≠ -1 := by omega
      simp [directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionMixedTermLinear, hn, hm]
    · have hz : z.val.2 = 0 := z.property.2.resolve_left hn
      simp [directSumShiftMixedCompletionTermLinear, hn, hz]

/-- **Actual native degree isomorphism between original mixed product and completion.**

The original product term and literal completion degree are isomorphic
through the two explicit inverse linear maps. Lower column indices are
unchanged, and the upper chart inserts or removes only the actual zero
column at weight zero.

Source: derived here. -/
def directSumShiftMixedCompletionTermIso (n : ℤ) :
    term (directSumShiftGradedMixed k) 0 n ≅
      ModuleCat.of k (directSumShiftCompletionDegree k n) where
  hom := ModuleCat.ofHom (directSumShiftMixedCompletionTermLinear k n)
  inv := ModuleCat.ofHom (directSumShiftCompletionMixedTermLinear k n)
  hom_inv_id := by ext x; exact directSumShiftMixedCompletionTermLinear_left k n x
  inv_hom_id := by ext z; exact directSumShiftMixedCompletionTermLinear_right k n z

end CochainComplex.NegativeCyclic
