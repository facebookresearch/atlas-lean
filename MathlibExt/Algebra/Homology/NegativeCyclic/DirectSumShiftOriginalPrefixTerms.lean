/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftMixedCompletionDifferential
public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixTower
meta import Lean.Elab.Tactic.Omega

/-!
# Actual original finite-prefix degree charts of the mixed shift

The original prefix of length $N+1$ retains columns $0,\ldots,N$.
For the direct-sum shift mixed weights its lower term is $V^{N+1}$;
its upper term has a zero column at weight zero and $V^N$ in positive
weights. The actual degree chart therefore identifies this prefix with
the literal length-$N$ two-term window, without changing any lower
coordinate or positive-weight upper coordinate.

The prefix of length zero has no columns and is treated as an actual
zero complex. This separates the empty original stage from the window
with one lower column and empty upper term.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual original finite weighted coefficient family.**

At original prefix length $N+1$, the finite coefficient family is
$\prod_{i=0}^{N}K_i^{n-2i}$, with the original weight and degree labels.

Source: derived here. -/
abbrev directSumShiftOriginalPrefixCoefficients (N : ℕ) (n : ℤ) :=
  (i : Fin (N + 1)) →
    directSumShiftWeightSubmodule k (i.val : ℤ) (n - 2 * (i.val : ℤ))

/-- **Actual finite-prefix coefficient chart to the literal window degree.**

The lower factor reads original column $i$ for $i\le N$.
The upper factor reads original positive column $i+1$ for $i<N$.
Unsupported factors vanish by the actual total-degree condition.

Source: derived here. -/
def directSumShiftOriginalPrefixTermLinear (N : ℕ) (n : ℤ) :
    directSumShiftOriginalPrefixCoefficients k N n →ₗ[k]
      directSumShiftWindowDegree k N n where
  toFun x := ⟨(fun i => if n = -1 then (x i).val else 0,
      fun i => if n = 0 then (x i.succ).val else 0), by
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

/-- **Inverse actual finite-prefix chart with the original upper zero column.**

The inverse retains every original lower coordinate. At total degree
zero it inserts the actual zero first upper column and sends finite upper
coordinate $i$ to original positive column $i+1$.

Source: derived here. -/
def directSumShiftWindowOriginalPrefixTermLinear (N : ℕ) (n : ℤ) :
    directSumShiftWindowDegree k N n →ₗ[k]
      directSumShiftOriginalPrefixCoefficients k N n where
  toFun z i := ⟨if n = -1 then z.val.1 i else
      if n = 0 then if hi : i.val = 0 then 0 else
        z.val.2 ⟨i.val - 1, by omega⟩ else 0, by
    apply (directSumShiftWeight_mem k (i.val : ℤ) (n - 2 * (i.val : ℤ)) _).2
    by_cases hn : n = -1
    · left
      exact (directSumShiftMixed_weighted_support n i.val).2 (Or.inl hn)
    · by_cases hz : n = 0
      · by_cases hi : i.val = 0
        · right; simp only [if_neg hn, if_pos hz, if_pos hi]
        · left
          exact (directSumShiftMixed_weighted_support n i.val).2
            (Or.inr ⟨hz, by omega⟩)
      · right; simp only [if_neg hn, if_neg hz]⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    split_ifs <;> rfl
  map_smul' a x := by
    funext i
    apply Subtype.ext
    split_ifs <;> rfl

/-- **Original finite-prefix inverse law of the actual term charts.**

Reading the finite prefix and reinserting its supported coordinates
returns the same actual finite coefficient vector in every original column.

Source: derived here. -/
theorem directSumShiftOriginalPrefixTermLinear_left (N : ℕ) (n : ℤ)
    (x : directSumShiftOriginalPrefixCoefficients k N n) :
    directSumShiftWindowOriginalPrefixTermLinear k N n
      (directSumShiftOriginalPrefixTermLinear k N n x) = x := by
  funext i
  apply Subtype.ext
  by_cases hn : n = -1
  · simp [directSumShiftWindowOriginalPrefixTermLinear,
      directSumShiftOriginalPrefixTermLinear, hn]
  · by_cases hz : n = 0
    · by_cases hi : i.val = 0
      · have hx := directSumShiftMixed_coefficient_zero k n i.val (by omega) (x i)
        simp [directSumShiftWindowOriginalPrefixTermLinear,
          directSumShiftOriginalPrefixTermLinear, hn, hz, hi, hx]
      · have hi' : (⟨i.val - 1, by omega⟩ : Fin N).succ = i := by
          apply Fin.ext
          omega
        simp [directSumShiftWindowOriginalPrefixTermLinear,
          directSumShiftOriginalPrefixTermLinear, hn, hz, hi, hi']
    · have hx := directSumShiftMixed_coefficient_zero k n i.val (by omega) (x i)
      simp [directSumShiftWindowOriginalPrefixTermLinear,
        directSumShiftOriginalPrefixTermLinear, hn, hz, hx]

/-- **Literal finite-window inverse law of the actual term charts.**

Inserting a supported finite-window vector into the original finite
weighted product and reading it back returns the same native degree
vector. Unsupported factors are zero by submodule membership.

Source: derived here. -/
theorem directSumShiftOriginalPrefixTermLinear_right (N : ℕ) (n : ℤ)
    (z : directSumShiftWindowDegree k N n) :
    directSumShiftOriginalPrefixTermLinear k N n
      (directSumShiftWindowOriginalPrefixTermLinear k N n z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    by_cases hn : n = -1
    · simp [directSumShiftOriginalPrefixTermLinear,
        directSumShiftWindowOriginalPrefixTermLinear, hn]
    · have hz : z.val.1 = 0 := z.property.1.resolve_left hn
      simp [directSumShiftOriginalPrefixTermLinear, hn, hz]
  · funext i
    by_cases hn : n = 0
    · have hm : n ≠ -1 := by omega
      simp [directSumShiftOriginalPrefixTermLinear,
        directSumShiftWindowOriginalPrefixTermLinear, hn, hm]
    · have hz : z.val.2 = 0 := z.property.2.resolve_left hn
      simp [directSumShiftOriginalPrefixTermLinear, hn, hz]

/-- **Actual native finite coefficient-term isomorphism.**

The original finite weighted coefficient module is isomorphic to the
literal finite-window degree through the two explicit inverse maps.
The original prefix length is $N+1$, and the literal window length is $N$.

Source: derived here. -/
def directSumShiftOriginalPrefixCoefficientIso (N : ℕ) (n : ℤ) :
    ModuleCat.of k (directSumShiftOriginalPrefixCoefficients k N n) ≅
      ModuleCat.of k (directSumShiftWindowDegree k N n) where
  hom := ModuleCat.ofHom (directSumShiftOriginalPrefixTermLinear k N n)
  inv := ModuleCat.ofHom (directSumShiftWindowOriginalPrefixTermLinear k N n)
  hom_inv_id := by ext x; exact directSumShiftOriginalPrefixTermLinear_left k N n x
  inv_hom_id := by ext z; exact directSumShiftOriginalPrefixTermLinear_right k N n z

/-- **Actual original prefix complex of a fixed column length.**

The complex $P_L$ is the published original negative-cyclic prefix of
length $L$, constructed from the same actual graded mixed weights and
original finite-prefix quotient maps.

Source: derived here. -/
def directSumShiftOriginalPrefix (L : ℕ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  (negativePrefixFunctor (directSumShiftWeightComplex k) (directSumShiftWeightEpsilon k) 0
    (directSumShiftWeightEpsilon_closed k) (directSumShiftWeightEpsilon_square k)).obj (op L)

/-- **Actual native degree chart of the original finite-prefix complex.**

For original prefix length $N+1$, its native categorical finite product
is identified with the finite coefficient family and then with the
literal length-$N$ window degree. The chart uses the original finite
product in every total degree.

Source: derived here. -/
def directSumShiftOriginalPrefixTermIso (N : ℕ) (n : ℤ) :
    (directSumShiftOriginalPrefix k (N + 1)).X n ≅
      (directSumShiftWindowComplex k N).X n :=
  ModuleCat.piIsoPi
    (fun i : Fin (N + 1) => (directSumShiftWeightComplex k (i.val : ℤ)).X
      (n - 2 * (i.val : ℤ))) ≪≫ directSumShiftOriginalPrefixCoefficientIso k N n

end CochainComplex.NegativeCyclic
