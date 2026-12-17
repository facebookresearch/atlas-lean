/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientArrowDiagram
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegreeProperties

/-!
# Nonzero scalar coefficient maps over the six-element ring

On the category of modules over \(R=\mathbb Z/6\), multiplication by two and
multiplication by three are nonzero natural endomorphisms of the identity
coefficient functor. Their two composites vanish because \(2\cdot3=0\) in \(R\).
On the rank-one free module \(R\), neither scalar map is a monomorphism or an
epimorphism; the other nonzero scalar map supplies the cancellation witness.

For either scalar choice, use that coefficient transformation in degree zero
and identity transformations in positive degrees. The complete natural Arrow
diagram has monomorphism-failure and epimorphism-failure support \(\{0\}\).
Every natural number is an upper bound, and exact failure degree is zero.
The witnesses are nonzero coefficient maps on an actual free module.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

namespace MathlibExtTest.ScalarSixFailureProfiles

/-- The coefficient ring is \(R=\mathbb Z/6\).

Source: derived here. -/
abbrev R := ZMod 6

/-- The source and target category consists of modules over \(\mathbb Z/6\)
whose carriers lie in the smallest universe.

Source: derived here. -/
abbrev C := ModuleCat.{0} R

/-- The coefficient functor is the identity on \(R\)-modules.

Source: derived here. -/
abbrev U : C ⥤ C := 𝟭 C

/-- The first natural coefficient map is multiplication by two.

Source: derived here. -/
abbrev σ₂ : U ⟶ U := (2 : ℕ) • 𝟙 U

/-- The second natural coefficient map is multiplication by three.

Source: derived here. -/
abbrev σ₃ : U ⟶ U := (3 : ℕ) • 𝟙 U

/-- The witness object is the rank-one free module \(R\) over itself.

Source: derived here. -/
abbrev rankOne : C := ModuleCat.of R R

/-- Choose multiplication by three for the false Boolean value and by two
for the true value, retaining both nonzero scalar cases.

Source: derived here. -/
abbrev scalar (b : Bool) : U ⟶ U := if b then σ₂ else σ₃

/-- The chosen scalar is the degree-zero coefficient map; every positive
degree uses the identity transformation on the same coefficient functor.

Source: derived here. -/
abbrev coefficients (b : Bool) (n : ℕ) : U ⟶ U :=
  if n = 0 then scalar b else 𝟙 U

private theorem scalar_two_rank_one_ne_zero : σ₂.app rankOne ≠ 0 := by
  intro h
  have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) h
  change (2 : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (2 : R) ≠ 0) hx

private theorem scalar_three_rank_one_ne_zero : σ₃.app rankOne ≠ 0 := by
  intro h
  have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) h
  change (3 : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (3 : R) ≠ 0) hx

/-- **Both natural coefficient maps are nonzero.** Multiplication by two and
by three give nonzero natural endomorphisms of the identity on \(R\)-modules.
The rank-one free module and its element one witness both assertions.

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\).

Source: derived here. -/
theorem scalar_maps_ne_zero : σ₂ ≠ 0 ∧ σ₃ ≠ 0 := by
  constructor
  · intro h
    have hx := NatTrans.congr_app h rankOne
    change σ₂.app rankOne = 0 at hx
    exact scalar_two_rank_one_ne_zero hx
  · intro h
    have hx := NatTrans.congr_app h rankOne
    change σ₃.app rankOne = 0 at hx
    exact scalar_three_rank_one_ne_zero hx

/-- **Both compositions vanish.** The two natural scalar transformations
satisfy \(\sigma_2\sigma_3=0\) and \(\sigma_3\sigma_2=0\) on every \(R\)-module.
Thus the zero composites retain two nonzero factors.

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\). The coefficient
functor is the identity, so the maps are the original scalar actions.

Source: derived here. -/
theorem scalar_maps_comp_zero : σ₂ ≫ σ₃ = 0 ∧ σ₃ ≫ σ₂ = 0 := by
  constructor
  · apply NatTrans.ext'
    funext M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : ℕ) • ((2 : ℕ) • (x : M)) = 0
    simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
      show (3 : R) * (2 : R) = 0 by decide, zero_smul]
  · apply NatTrans.ext'
    funext M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • ((3 : ℕ) • (x : M)) = 0
    simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
      show (2 : R) * (3 : R) = 0 by decide, zero_smul]

/-- **Both scalar choices fail injectivity and surjectivity on a free module.**
The selected scalar component on the rank-one free module is neither a
monomorphism nor an epimorphism. For scalar two the other factor is scalar
three, and for scalar three it is scalar two; that factor is nonzero.

**Hypotheses.** \(R=\mathbb Z/6\), and the Boolean selects exactly the two
displayed scalar maps. All four failures use their original compositions.

Source: derived here. -/
theorem scalar_rank_one_failures (b : Bool) :
    ¬ Mono ((scalar b).app rankOne) ∧ ¬ Epi ((scalar b).app rankOne) := by
  have h23 := NatTrans.congr_app (scalar_maps_comp_zero).1 rankOne
  have h32 := NatTrans.congr_app (scalar_maps_comp_zero).2 rankOne
  change σ₂.app rankOne ≫ σ₃.app rankOne = 0 at h23
  change σ₃.app rankOne ≫ σ₂.app rankOne = 0 at h32
  cases b
  · change ¬ Mono (σ₃.app rankOne) ∧ ¬ Epi (σ₃.app rankOne)
    constructor
    · intro h
      letI : Mono (σ₃.app rankOne) := h
      apply scalar_two_rank_one_ne_zero
      apply (cancel_mono (σ₃.app rankOne)).mp
      rw [h23, zero_comp]
    · intro h
      letI : Epi (σ₃.app rankOne) := h
      apply scalar_two_rank_one_ne_zero
      apply (cancel_epi (σ₃.app rankOne)).mp
      rw [h32, comp_zero]
  · change ¬ Mono (σ₂.app rankOne) ∧ ¬ Epi (σ₂.app rankOne)
    constructor
    · intro h
      letI : Mono (σ₂.app rankOne) := h
      apply scalar_three_rank_one_ne_zero
      apply (cancel_mono (σ₂.app rankOne)).mp
      rw [h32, zero_comp]
    · intro h
      letI : Epi (σ₂.app rankOne) := h
      apply scalar_three_rank_one_ne_zero
      apply (cancel_epi (σ₂.app rankOne)).mp
      rw [h23, comp_zero]

/-- **Monomorphism failure support.** For either nonzero scalar choice, the
natural coefficient Arrow family has monomorphism-failure support \(\{0\}\).
The rank-one free module supplies the degree-zero witness; every positive
degree uses identity components on every module.

**Hypotheses.** The coefficients are modules over \(R=\mathbb Z/6\), and the
Boolean retains the scalar-two and scalar-three cases.

Source: derived here. -/
theorem failure_support_mono (b : Bool) :
    arrowFailureSupport (MorphismProperty.monomorphisms C)
      (fun n => (coefficients b n).coefficientArrowDiagram) = {0} := by
  apply Set.ext
  intro n
  change (∃ M : C, ¬ Mono ((coefficients b n).app M)) ↔ n = 0
  constructor
  · rintro ⟨M, hM⟩
    by_contra hn
    simp only [coefficients, if_neg hn] at hM
    change ¬ Mono (𝟙 M) at hM
    exact hM inferInstance
  · intro hn
    subst n
    refine ⟨rankOne, ?_⟩
    simpa only [coefficients, if_pos rfl] using (scalar_rank_one_failures b).1

/-- **Epimorphism failure support.** The same complete coefficient Arrow
family has epimorphism-failure support \(\{0\}\) for both nonzero scalar choices.
The degree-zero witness and all positive identity components are retained.

**Hypotheses.** The coefficients are modules over \(R=\mathbb Z/6\), with
scalar two or scalar three in degree zero as specified by the Boolean.

Source: derived here. -/
theorem failure_support_epi (b : Bool) :
    arrowFailureSupport (MorphismProperty.epimorphisms C)
      (fun n => (coefficients b n).coefficientArrowDiagram) = {0} := by
  apply Set.ext
  intro n
  change (∃ M : C, ¬ Epi ((coefficients b n).app M)) ↔ n = 0
  constructor
  · rintro ⟨M, hM⟩
    by_contra hn
    simp only [coefficients, if_neg hn] at hM
    change ¬ Epi (𝟙 M) at hM
    exact hM inferInstance
  · intro hn
    subst n
    refine ⟨rankOne, ?_⟩
    simpa only [coefficients, if_pos rfl] using (scalar_rank_one_failures b).2

/-- **Both failure profiles have exact degree zero.** Every \(d\in\mathbb N\)
is an upper bound for monomorphism and epimorphism failures, and exact failure
degree \(d\) occurs precisely when \(d=0\). The boundary witness is nonzero.

**Hypotheses.** The Boolean selects scalar two or scalar three over \(R=\mathbb Z/6\)
in degree zero; all positive coefficients are identity transformations.

Source: derived here. -/
theorem failure_degree_profile (b : Bool) (d : ℕ) :
    (ArrowFailure.HoldsAbove (MorphismProperty.monomorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) d ∧
      ArrowFailure.HoldsAbove (MorphismProperty.epimorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) d) ∧
    (ArrowFailure.HasDimension (MorphismProperty.monomorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) d ↔ d = 0) ∧
    (ArrowFailure.HasDimension (MorphismProperty.epimorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) d ↔ d = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro n hn M
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) hn)
    change Mono ((coefficients b n).app M)
    simp only [coefficients, if_neg hn0]
    change Mono (𝟙 M)
    infer_instance
  · intro n hn M
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) hn)
    change Epi ((coefficients b n).app M)
    simp only [coefficients, if_neg hn0]
    change Epi (𝟙 M)
    infer_instance
  · exact ArrowFailure.hasDimension_iff_of_support_eq_singleton
      (MorphismProperty.monomorphisms C)
      (fun n => (coefficients b n).coefficientArrowDiagram) 0 d (failure_support_mono b)
  · exact ArrowFailure.hasDimension_iff_of_support_eq_singleton
      (MorphismProperty.epimorphisms C)
      (fun n => (coefficients b n).coefficientArrowDiagram) 0 d (failure_support_epi b)

end MathlibExtTest.ScalarSixFailureProfiles
