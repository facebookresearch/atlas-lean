/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupCharacterCohomology
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupCoefficientExactness

/-!
# **Exact coefficient sequences and original degree-zero dimensions**

Let \(0\to A\to B\to C\to0\) be an actual short exact sequence of finite-dimensional
representations over a field, with finite \(G\) and invertible group order. Averaging
gives short exactness of the original invariants sequence. Native rank-nullity then
gives \(\dim_k H^0(G,B)=\dim_k H^0(G,A)+\dim_k H^0(G,C)\).
The three original character averages satisfy the image of this equality in \(k\);
their values are the field-valued casts of these natural finite ranks.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits Module
open scoped BigOperators

namespace groupCohomology

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  [Invertible (Fintype.card G : k)]

/-- **Invariant dimensions add in actual coefficient short exact sequences.**
For finite-dimensional \(0\to A\to B\to C\to0\),
\(\dim_k B^G=\dim_k A^G+\dim_k C^G\), using the original invariant coefficient maps.

Source: derived here. -/
theorem finrank_invariants_shortExact (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₂]
    [FiniteDimensional k S.X₃] :
    finrank k S.X₂.ρ.invariants =
      finrank k S.X₁.ρ.invariants + finrank k S.X₃.ρ.invariants := by
  let T := S.map (Rep.invariantsFunctor k G)
  have hT : T.ShortExact := invariants_shortExact S hS
  have hker : LinearMap.ker T.f.hom = ⊥ := LinearMap.ker_eq_bot.mpr
    ((ModuleCat.mono_iff_injective T.f).1 hT.mono_f)
  have hrange : LinearMap.range T.g.hom = ⊤ := LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective T.g).1 hT.epi_g)
  have hex : LinearMap.range T.f.hom = LinearMap.ker T.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker T).1 hT.exact
  have hf := LinearMap.finrank_range_add_finrank_ker T.f.hom
  rw [hker, Submodule.finrank_bot, Nat.add_zero] at hf
  have hg := LinearMap.finrank_range_add_finrank_ker T.g.hom
  rw [← hex, hrange, Submodule.finrank_top, hf] at hg
  change finrank k T.X₂ = finrank k T.X₁ + finrank k T.X₃
  exact hg.symm.trans (Nat.add_comm _ _)

/-- **The original degree-zero cohomology dimension is additive in coefficients.**
For the same finite-dimensional short exact sequence,
\(\dim_k H^0(G,B)=\dim_k H^0(G,A)+\dim_k H^0(G,C)\).

Source: derived here. -/
theorem finrank_H0_shortExact (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₂]
    [FiniteDimensional k S.X₃] :
    finrank k (groupCohomology S.X₂ 0) =
      finrank k (groupCohomology S.X₁ 0) + finrank k (groupCohomology S.X₃ 0) := by
  rw [finrank_H0_eq_invariants, finrank_H0_eq_invariants, finrank_H0_eq_invariants]
  exact finrank_invariants_shortExact S hS

/-- **Character averages add along actual coefficient short exact sequences.**
Writing \(a_X=|G|^{-1}\sum_g\chi_X(g)\in k\), the original representations satisfy
\(a_B=a_A+a_C\); this is the image in \(k\) of the finite-rank
equality for their actual \(H^0\) objects.

Source: derived here. -/
theorem character_average_shortExact (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₂]
    [FiniteDimensional k S.X₃] :
    (Nat.card G : k)⁻¹ * ∑ g : G, S.X₂.ρ.character g =
      (Nat.card G : k)⁻¹ * ∑ g : G, S.X₁.ρ.character g +
        (Nat.card G : k)⁻¹ * ∑ g : G, S.X₃.ρ.character g := by
  letI : Invertible (Nat.card G : k) := by
    simpa only [Fintype.card_eq_nat_card] using
      (inferInstance : Invertible (Fintype.card G : k))
  rw [card_inv_mul_sum_character_eq_finrank_H0, card_inv_mul_sum_character_eq_finrank_H0,
    card_inv_mul_sum_character_eq_finrank_H0]
  simpa only [Nat.cast_add] using
    congrArg (fun n : ℕ => (n : k)) (finrank_H0_shortExact S hS)

end groupCohomology
