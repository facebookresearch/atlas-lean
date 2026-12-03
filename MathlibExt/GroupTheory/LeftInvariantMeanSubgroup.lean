/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Invariant means on subgroups

A set of representatives `T` for the right cosets of `H` gives a decomposition `g = h * r`,
with `h ∈ H` and `r ∈ T`. Mathlib's `Subgroup.IsComplement.equiv` supplies these coordinates,
and the subgroup coordinate is equivariant under left multiplication by `H`. Precomposition
with that coordinate pulls bounded real functions back from the discrete copy of `H` to that
of `G`. An invariant mean on `G` therefore gives one on `H`, without normality or finite index.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
  Proposition 2.1.16(1), p. 74. We use the left-translation convention of `LeftInvariantMean`.
-/

@[expose] public section

open BoundedContinuousFunction WithTopology

namespace MetaMathlibExt

variable {G : Type*} [Group G]

namespace LeftInvariantMean

/-- **The mean induced on a subgroup by right-coset representatives.** If `T` is a set of
representatives of the right cosets of `H`, pull a bounded real function `f` on `H` back
along the subgroup coordinate of `g = h * r`. The pullback has value `f(h)` at `h * r`
for each `h ∈ H` and `r ∈ T`. In particular, it restricts to `f` on `H` if `1 ∈ T`.
Applying the ambient mean to the pullback gives a left-invariant mean on `H`. -/
noncomputable def ofSubgroup (m : LeftInvariantMean G) (H : Subgroup G) {T : Set G}
    (hT : Subgroup.IsComplement (H : Set G) T) : LeftInvariantMean H :=
    let coord : C(WithDiscreteTopology G, WithDiscreteTopology H) :=
      ⟨fun x ↦ toTopology _ (hT.equiv (ofTopology x)).1, continuous_of_discreteTopology⟩
    let pull := compContinuousCLM ℝ ℝ coord
    let positivePull := PositiveLinearMap.mk₀ pull.toLinearMap
      fun f (hf : ∀ x, 0 ≤ f x) x ↦ hf (coord x)
    { toPositiveLinearMap := m.toPositiveLinearMap.comp positivePull
      map_one := by
        change m.toPositiveLinearMap ((1 : WithDiscreteTopology H →ᵇ ℝ).compContinuous coord) = 1
        rw [one_compContinuous]
        exact m.map_one
      invariant := by
        intro k f
        let lg : C(WithDiscreteTopology G, WithDiscreteTopology G) :=
          ⟨fun x ↦ toTopology _ ((k : G)⁻¹ * ofTopology x), continuous_of_discreteTopology⟩
        let lh : C(WithDiscreteTopology H, WithDiscreteTopology H) :=
          ⟨fun x ↦ toTopology _ (k⁻¹ * ofTopology x), continuous_of_discreteTopology⟩
        have hcomp : (f.compContinuous lh).compContinuous coord =
            (f.compContinuous coord).compContinuous lg := by
          ext x
          change f (toTopology _ (k⁻¹ * (hT.equiv (ofTopology x)).1)) =
            f (toTopology _ (hT.equiv ((↑(k⁻¹) : G) * ofTopology x)).1)
          rw [hT.equiv_mul_left]
        change m.toPositiveLinearMap ((f.compContinuous lh).compContinuous coord) =
          m.toPositiveLinearMap (f.compContinuous coord)
        rw [hcomp]
        exact m.invariant (k : G) (f.compContinuous coord) }

/-- **Evaluation of an induced subgroup mean.** Apply the ambient mean to the pullback of the
subgroup function along the first coordinate of the right-coset decomposition. -/
theorem ofSubgroup_apply (m : LeftInvariantMean G) (H : Subgroup G) {T : Set G}
    (hT : Subgroup.IsComplement (H : Set G) T) (f : WithDiscreteTopology H →ᵇ ℝ) :
    (m.ofSubgroup H hT).toPositiveLinearMap f = m.toPositiveLinearMap (f.compContinuous
      ⟨fun x ↦ toTopology _ (hT.equiv (ofTopology x)).1, continuous_of_discreteTopology⟩) := rfl

end LeftInvariantMean

/-- **Subgroups inherit the existence of a left-invariant mean.** No normality or finite-index
assumption is needed. This is the invariant-mean form of Löh, Proposition 2.1.16(1). -/
theorem nonempty_leftInvariantMean_of_subgroup (H : Subgroup G)
    (hm : Nonempty (LeftInvariantMean G)) : Nonempty (LeftInvariantMean H) := by
  obtain ⟨m⟩ := hm
  exact ⟨m.ofSubgroup H (Subgroup.isComplement_range_right fun q ↦ Quotient.out_eq' q)⟩

end MetaMathlibExt

end
