/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Left-invariant means on groups

Bounded continuous functions on the discrete copy of a group are exactly the bounded functions
on its underlying set. Inversion exchanges the two translation conventions for invariant means.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
  Example 1.1.9 (p. 8) and Definition 2.1.11 (p. 72).
-/

@[expose] public section

open BoundedContinuousFunction WithTopology

namespace MetaMathlibExt

/-- **Left-invariant mean on a group.** For a group $G$, a positive real linear functional $m$
on the bounded real functions on $G$, one with $m(f)\geq 0$ for pointwise nonnegative $f$, is a
left-invariant mean if $m(1)=1$ and $m(x\mapsto f(g^{-1}x))=m(f)$ for every $g\in G$ and every $f$.
The domain is equipped with the discrete topology, irrespective of any other topology on $G$.

In the invariant-mean definition of amenability, $G$ is amenable when this type is nonempty.
See Clara Löh, *Group Cohomology*, Definition 2.1.11 (p. 72) and Example 1.1.9 (p. 8), which
uses right translation; `nonempty_leftInvariantMean_iff` compares the conventions. -/
structure LeftInvariantMean (G : Type*) [Group G] extends
    (WithDiscreteTopology G →ᵇ ℝ) →ₚ[ℝ] ℝ where
  /-- The constant function $1$ has mean $1$. -/
  map_one : toPositiveLinearMap 1 = 1
  /-- Precomposition by $x\mapsto g^{-1}x$ preserves the mean. -/
  invariant : ∀ (g : G) (f : WithDiscreteTopology G →ᵇ ℝ),
    toPositiveLinearMap (f.compContinuous
      ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x), continuous_of_discreteTopology⟩) =
      toPositiveLinearMap f

private def inversion {G : Type*} [Group G] :
    C(WithDiscreteTopology G, WithDiscreteTopology G) :=
  ⟨fun x ↦ toTopology _ (ofTopology x)⁻¹, continuous_of_discreteTopology⟩

private theorem comp_inversion_involutive {G : Type*} [Group G]
    (f : WithDiscreteTopology G →ᵇ ℝ) :
    (f.compContinuous inversion).compContinuous inversion = f := by
  ext x
  simp [inversion]

/-- **Inversion exchanges left and right invariant means.** For a positive real linear functional
on the bounded real functions on the discrete copy of a group $G$, precomposition of its inputs by
inversion yields a left-invariant mean if and only if the original functional is normalized on
$1$ and invariant under precomposition by
$x\mapsto xg$ for every $g\in G$. The right-translation convention is the one in Clara Löh,
*Group Cohomology*, Example 1.1.9 (p. 8) and Definition 2.1.11 (p. 72). -/
theorem exists_leftInvariantMean_iff_right_invariant {G : Type*} [Group G]
    (m : (WithDiscreteTopology G →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    (∃ M : LeftInvariantMean G, ∀ f, M.toPositiveLinearMap f = m (f.compContinuous
      ⟨fun x ↦ toTopology _ (ofTopology x)⁻¹, continuous_of_discreteTopology⟩)) ↔
      m 1 = 1 ∧
        ∀ (g : G) (f : WithDiscreteTopology G →ᵇ ℝ),
          m (f.compContinuous
            ⟨fun x ↦ toTopology _ (ofTopology x * g), continuous_of_discreteTopology⟩) = m f := by
  let inv := compContinuousCLM ℝ ℝ (inversion (G := G))
  have h_one : inv 1 = 1 := one_compContinuous _
  let invP := PositiveLinearMap.mk₀ inv.toLinearMap fun f (hf : ∀ x, 0 ≤ f x) x ↦ hf (inversion x)
  have h_swap (g : G) (f : WithDiscreteTopology G →ᵇ ℝ) :
      inv (f.compContinuous
        ⟨fun x ↦ toTopology _ (ofTopology x * g), continuous_of_discreteTopology⟩) =
        (inv f).compContinuous
          ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x), continuous_of_discreteTopology⟩ := by
    ext x
    simp [inv, inversion, mul_inv_rev]
  have h_inv (f : WithDiscreteTopology G →ᵇ ℝ) : inv (inv f) = f :=
    comp_inversion_involutive f
  constructor
  · rintro ⟨M, hM⟩
    change ∀ f, M.toPositiveLinearMap f = m (inv f) at hM
    refine ⟨?_, ?_⟩
    · simpa only [hM, h_one] using M.map_one
    · intro g f
      simpa only [hM, ← h_swap, h_inv] using M.invariant g (inv f)
  · rintro ⟨hm_one, hm_inv⟩
    refine ⟨⟨m.comp invP, ?_, ?_⟩, fun _ ↦ rfl⟩
    · change m (inv 1) = 1
      rwa [h_one]
    · intro g f
      have hs := congrArg inv (h_swap g (inv f))
      simp only [h_inv] at hs
      change m (inv _) = m (inv f)
      rw [← hs]
      exact hm_inv g (inv f)

/-- **Existence of an invariant mean is independent of the convention.** A group $G$ admits a
left-invariant mean if and only if there is a normalized, positive real linear functional on
bounded real functions on its discrete copy that is invariant under precomposition by
$x\mapsto xg$ for every $g\in G$. -/
theorem nonempty_leftInvariantMean_iff (G : Type*) [Group G] :
    Nonempty (LeftInvariantMean G) ↔
      ∃ m : (WithDiscreteTopology G →ᵇ ℝ) →ₚ[ℝ] ℝ,
        m 1 = 1 ∧
          ∀ (g : G) (f : WithDiscreteTopology G →ᵇ ℝ),
            m (f.compContinuous
              ⟨fun x ↦ toTopology _ (ofTopology x * g), continuous_of_discreteTopology⟩) = m f := by
  constructor
  · rintro ⟨M⟩
    let inv := compContinuousCLM ℝ ℝ (inversion (G := G))
    let m := M.toPositiveLinearMap.comp
      (PositiveLinearMap.mk₀ inv.toLinearMap fun f (hf : ∀ x, 0 ≤ f x) x ↦ hf (inversion x))
    refine ⟨m, (exists_leftInvariantMean_iff_right_invariant m).mp ⟨M, fun f ↦ ?_⟩⟩
    change M.toPositiveLinearMap f = M.toPositiveLinearMap (inv (inv f))
    exact congrArg M.toPositiveLinearMap (comp_inversion_involutive f).symm
  · rintro ⟨m, hm⟩
    obtain ⟨M, _⟩ := (exists_leftInvariantMean_iff_right_invariant m).mpr hm
    exact ⟨M⟩

end MetaMathlibExt

end
