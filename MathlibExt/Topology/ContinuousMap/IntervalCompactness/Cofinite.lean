/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.IntervalCompactness.Interval
public import Mathlib.Topology.Irreducible
import Mathlib.Tactic

/-!
# A nondiscrete T₁ domain with compact interval mapping spaces
-/

public noncomputable section
open Set Topology
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness
variable {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]

private lemma one_value (g : C(X, I)) (x y : X) : g x = g y :=
  ((PreirreducibleSpace.isPreirreducible_univ.image g g.continuous.continuousOn).subsingleton
    ⟨x,mem_univ _,rfl⟩ ⟨y,mem_univ _,rfl⟩)

lemma one_class (x y : X) : stoneCechUnit x = stoneCechUnit y :=
  (indistinguishable ..).mpr fun f => one_value f x y

/-- **Evaluation on an irreducible domain identifies the interval mapping space with an interval.**
If nonempty open subsets of $X$ always meet and $x_0\in X$, evaluation at $x_0$ gives a
homeomorphism from the compact-open interval mapping space to the interval. Its inverse sends
each value to the constant map with that value.

Source: Derived here for the compact-open question in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. -/
def evalHomeomorph (x₀ : X) : C(X, I) ≃ₜ I where
  toFun f := f x₀
  invFun := ContinuousMap.const X
  left_inv f := ContinuousMap.ext fun x => one_value f x₀ x
  right_inv _ := rfl
  continuous_toFun := continuous_eval_const x₀
  continuous_invFun := continuous_const'

lemma evalHomeomorph_apply (x₀ : X) (f : C(X, I)) : evalHomeomorph x₀ f = f x₀ := by rfl
lemma preirreducible_compact : CompactSpace {g : X → I // Continuous g} ∧ CompactSpace C(X, I) := by
  have h := IsLocallyConstant.of_constant stoneCechUnit (one_class (X := X))
  exact ⟨(pointwise_iff X).mpr h,
    (both_compact_iff X).2.mpr (IsLocallyConstant.iff_isOpen_fiber_apply.mp h)⟩

lemma cofinite_contrast (A : Type*) [Infinite A] :
    ¬ DiscreteTopology (CofiniteTopology A) ∧
    CompactSpace {g : CofiniteTopology A → I // Continuous g} ∧
      CompactSpace C(CofiniteTopology A, I) := by
  have : Infinite (CofiniteTopology A) := Infinite.of_injective CofiniteTopology.of
    (CofiniteTopology.of (X := A)).injective
  refine ⟨fun _ => ?_,preirreducible_compact⟩
  exact not_preirreducible_nontrivial_t2 (CofiniteTopology A)

end ContinuousMap.IntervalCompactness
