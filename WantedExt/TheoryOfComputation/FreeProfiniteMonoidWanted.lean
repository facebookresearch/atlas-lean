/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The profinite metric and the free profinite monoid
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.Congruences.ProfiniteDistance
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

namespace Cslib.FreeProfiniteMonoidWanted

open Cslib.Language
open UniformSpace (Completion)

/-!
# The profinite metric and the free profinite monoid

Let `A` be a finite alphabet. A finite monoid separates two words over `A` when some morphism
from `A^*` onto it takes different values on them (`Cslib.Language.Separates`). The profinite
distance `d(u, v) = 2 ^ (-r(u, v))` (`Cslib.Language.profiniteDist`), where `r(u, v)` is the
least cardinality of a finite monoid separating `u` and `v`, or `∞` if there is none, is an
ultrametric under which `A^*` is totally bounded; its completion, the profinite words, is
compact, and the product of `A^*` extends continuously to it, giving the free profinite monoid
on `A`.
-/

/-- **Existence and properties of the free profinite monoid.** Let `A` be a finite alphabet. Any
two distinct words over `A` are separated by some finite monoid; there is a pseudometric on
`A^*` whose distance is the profinite distance `d`, and for it `d` is an ultrametric with
`d(uw, vw) ≤ d(u, v)` and `d(wu, wv) ≤ d(u, v)`; `(A^*, d)` is totally bounded; the completion
of `(A^*, d)`, the profinite words, is compact; the product of `A^*` is uniformly continuous
and extends to a continuous product on the completion; and the completion with this product
is the free profinite monoid on `A`, in that every map from `A` into a finite discrete monoid
extends uniquely to a continuous monoid morphism.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11). -/
public theorem_wanted profinite_metric_free_profinite_monoid
    (A : Type*) [Fintype A] :
    (∀ u v : FreeMonoid A, u ≠ v →
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Separates A M u v) ∧
    ∃ (_ps : PseudoMetricSpace (FreeMonoid A)),
      (∀ u v, dist u v = profiniteDist A u v) ∧
      IsUltrametricDist (FreeMonoid A) ∧
      (∀ u v w : FreeMonoid A, dist (u * w) (v * w) ≤ dist u v) ∧
      (∀ u v w : FreeMonoid A, dist (w * u) (w * v) ≤ dist u v) ∧
      TotallyBounded (Set.univ : Set (FreeMonoid A)) ∧
      CompactSpace (Completion (FreeMonoid A)) ∧
      UniformContinuous (fun p : FreeMonoid A × FreeMonoid A ↦ p.1 * p.2) ∧
      ∃ (e : Completion (FreeMonoid A))
        (mul : Completion (FreeMonoid A) → Completion (FreeMonoid A) →
          Completion (FreeMonoid A)),
        Continuous
          (fun p : Completion (FreeMonoid A) × Completion (FreeMonoid A) ↦ mul p.1 p.2) ∧
        (↑(1 : FreeMonoid A) : Completion (FreeMonoid A)) = e ∧
        (∀ u v : FreeMonoid A, mul ↑u ↑v = ↑(u * v)) ∧
        (∀ x y z : Completion (FreeMonoid A), mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x : Completion (FreeMonoid A), mul e x = x) ∧
        (∀ x : Completion (FreeMonoid A), mul x e = x) ∧
        ∀ (M : Type*) [Monoid M] [Fintype M] [TopologicalSpace M]
          [DiscreteTopology M] (f : A → M),
          ∃! F : Completion (FreeMonoid A) → M,
            Continuous F ∧
              F e = 1 ∧
              (∀ x y, F (mul x y) = F x * F y) ∧
              ∀ a : A, F ↑(FreeMonoid.of a) = f a

end Cslib.FreeProfiniteMonoidWanted
