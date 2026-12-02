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
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

namespace Cslib.FreeProfiniteMonoidWanted

/-!
# The profinite metric and the free profinite monoid

A finite monoid separates two words over an alphabet when some morphism from
`A^*` onto it takes different values on them. The profinite distance
`d(u, v) = 2 ^ (-r(u, v))`, where `r(u, v)` is the least size of a separating
monoid, is an ultrametric under which `A^*` is totally bounded; its completion,
the profinite words, is compact, and the product of `A^*` extends continuously
to it, giving the free profinite monoid on `A`.
-/

/-- A monoid `M` _separates_ words `u` and `v` over `A` if some morphism from
`A^*` onto `M` takes different values on them.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1. -/
public def Separates (A M : Type*) [Monoid M] (u v : FreeMonoid A) : Prop :=
  ∃ φ : FreeMonoid A →* M, Function.Surjective φ ∧ φ u ≠ φ v

/-- The set of cardinalities of finite monoids separating the words `u` and `v`,
realized as monoid structures on `Fin n`: every finite monoid of cardinality `n`
is isomorphic to a monoid on `Fin n`, so this is the set of values `|M|` over
which `r(u, v)` minimizes.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (the definition of `r`). -/
public def separatingCards (A : Type*) (u v : FreeMonoid A) : Set ℕ :=
  { n : ℕ | ∃ _ : Monoid (Fin n), Separates A (Fin n) u v }

/-- The profinite distance `d(u, v) = 2 ^ (-r(u, v))`, with `2 ^ (-∞) = 0` when
no finite monoid separates `u` and `v`, which holds exactly when `u = v`.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (the definition of `d`). -/
public noncomputable def profiniteDist (A : Type*) (u v : FreeMonoid A) : ℝ :=
  if separatingCards A u v = ∅ then 0
  else (1 / 2 : ℝ) ^ sInf (separatingCards A u v)

/-- The profinite words on `A`: the completion of `A^*` for the uniformity of
the profinite metric.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.2. -/
public abbrev ProfiniteWord (A : Type*) [PseudoMetricSpace (FreeMonoid A)] :=
  UniformSpace.Completion (FreeMonoid A)

/-- The profinite metric and the free profinite monoid: any two distinct words
are separated by some finite monoid; `d` is an ultrametric on `A^*` with
`d(uw, vw) ≤ d(u, v)` and `d(wu, wv) ≤ d(u, v)`; `(A^*, d)` is totally bounded;
its completion, the profinite words, is compact; the product of `A^*` is
uniformly continuous and extends to a continuous product on the completion; and
the completion with this product is the free profinite monoid on `A`, in that
every map from `A` into a finite discrete monoid extends uniquely to a
continuous monoid morphism. The full proof is deferred.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6) and Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9). -/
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
      CompactSpace (ProfiniteWord A) ∧
      UniformContinuous (fun p : FreeMonoid A × FreeMonoid A ↦ p.1 * p.2) ∧
      ∃ (e : ProfiniteWord A)
        (mul : ProfiniteWord A → ProfiniteWord A → ProfiniteWord A),
        Continuous (fun p : ProfiniteWord A × ProfiniteWord A ↦ mul p.1 p.2) ∧
        (↑(1 : FreeMonoid A) : ProfiniteWord A) = e ∧
        (∀ u v : FreeMonoid A, mul ↑u ↑v = ↑(u * v)) ∧
        (∀ x y z : ProfiniteWord A, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x : ProfiniteWord A, mul e x = x) ∧
        (∀ x : ProfiniteWord A, mul x e = x) ∧
        ∀ (M : Type*) [Monoid M] [Fintype M] [TopologicalSpace M]
          [DiscreteTopology M] (f : A → M),
          ∃! F : ProfiniteWord A → M,
            Continuous F ∧
              F e = 1 ∧
              (∀ x y, F (mul x y) = F x * F y) ∧
              ∀ a : A, F ↑(FreeMonoid.of a) = f a

end Cslib.FreeProfiniteMonoidWanted
