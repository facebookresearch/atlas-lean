/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Lattice.GapSVPAndSIVP
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace Cslib.Crypto.Lattice

/-- In dimension `n`, a record consists of a relative promise set of pairs `(b, t)`, where `b`
is a real basis of Euclidean `n`-space and `t` is a target vector, an absolute promise set of
triples `(b, d, t)` with a real distance bound `d`, and, for each `b` and `t`, a set of ambient
vectors (candidate decodings). The lattice represented by `b` is its integer span. The record
imposes no conditions on the three sets; the separate bounded-distance-decoding specification
selects them for a given factor `α`. -/
structure BoundedDistanceDecodingProblems (n : ℕ) where
  relPromise : Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))
  absPromise : Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × ℝ ×
    EuclideanSpace ℝ (Fin n))
  output : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →
    Set (EuclideanSpace ℝ (Fin n))

/-- **Bounded distance decoding `BDD_α` and its absolute form.** For `α < 1/2`, specify the
decoding problem on the full-rank Euclidean lattice `L = Submodule.span ℤ (Set.range b)` given
by a real basis `b`.

The relative promise holds for `(b, t)` exactly when `Metric.infDist t L ≤ α * λ₁(L)`. The
absolute promise holds for `(b, d, t)` exactly when `d < λ₁(L) / 2` and `Metric.infDist t L ≤ d`.
The acceptable outputs for `(b, t)` are exactly the lattice vectors `v ∈ L` closest to `t`, that
is `‖t - v‖ ≤ ‖t - w‖` for every `w ∈ L`. On either promise the outputs are nonempty and form a
subsingleton, so there is exactly one lattice vector closest to `t`.

Distance to the lattice is `Metric.infDist` to its coercion to a set; closeness is via norms.
The bound `d` ranges over `ℝ`. The page states only `d < λ₁/2` for the absolute form; the promise
inequality `dist ≤ d` here parallels the relative `≤`. Positive dimension `0 < n` is required for
the same reason as in `gapSVPAndSIVP`: the imported minima use infima, and in dimension zero the
first minimum is zero with no nonzero vector attaining it.

Source: O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
JACM 56 (2009), article 34; STOC (2005). -/
def_wanted boundedDistanceDecoding (α : ℝ) (_hα : α < 1 / 2) :
    ∀ (n : ℕ) (_hn : 0 < n), {P : BoundedDistanceDecodingProblems n //
      ∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ t : EuclideanSpace ℝ (Fin n), (b, t) ∈ P.relPromise ↔
          Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤
            α * ZLattice.firstMinimum (Submodule.span ℤ (Set.range b))) ∧
        (∀ d : ℝ, ∀ t : EuclideanSpace ℝ (Fin n), (b, d, t) ∈ P.absPromise ↔
          (d < ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) / 2 ∧
            Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤ d)) ∧
        (∀ t : EuclideanSpace ℝ (Fin n), ∀ v : EuclideanSpace ℝ (Fin n),
          v ∈ P.output b t ↔
            (v ∈ Submodule.span ℤ (Set.range b) ∧
              ∀ w ∈ Submodule.span ℤ (Set.range b), ‖t - v‖ ≤ ‖t - w‖)) ∧
        (∀ t : EuclideanSpace ℝ (Fin n), (b, t) ∈ P.relPromise →
          (P.output b t).Nonempty ∧ (P.output b t).Subsingleton) ∧
        (∀ d : ℝ, ∀ t : EuclideanSpace ℝ (Fin n), (b, d, t) ∈ P.absPromise →
          (P.output b t).Nonempty ∧ (P.output b t).Subsingleton)}

end Cslib.Crypto.Lattice

end
