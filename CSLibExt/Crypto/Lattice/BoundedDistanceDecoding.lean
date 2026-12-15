/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Lattice.GapSVPAndSIVP
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.Algebra.Module.ZLattice.SuccessiveMinimaBound

/-!
# Bounded distance decoding

The bounded distance decoding problem `BDD_α`, for `α < 1/2`, and its absolute form: given a
basis of a full-rank Euclidean lattice and a target within the promised distance of the lattice,
find the lattice vector closest to the target. On either promise that vector exists and is
unique.

## Main definitions

* `Cslib.Crypto.Lattice.BoundedDistanceDecodingProblems`: a record of two promise sets and the
  candidate decodings.
* `Cslib.Crypto.Lattice.boundedDistanceDecoding`: the record whose promises and decodings
  bounded distance decoding specifies, with the existence and uniqueness of the closest lattice
  vector on either promise.

## Implementation notes

* The declarations keep the full names, statements, binder names and docstrings they had in the
  wanted module `WantedExt/ComputerScience/BoundedDistanceDecodingWanted.lean`, which this module
  replaces, so that their pages stay linked.
* The lattice spanned by a basis is a discrete subgroup, hence closed, so in the proper space
  `EuclideanSpace ℝ (Fin n)` every target has a closest lattice vector
  (`IsClosed.exists_infDist_eq_dist`). Two closest vectors `v ≠ w` give the nonzero lattice
  vector `v - w`, whose norm is at least the first minimum and at most twice the distance from
  the target to the lattice. On the absolute promise twice that distance is below the first
  minimum. On the relative promise it is too when the first minimum is positive; when the first
  minimum is `0`, the distance is `0`. Either way the closest vector is unique.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
  (§2, the paragraph after Definition 2.9, p. 17)][regev2024lattices]
-/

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

-- The structure's docstring describes its three fields.
attribute [nolint docBlame] BoundedDistanceDecodingProblems.relPromise
  BoundedDistanceDecodingProblems.absPromise BoundedDistanceDecodingProblems.output

section Decoding

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))

-- The lattice spanned by `b` is closed, being a discrete subgroup.
private theorem isClosed_span_range :
    IsClosed (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discreteTopology

-- Every target has a lattice vector at the distance from the target to the lattice.
private theorem exists_norm_sub_eq_infDist (t : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Submodule.span ℤ (Set.range b),
      ‖t - v‖ = Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) := by
  obtain ⟨v, hv, h⟩ := (isClosed_span_range b).exists_infDist_eq_dist
    ⟨0, (Submodule.span ℤ (Set.range b)).zero_mem⟩ t
  exact ⟨v, hv, (dist_eq_norm t v).symm.trans h.symm⟩

-- Every target has a closest lattice vector. Public, like the next two helpers, because the value
-- of `boundedDistanceDecoding`, which the module exposes, uses it.
theorem exists_mem_span_forall_norm_sub_le (t : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Submodule.span ℤ (Set.range b),
      ∀ w ∈ Submodule.span ℤ (Set.range b), ‖t - v‖ ≤ ‖t - w‖ := by
  obtain ⟨v, hv, h⟩ := exists_norm_sub_eq_infDist b t
  refine ⟨v, hv, fun w hw => ?_⟩
  rw [h, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hw

-- Two closest lattice vectors coincide when twice the distance from the target to the lattice
-- is below the first minimum, or when that distance is `0`.
theorem eq_of_forall_norm_sub_le {t v w : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℤ (Set.range b) ∧
      ∀ u ∈ Submodule.span ℤ (Set.range b), ‖t - v‖ ≤ ‖t - u‖)
    (hw : w ∈ Submodule.span ℤ (Set.range b) ∧
      ∀ u ∈ Submodule.span ℤ (Set.range b), ‖t - w‖ ≤ ‖t - u‖)
    (h : 2 * Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) <
        ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) ∨
      Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤ 0) :
    v = w := by
  by_contra hvw
  obtain ⟨y, hy, hyd⟩ := exists_norm_sub_eq_infDist b t
  have hv' := (hv.2 y hy).trans_eq hyd
  have hw' := (hw.2 y hy).trans_eq hyd
  have hle : ‖v - w‖ ≤ ‖t - v‖ + ‖t - w‖ := by
    simpa only [norm_sub_rev v t] using norm_sub_le_norm_sub_add_norm_sub v t w
  have hmin := ZLattice.firstMinimum_le_norm (sub_mem hv.1 hw.1) (sub_ne_zero.2 hvw)
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  rcases h with h | h <;> linarith

-- On the relative promise, twice the distance from the target to the lattice is below the first
-- minimum, or that distance is `0`.
theorem two_mul_infDist_lt_or_infDist_le_zero {α : ℝ} (hα : α < 1 / 2)
    {t : EuclideanSpace ℝ (Fin n)}
    (ht : Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤
      α * ZLattice.firstMinimum (Submodule.span ℤ (Set.range b))) :
    2 * Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) <
        ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) ∨
      Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤ 0 := by
  rcases (ZLattice.firstMinimum_nonneg (Submodule.span ℤ (Set.range b))).lt_or_eq with
    hpos | hzero
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by rwa [← hzero, mul_zero] at ht)

end Decoding

/-- **Bounded distance decoding `BDD_α` and its absolute form.** For `α < 1/2`, specify the
decoding problem on the full-rank Euclidean lattice `L = Submodule.span ℤ (Set.range b)` given
by a real basis `b`.

The relative promise holds for `(b, t)` exactly when `Metric.infDist t L ≤ α * λ₁(L)`. The
absolute promise holds for `(b, d, t)` exactly when `d < λ₁(L) / 2` and `Metric.infDist t L ≤ d`.
The acceptable outputs for `(b, t)` are exactly the lattice vectors `v ∈ L` closest to `t`, that
is `‖t - v‖ ≤ ‖t - w‖` for every `w ∈ L`. On either promise the outputs are nonempty and form a
subsingleton, so there is exactly one lattice vector closest to `t`.

The dimension `n` is positive, and the absolute distance bound `d` ranges over `ℝ`.

Source: O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
JACM 56 (2009), article 34; STOC (2005). -/
def boundedDistanceDecoding (α : ℝ) (_hα : α < 1 / 2) :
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
          (P.output b t).Nonempty ∧ (P.output b t).Subsingleton)} :=
  fun n _ =>
    ⟨{ relPromise := {x | Metric.infDist x.2 ↑(Submodule.span ℤ (Set.range x.1)) ≤
          α * ZLattice.firstMinimum (Submodule.span ℤ (Set.range x.1))}
       absPromise := {x | x.2.1 < ZLattice.firstMinimum (Submodule.span ℤ (Set.range x.1)) / 2 ∧
          Metric.infDist x.2.2 ↑(Submodule.span ℤ (Set.range x.1)) ≤ x.2.1}
       output := fun b t => {v | v ∈ Submodule.span ℤ (Set.range b) ∧
          ∀ w ∈ Submodule.span ℤ (Set.range b), ‖t - v‖ ≤ ‖t - w‖} },
     fun b => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
       fun t ht => ⟨exists_mem_span_forall_norm_sub_le b t, fun _ hv _ hw =>
         eq_of_forall_norm_sub_le b hv hw (two_mul_infDist_lt_or_infDist_le_zero b _hα ht)⟩,
       fun d t ht => by
         obtain ⟨hd, htd⟩ : d < ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) / 2 ∧
             Metric.infDist t ↑(Submodule.span ℤ (Set.range b)) ≤ d := ht
         exact ⟨exists_mem_span_forall_norm_sub_le b t, fun _ hv _ hw =>
           eq_of_forall_norm_sub_le b hv hw (Or.inl (by linarith))⟩⟩⟩

end Cslib.Crypto.Lattice

end
