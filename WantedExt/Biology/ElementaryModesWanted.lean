/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic

/-! # Elementary modes and extreme rays after splitting reversible reactions -/

@[expose] public section

namespace WantedExt.Biology.ElementaryModesWanted

open scoped Matrix

/-- Steady-state fluxes with nonnegative coordinates on the irreversible reactions. -/
noncomputable def fluxCone {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (irrev : Set R) : PointedCone ℝ (R → ℝ) where
  carrier := {v | N *ᵥ v = 0 ∧ ∀ i ∈ irrev, 0 ≤ v i}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hvpos⟩ ⟨hw, hwpos⟩
    exact ⟨by simp [Matrix.mulVec_add, hv, hw],
      fun i hi => add_nonneg (hvpos i hi) (hwpos i hi)⟩
  smul_mem' := by
    rintro ⟨a, ha⟩ v ⟨hv, hvpos⟩
    exact ⟨by simpa [Matrix.mulVec_smul] using congrArg (fun w => a • w) hv,
      fun i hi => mul_nonneg ha (hvpos i hi)⟩

/-- A nonzero feasible flux with no nonzero feasible flux of strictly smaller support. -/
def IsElementaryMode {R : Type*} (P : PointedCone ℝ (R → ℝ)) (v : R → ℝ) : Prop :=
  v ∈ P ∧ v ≠ 0 ∧
    ∀ w : R → ℝ, w ∈ P → w ≠ 0 → ¬ Function.support w ⊂ Function.support v

/-- A nonzero feasible representative whose nonnegative ray is a face of the cone. -/
def IsExtremeRay {R : Type*} (P : PointedCone ℝ (R → ℝ)) (v : R → ℝ) : Prop :=
  v ∈ P ∧ v ≠ 0 ∧ (PointedCone.hull ℝ {v}).IsFaceOf P

/-- One forward copy of every reaction and one backward copy of each reversible reaction. -/
abbrev SplitReaction {q : ℕ} (rev : Finset (Fin q)) :=
  Fin q ⊕ {i : Fin q // i ∈ rev}

/-- The split stoichiometric matrix `[N, -N_rev]`; every split reaction is irreversible. -/
def splitMatrix {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) : Matrix (Fin m) (SplitReaction rev) ℝ :=
  fun k => Sum.elim (N k) (fun i => -N k i.val)

/-- Reconfigure a flux by its positive and negative parts on reversible reactions. -/
noncomputable def reconfigure {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    SplitReaction rev → ℝ :=
  Sum.elim (fun i => if i ∈ rev then max (v i) 0 else v i)
    (fun i => max (-v i.val) 0)

/-- Recover the original flux by subtracting each backward copy from its forward copy. -/
noncomputable def mapBack {q : ℕ} (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) :
    Fin q → ℝ :=
  fun i => w (.inl i) - if hi : i ∈ rev then w (.inr ⟨i, hi⟩) else 0

/-- Unit flux on the forward and backward copies of one reversible reaction. -/
def twoCycle {q : ℕ} (rev : Finset (Fin q)) (i : {i : Fin q // i ∈ rev}) :
    SplitReaction rev → ℝ :=
  fun j => if j = .inl i.val ∨ j = .inr i then 1 else 0

/-- Positive multiples of futile two-cycles whose original stoichiometric column is nonzero. -/
def IsFutileTwoCycle {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) : Prop :=
  ∃ i : {i : Fin q // i ∈ rev}, (fun k => N k i.val) ≠ 0 ∧
    ∃ a : ℝ, 0 < a ∧ w = a • twoCycle rev i

/-- Splitting a finite real metabolic network makes its steady-state flux cone salient
(pointed in the usual geometric terminology). Its elementary modes are exactly its extreme
rays, and exactly the union of reconfigured original elementary modes and positive multiples
of futile forward/backward two-cycles with nonzero stoichiometric columns. Original elementary
modes are recovered precisely by discarding those cycles and mapping the remaining extreme
rays back. The irreversible-network lemma is included as the specialization `rev = ∅`.

Elementary modes and ray representatives are nonzero. Reconfiguration uses `max(v_i, 0)` and
`max(-v_i, 0)`; ray scaling is positive, so opposite reversible directions stay distinct.
Zero columns are allowed: the two-cycle of a reversible zero column is excluded because each
copy alone is a feasible flux with smaller support. No assumption of nonzero columns is imposed.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Lemma 1 and Theorem 1
(proofs in Methods), https://doi.org/10.1186/1471-2105-5-175. -/
public theorem_wanted elementaryModes_split_iff (m q : ℕ)
    (N : Matrix (Fin m) (Fin q) ℝ) (rev : Finset (Fin q)) :
    let P := fluxCone N {i | i ∉ rev}
    let P' := fluxCone (splitMatrix N rev) Set.univ
    (P' : ConvexCone ℝ (SplitReaction rev → ℝ)).Salient ∧
    (rev = ∅ → ∀ v : Fin q → ℝ, IsElementaryMode P v ↔ IsExtremeRay P v) ∧
    (∀ w : SplitReaction rev → ℝ, IsElementaryMode P' w ↔ IsExtremeRay P' w) ∧
    (∀ w : SplitReaction rev → ℝ,
      IsElementaryMode P' w ↔
        (∃ v : Fin q → ℝ, IsElementaryMode P v ∧ w = reconfigure rev v) ∨
          IsFutileTwoCycle N rev w) ∧
    (∀ v : Fin q → ℝ,
      IsElementaryMode P v ↔
        ∃ w : SplitReaction rev → ℝ, IsExtremeRay P' w ∧
          ¬ IsFutileTwoCycle N rev w ∧ mapBack rev w = v)

end WantedExt.Biology.ElementaryModesWanted
