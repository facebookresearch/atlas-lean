/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import CSLibExt.Complexity.PCP.LocalTest

/-!
# Local test identities

Basic identities for nonadaptive local tests under a uniform seed: when a test passes, its
acceptance probability as a fraction of accepting seeds, the length of a query trace, and the
information of a uniform seed; and the acceptance probability of the BLR linearity test.
-/

@[expose] public section

namespace LocalTestWanted

open scoped BigOperators

/-- For a binary proof `π` on the `n`-dimensional sign cube, the seed is a pair `(x, y)`.
Query `x`, `y` and their coordinatewise product `x y`. With `s(true) = 1` and `s(false) = -1`,
accept exactly when `s(π(x)) s(π(y)) = s(π(x y))`. -/
noncomputable def blrLocalTest (n : ℕ) :
    LocalTest (BooleanCube.BoolCube n) Bool
      (BooleanCube.BoolCube n × BooleanCube.BoolCube n) (Fin 3) where
  query := fun ri => if ri.2 = 0 then ri.1.1 else if ri.2 = 1 then ri.1.2
    else BooleanCube.cubeMul ri.1.1 ri.1.2
  decision := fun _ a => decide
    (BooleanCube.cubeVal (a 0) * BooleanCube.cubeVal (a 1) = BooleanCube.cubeVal (a 2))

/-- The acceptance probability of a local test under a uniform seed is the fraction of seeds
whose decision rule accepts the answers read from the proof. -/
theorem acceptanceProb_eq {P Γ R Q : Type*} [Fintype R] [Nonempty R] (T : LocalTest P Γ R Q)
    (π : P → Γ) :
    T.acceptanceProb π =
      (∑ r : R, if T.decision r (fun i => π (T.query (r, i))) then (1 : ℝ) else 0) /
        Fintype.card R := by
  let : MeasurableSpace R := ⊤
  have : MeasurableSingletonClass R := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  change ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R))
    {r | T.passes π r}).toReal = _
  rw [MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_univ, Finset.card_filter]
  simp only [Set.mem_ofPred_eq, LocalTest.passes, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h <;> simp [h]

/-- The query trace of a seed lists one position for each query index. -/
theorem length_queryTrace {P Γ R Q : Type*} [Fintype Q] (T : LocalTest P Γ R Q) (r : R) :
    (T.queryTrace r).length = Fintype.card Q := by
  simp [LocalTest.queryTrace]

/-- A uniform seed carries `log₂ |R|` bits of information. -/
theorem uniformSeedInformation_eq (R : Type*) [Fintype R] [Nonempty R] :
    uniformSeedInformation R = Real.logb 2 (Fintype.card R) := by
  let : MeasurableSpace R := ⊤
  have : MeasurableSingletonClass R := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  change -(∑ r : R, ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)) {r}).toReal *
    Real.logb 2 ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)) {r}).toReal) = _
  have hcard : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [MeasureTheory.Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const,
    nsmul_eq_mul, Real.logb_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hcard]
  ring

/-- The acceptance probability of the BLR local test is the BLR acceptance probability of the
proof read as a function to signs. -/
theorem blrLocalTest_acceptanceProb (n : ℕ) (π : BooleanCube.BoolCube n → Bool) :
    (blrLocalTest n).acceptanceProb π =
      BooleanCube.blrAcceptProb (fun x => BooleanCube.cubeVal (π x)) := by
  rw [acceptanceProb_eq, BooleanCube.blrAcceptProb, Fintype.card_prod, Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, blrLocalTest]
  simp only [Fin.isValue, ↓reduceIte, decide_eq_true_eq, Fin.reduceEq]
  rw [Nat.cast_mul, ← div_div, Finset.sum_div]

/-- **Local test identities.** For finite proof positions and alphabet, and finite nonempty
seed and query spaces, a test passes on a seed exactly when its decision rule accepts the
indexed proof answers. Its uniform acceptance probability is the fraction of accepting seeds.
The query trace has `|Q|` entries, counting repeated positions. The Shannon entropy of the
uniform seed is `log₂ |R|` bits. The acceptance probability of `blrLocalTest` equals the BLR
acceptance probability `BooleanCube.blrAcceptProb` of the proof with Boolean outputs converted
by `BooleanCube.cubeVal`.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009; I. Dinur, "The PCP Theorem by Gap Amplification", *Journal of the ACM*
54(3), 2007. -/
theorem local_test_wanted :
    (∀ {P Γ R Q : Type*} [Fintype P] [Fintype Γ] [Fintype R] [Nonempty R]
      [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) (π : P → Γ),
      (∀ r, T.passes π r ↔ T.decision r (fun i => π (T.query (r, i))) = true) ∧
      T.acceptanceProb π =
        (∑ r : R, if T.decision r (fun i => π (T.query (r, i))) then (1 : ℝ) else 0) /
          Fintype.card R ∧
      (∀ r, (T.queryTrace r).length = Fintype.card Q) ∧
      uniformSeedInformation R = Real.logb 2 (Fintype.card R)) ∧
    (∀ (n : ℕ) (π : BooleanCube.BoolCube n → Bool),
      (blrLocalTest n).acceptanceProb π =
        BooleanCube.blrAcceptProb (fun x => BooleanCube.cubeVal (π x))) :=
  ⟨fun T π => ⟨fun _ => Iff.rfl, acceptanceProb_eq T π, fun r => length_queryTrace T r,
    uniformSeedInformation_eq _⟩, fun n π => blrLocalTest_acceptanceProb n π⟩

end LocalTestWanted
