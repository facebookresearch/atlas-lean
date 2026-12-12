/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

/-!
# Revenue certificates for all finite-agent direct mechanisms

Specialize the existing finite mechanism compiler to all allowed outcomes, zero outside utility,
DSIC and profilewise ex-post IR, zero outcome payoff, and a common profile weight on every
agent's signed charge. The semantic target is `FiniteRevenueProgram`, whose outcomes are joint
lotteries over the whole feasible outcome type, not independent draws for individual agents.

An accepted exact zero-gap certificate realizes its primal probabilities and unrestricted signed
charges as a mechanism, equates its weighted revenue to the rational dual value, and bounds every
real ex-post feasible mechanism. No optimizer, independence, full-support or real-to-rational
assumption is used. Profile weights may be arbitrary: `expectedRevenue` denotes a weighted sum;
it is an expectation when those weights are a nonnegative normalized joint law.

This module adds a semantic bridge, not a matrix, row enumeration, encoding or certificate checker.
The compiler and `RationalLPCertificate` supply all of those operations.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §7 Theorem 5 (the single-agent expected-payment LP).
  The finite-agent, signed-charge and profilewise IR bridge here is a derived extension using
  the existing general compiler and revenue-program semantics.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue

open Finset Matrix MathlibExt.Analysis.Convex

variable {ι F K : Type*} {Θ : ι → Type*}

/-- Revenue data for the canonical compiler: all outcomes allowed, outside utility zero, no
outcome payoff, and weight `p r` on every signed charge at profile `r`. -/
def data [Zero K] (v : ∀ i, Θ i → F → K) (p : Profile Θ → K) : Instance ι Θ F K where
  value := v
  outside _ _ := 0
  allowed _ _ := true
  prior := p
  outcomeWeight _ _ := 0
  chargeWeight r _ := p r

/-- Only DSIC and profilewise ex-post IR are imposed, besides the compiler's simplex rows. -/
def requirements : Requirements := ⟨true, true, false, false⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
  [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- The canonical compiler's enabled semantic constraints hold on a mechanism's coordinates iff
its `FiniteRevenueProgram` point is ex-post feasible, at every profile including null profiles. -/
theorem feasible_iff (v : ∀ i, Θ i → F → ℝ) (p : Profile Θ → ℝ)
    (m : FiniteRevenueProgram.Mechanism Θ F) :
    IsFeasibleRule requirements (data v p) (fun r => (m r).1.weights) (fun r => (m r).2) ↔
      FiniteRevenueProgram.ExPostFeasible v (FiniteRevenueProgram.ofMechanism m) := by
  rw [FiniteRevenueProgram.exPostFeasible_ofMechanism_iff]
  constructor
  · intro h
    exact ⟨fun i r s => h.dsic rfl i r s, fun i r => h.exPostIR rfl i r⟩
  · rintro ⟨hd, hi⟩
    refine ⟨fun r => (m r).1.weights_nonneg, fun r => (m r).1.total_of_fintype,
      fun _ _ h => by simp [data] at h, ?_, ?_, ?_, ?_⟩
    · intro _ i r s
      exact hd i r s
    · intro _ i r
      exact hi i r
    · intro h
      simp [requirements] at h
    · intro h
      simp [requirements] at h

omit [∀ i, DecidableEq (Θ i)] [DecidableEq F] in
/-- The compiler objective on a mechanism is exactly its raw profile-weighted revenue. No sign,
normalization or support condition on the weights is needed for this equality. -/
theorem objective_eq (v : ∀ i, Θ i → F → ℝ) (p : Profile Θ → ℝ)
    (m : FiniteRevenueProgram.Mechanism Θ F) :
    objective (data v p) (fun r => (m r).1.weights) (fun r => (m r).2) =
      FiniteRevenueProgram.expectedRevenue p m := by
  simp [objective, data, FiniteRevenueProgram.expectedRevenue, Finset.mul_sum]

/-- An accepted zero-gap canonical certificate produces an ex-post feasible mechanism realizing
all decoded primal coordinates. Its weighted revenue equals the rational dual value and bounds
every real ex-post feasible mechanism. The profile weights are arbitrary; this is expected
revenue when they are a nonnegative normalized joint prior. Charges remain unrestricted signed
reals, including at zero-weight profiles. No optimizer or rational-competitor premise is used. -/
theorem exists_optimal_of_checks_zero (v : ∀ i, Θ i → F → ℚ) (p : Profile Θ → ℚ)
    {rows cols : ℕ} (eR : Row Θ F ≃ Fin rows) (eC : Col Θ F ≃ Fin cols)
    (x : Fin cols → ℚ) (y : Fin rows → ℚ)
    (h : RationalLPCertificate.checksLPGap rows cols
      (finMatrix requirements (data v p) eR eC) (finRhs requirements (data v p) eR)
      (finObjective (data v p) eC) x y 0 = true) :
    ∃ m : FiniteRevenueProgram.Mechanism Θ F,
      FiniteRevenueProgram.ExPostFeasible (fun i s o => (v i s o : ℝ))
        (FiniteRevenueProgram.ofMechanism m) ∧
      (∀ r o, (m r).1.weights o = decodeQ (realPoint eC x) r o) ∧
      (∀ r i, (m r).2 i = decodeT (realPoint eC x) r i) ∧
      FiniteRevenueProgram.expectedRevenue (fun r => (p r : ℝ)) m =
        ((finRhs requirements (data v p) eR ⬝ᵥ y : ℚ) : ℝ) ∧
      ∀ m' : FiniteRevenueProgram.Mechanism Θ F,
        FiniteRevenueProgram.ExPostFeasible (fun i s o => (v i s o : ℝ))
          (FiniteRevenueProgram.ofMechanism m') →
        FiniteRevenueProgram.expectedRevenue (fun r => (p r : ℝ)) m' ≤
          FiniteRevenueProgram.expectedRevenue (fun r => (p r : ℝ)) m := by
  let I := data v p
  let vr := fun i s o => (v i s o : ℝ)
  let pr := fun r => (p r : ℝ)
  obtain ⟨hraw, hvalue⟩ := primal_of_checks requirements I eR eC x y 0 h
  have hmap : I.map (Rat.castHom ℝ) = data vr pr := by
    simp [I, data, vr, pr, Instance.map]
  rw [hmap] at hraw hvalue
  let m : FiniteRevenueProgram.Mechanism Θ F :=
    FiniteSynthesis.ruleOfRows (decodeQ (realPoint eC x)) (decodeT (realPoint eC x))
      hraw.nonneg hraw.sum_eq_one
  have hq : (fun r o => (m r).1.weights o) = decodeQ (realPoint eC x) := by
    funext r o
    exact Convexity.StdSimplex.ofWeights_weights _ (hraw.nonneg r) (hraw.sum_eq_one r) o
  have ht : (fun r => (m r).2) = decodeT (realPoint eC x) := rfl
  have hm : FiniteRevenueProgram.ExPostFeasible vr (FiniteRevenueProgram.ofMechanism m) := by
    apply (feasible_iff vr pr m).mp
    simpa only [hq, ht] using hraw
  have heq := (optimalRule_of_checks_zero requirements I eR eC x y h).2
  have hrev : FiniteRevenueProgram.expectedRevenue pr m =
      ((finRhs requirements I eR ⬝ᵥ y : ℚ) : ℝ) := by
    rw [← objective_eq vr pr m, hq, ht, hvalue, heq]
  refine ⟨m, hm, fun r o => congrFun (congrFun hq r) o,
    fun r i => congrFun (congrFun ht r) i, hrev, ?_⟩
  intro m' hm'
  have hraw' := (feasible_iff vr pr m').mpr hm'
  rw [← hmap] at hraw'
  have hb := objective_le_dual_of_checks requirements I eR eC x y 0 h
    (fun r => (m' r).1.weights) (fun r => (m' r).2) hraw'
  rw [hmap, objective_eq vr pr m'] at hb
  exact hb.trans_eq hrev.symm

/-- Any accepted canonical certificate, at any gap budget, bounds the weighted revenue of every
real ex-post feasible mechanism by its rational dual value. It need not certify an optimum. -/
theorem revenue_le_dual_of_checks (v : ∀ i, Θ i → F → ℚ) (p : Profile Θ → ℚ)
    {rows cols : ℕ} (eR : Row Θ F ≃ Fin rows) (eC : Col Θ F ≃ Fin cols)
    (x : Fin cols → ℚ) (y : Fin rows → ℚ) (ε : ℚ)
    (h : RationalLPCertificate.checksLPGap rows cols
      (finMatrix requirements (data v p) eR eC) (finRhs requirements (data v p) eR)
      (finObjective (data v p) eC) x y ε = true)
    (m : FiniteRevenueProgram.Mechanism Θ F)
    (hm : FiniteRevenueProgram.ExPostFeasible (fun i s o => (v i s o : ℝ))
      (FiniteRevenueProgram.ofMechanism m)) :
    FiniteRevenueProgram.expectedRevenue (fun r => (p r : ℝ)) m ≤
      ((finRhs requirements (data v p) eR ⬝ᵥ y : ℚ) : ℝ) := by
  have hmap : (data v p).map (Rat.castHom ℝ) =
      data (fun i s o => (v i s o : ℝ)) (fun r => (p r : ℝ)) := by
    simp [data, Instance.map]
  have hf := (feasible_iff (fun i s o => (v i s o : ℝ)) (fun r => (p r : ℝ)) m).mpr hm
  rw [← hmap] at hf
  have hb := objective_le_dual_of_checks requirements (data v p) eR eC x y ε h
    (fun r => (m r).1.weights) (fun r => (m r).2) hf
  rwa [hmap, objective_eq] at hb

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP.Revenue
