/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CoarsenedSignalEquilibrium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarsened signals make high-signal treatment a Markov perfect equilibrium

In the coarsened antibiotic-treatment game (`DichotomousGame`) with `α > 0`, `r1 < r2`, `M ≥ 1`,
`0 < F(T) < 1` and `0 ≤ pL < T ≤ pH ≤ 1`, the symmetric profile in which both physicians treat
only high-signal patients in every E-state is Markov perfect exactly when the posterior gap is at
least the prior probability of infection, `pH - pL ≥ P(B)` (`highOnlyProfile_isMarkovPerfect_iff`).

## Main results

* `highOnlyProfile_isMarkovPerfect_iff`: the theorem.

## Implementation notes

Write `F` for `F T`, `c = α (r2 - r1)` and `v` for a physician's value under the high-signal
profile. With both physicians treating only high-signal patients, the recursion step at E-state
`k` is `(pH k c + 2 F v₁ + (1 - F) v₂) / (1 + F)`; when one physician treats everyone instead, his
step is `P(B) k c + F v₁ + (1 - F) v₂`. The first exceeds the second by
`F (k c (F pH - (1 + F) pL) + (1 - F) (v₁ - v₂)) / (1 + F)`; that this is nonnegative is the
source's Eq. (16).

The value `v` does not decrease with the E-state, by induction on the differences
`d n = v (n + 1) - v n`, which satisfy `(1 + F) d (n + 1) = pH (n + 2) c - (1 - F) d n` and stay in
`[0, pH (n + 1) c / (1 + F)]`, a non-strict form of the source's Claim 8. So when
`(1 + F) pL ≤ F pH`, which is `pH - pL ≥ P(B)`, a single-stage deviation never gains. Since the
recursion step is monotone in the continuation values, induction on the E-state then bounds the
value of every deviation to a stationary Markov rule, not only of single-stage deviations, by `v`.
When `(1 + F) pL > F pH`, treating everyone gains at E-state `1`, where both continuation values
are `0`.

## References

* M. Diamant, S. Baruch, E. Kassem, K. Muhsen, D. Samet, M. Leshno and U. Obolski, "A game
  theoretic approach reveals that discretizing clinical information can reduce antibiotic
  misuse", Nature Communications 12:1148 (2021), <https://doi.org/10.1038/s41467-021-21088-5>;
  Methods, Eqs. (11)–(17), Claim 8 and Theorem 9.
-/

public section

namespace Domains.Biology.Epidemiology.CoarsenedSignalEquilibrium

variable (G : DichotomousGame)

-- The recursion step when both physicians treat only high-signal patients.
private noncomputable def hStep (k : ℕ) (v₁ v₂ : ℝ) : ℝ :=
  (G.pH * k * (G.α * (G.r2 - G.r1)) + 2 * G.F G.T * v₁ + (1 - G.F G.T) * v₂) / (1 + G.F G.T)

-- The recursion step of a physician who treats everyone while the other treats only
-- high-signal patients.
private noncomputable def aStep (k : ℕ) (v₁ v₂ : ℝ) : ℝ :=
  priorProb G * k * (G.α * (G.r2 - G.r1)) + G.F G.T * v₁ + (1 - G.F G.T) * v₂

private theorem treatProb_of_highOnly {σ : Fin 2 → ℕ → TreatRule} {i : Fin 2} {k : ℕ}
    (h : σ i k = .highOnly) : treatProb G σ i k = 1 - G.F G.T := by
  simp [treatProb, h]

private theorem treatProb_of_treatAll {σ : Fin 2 → ℕ → TreatRule} {i : Fin 2} {k : ℕ}
    (h : σ i k = .treatAll) : treatProb G σ i k = 1 := by
  simp [treatProb, h]

private theorem treatPost_of_highOnly {σ : Fin 2 → ℕ → TreatRule} {i : Fin 2} {k : ℕ}
    (h : σ i k = .highOnly) : treatPost G σ i k = G.pH := by
  simp [treatPost, h]

private theorem treatPost_of_treatAll {σ : Fin 2 → ℕ → TreatRule} {i : Fin 2} {k : ℕ}
    (h : σ i k = .treatAll) : treatPost G σ i k = priorProb G := by
  simp [treatPost, h]

-- With both physicians treating only high-signal patients, the recursion step is `hStep`.
private theorem bellmanStep_of_highOnly (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1)
    {σ : Fin 2 → ℕ → TreatRule} {i : Fin 2} {k : ℕ} {v₁ v₂ : ℝ}
    (h0 : σ 0 k = .highOnly) (h1 : σ 1 k = .highOnly) :
    bellmanStep G σ i k v₁ v₂ = hStep G k v₁ v₂ := by
  have hi : σ i k = .highOnly := by fin_cases i <;> assumption
  have hden : (1 - G.F G.T) * (1 + G.F G.T) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  simp only [bellmanStep, immediate, probOne, probBoth, probNone, treatProb_of_highOnly G h0,
    treatProb_of_highOnly G h1, treatProb_of_highOnly G hi, treatPost_of_highOnly G hi, hStep]
  have hden' : 1 - (1 - (1 - G.F G.T)) * (1 - (1 - G.F G.T)) = (1 - G.F G.T) * (1 + G.F G.T) := by
    ring
  rw [hden', div_eq_div_iff hden (by linarith)]
  ring

-- Physician `0` treating everyone against a high-signal physician `1` has the step `aStep`,
private theorem bellmanStep_zero_of_treatAll {σ : Fin 2 → ℕ → TreatRule} {k : ℕ} {v₁ v₂ : ℝ}
    (h0 : σ 0 k = .treatAll) (h1 : σ 1 k = .highOnly) :
    bellmanStep G σ 0 k v₁ v₂ = aStep G k v₁ v₂ := by
  simp only [bellmanStep, immediate, probOne, probBoth, probNone, treatProb_of_treatAll G h0,
    treatProb_of_highOnly G h1, treatPost_of_treatAll G h0, aStep]
  ring

-- and so does physician `1` against a high-signal physician `0`.
private theorem bellmanStep_one_of_treatAll {σ : Fin 2 → ℕ → TreatRule} {k : ℕ} {v₁ v₂ : ℝ}
    (h0 : σ 0 k = .highOnly) (h1 : σ 1 k = .treatAll) :
    bellmanStep G σ 1 k v₁ v₂ = aStep G k v₁ v₂ := by
  simp only [bellmanStep, immediate, probOne, probBoth, probNone, treatProb_of_treatAll G h1,
    treatProb_of_highOnly G h0, treatPost_of_treatAll G h1, aStep]
  ring

-- The values under the high-signal profile follow `hStep`.
private theorem totalValue_highOnly_one (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1) (i : Fin 2) :
    totalValue G highOnlyProfile i 1 = hStep G 1 0 0 := by
  simp only [totalValue]
  exact bellmanStep_of_highOnly G hF0 hF1 rfl rfl

private theorem totalValue_highOnly_add_two (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1) (i : Fin 2)
    (n : ℕ) : totalValue G highOnlyProfile i (n + 2) =
      hStep G (n + 2) (totalValue G highOnlyProfile i (n + 1))
        (totalValue G highOnlyProfile i n) := by
  rw [totalValue]
  exact bellmanStep_of_highOnly G hF0 hF1 rfl rfl

-- The value under the high-signal profile increases with the E-state: its differences stay in
-- `[0, pH (n + 1) c / (1 + F)]`.
private theorem totalValue_highOnly_diff (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1)
    (hc : 0 < G.α * (G.r2 - G.r1)) (hpH : 0 ≤ G.pH) (i : Fin 2) (n : ℕ) :
    0 ≤ totalValue G highOnlyProfile i (n + 1) - totalValue G highOnlyProfile i n ∧
      (1 + G.F G.T) * (totalValue G highOnlyProfile i (n + 1) - totalValue G highOnlyProfile i n)
        ≤ G.pH * (n + 1) * (G.α * (G.r2 - G.r1)) := by
  set c := G.α * (G.r2 - G.r1) with hc_def
  set F := G.F G.T with hF_def
  have hF' : 0 < 1 + F := by linarith
  induction n with
  | zero =>
    rw [totalValue_highOnly_one G hF0 hF1]
    simp only [totalValue, hStep]
    rw [← hc_def, ← hF_def]
    constructor
    · have : 0 ≤ G.pH * (1 : ℕ) * c := by positivity
      simp only [mul_zero, add_zero, sub_zero]
      positivity
    · simp only [mul_zero, add_zero, sub_zero, Nat.cast_one, Nat.cast_zero, zero_add]
      rw [mul_div_cancel₀ _ hF'.ne']
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rw [show n + 1 + 1 = n + 2 from rfl, totalValue_highOnly_add_two G hF0 hF1 i n]
    simp only [hStep]
    rw [← hc_def, ← hF_def]
    set a := totalValue G highOnlyProfile i (n + 1)
    set b := totalValue G highOnlyProfile i n
    have key : (G.pH * ((n + 2 : ℕ) : ℝ) * c + 2 * F * a + (1 - F) * b) / (1 + F) - a =
        (G.pH * ((n + 2 : ℕ) : ℝ) * c - (1 - F) * (a - b)) / (1 + F) := by
      field_simp
      ring
    rw [key]
    have hpc : 0 ≤ G.pH * c := mul_nonneg hpH hc.le
    push_cast at ih1 ⊢
    constructor
    · apply div_nonneg _ hF'.le
      nlinarith
    · rw [mul_div_cancel₀ _ hF'.ne']
      nlinarith

-- A one-stage deviation of physician `i` from the high-signal profile, against continuation
-- values `v₁ ≥ v₂` above the deviation's own, does not beat the high-signal step when
-- `(1 + F) pL ≤ F pH`.
private theorem bellmanStep_update_le (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1)
    (hc : 0 < G.α * (G.r2 - G.r1)) (hcond : (1 + G.F G.T) * G.pL ≤ G.F G.T * G.pH)
    (i : Fin 2) (t : ℕ → TreatRule) (k : ℕ) {w₁ w₂ v₁ v₂ : ℝ} (h₁ : w₁ ≤ v₁) (h₂ : w₂ ≤ v₂)
    (h₂₁ : v₂ ≤ v₁) :
    bellmanStep G (Function.update highOnlyProfile i t) i k w₁ w₂ ≤ hStep G k v₁ v₂ := by
  have hF' : 0 < 1 + G.F G.T := by linarith
  -- the high-signal step is monotone in the continuation values
  have hmono : hStep G k w₁ w₂ ≤ hStep G k v₁ v₂ := by
    unfold hStep
    apply div_le_div_of_nonneg_right _ hF'.le
    nlinarith
  -- treating everyone does not beat it
  have hdev : aStep G k w₁ w₂ ≤ hStep G k v₁ v₂ := by
    have haw : aStep G k w₁ w₂ ≤ aStep G k v₁ v₂ := by
      unfold aStep
      nlinarith
    refine haw.trans ?_
    unfold aStep hStep priorProb
    rw [le_div_iff₀ hF']
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkc : 0 ≤ (k : ℝ) * (G.α * (G.r2 - G.r1)) := mul_nonneg hk hc.le
    nlinarith [mul_nonneg hkc (sub_nonneg.2 hcond), mul_nonneg hF0.le (sub_nonneg.2 h₂₁),
      mul_nonneg (mul_nonneg hF0.le (sub_nonneg.2 hF1.le)) (sub_nonneg.2 h₂₁)]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    have h1 : Function.update highOnlyProfile 0 t 1 k = .highOnly := by
      rw [Function.update_of_ne (by decide)]
      rfl
    rcases ht : t k
    · rw [bellmanStep_zero_of_treatAll G (by rw [Function.update_self, ht]) h1]
      exact hdev
    · rw [bellmanStep_of_highOnly G hF0 hF1 (by rw [Function.update_self, ht]) h1]
      exact hmono
  · simp only [Fin.mk_one, Fin.isValue]
    have h0 : Function.update highOnlyProfile 1 t 0 k = .highOnly := by
      rw [Function.update_of_ne (by decide)]
      rfl
    rcases ht : t k
    · rw [bellmanStep_one_of_treatAll G h0 (by rw [Function.update_self, ht])]
      exact hdev
    · rw [bellmanStep_of_highOnly G hF0 hF1 h0 (by rw [Function.update_self, ht])]
      exact hmono

-- When `(1 + F) pL ≤ F pH`, no deviation of a physician to another stationary Markov rule raises
-- his value at any E-state.
private theorem totalValue_update_le (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1)
    (hc : 0 < G.α * (G.r2 - G.r1)) (hpH : 0 ≤ G.pH)
    (hcond : (1 + G.F G.T) * G.pL ≤ G.F G.T * G.pH) (i : Fin 2) (t : ℕ → TreatRule) (n : ℕ) :
    totalValue G (Function.update highOnlyProfile i t) i n ≤ totalValue G highOnlyProfile i n ∧
      totalValue G (Function.update highOnlyProfile i t) i (n + 1) ≤
        totalValue G highOnlyProfile i (n + 1) := by
  induction n with
  | zero =>
    refine ⟨le_refl _, ?_⟩
    rw [totalValue_highOnly_one G hF0 hF1]
    simp only [totalValue]
    exact bellmanStep_update_le G hF0 hF1 hc hcond i t 1 le_rfl le_rfl le_rfl
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 from rfl, totalValue_highOnly_add_two G hF0 hF1 i n, totalValue]
    exact bellmanStep_update_le G hF0 hF1 hc hcond i t (n + 2) ih.2 ih.1
      (sub_nonneg.1 (totalValue_highOnly_diff G hF0 hF1 hc hpH i n).1)

-- When `(1 + F) pL > F pH`, physician `0` gains at E-state `1` by treating everyone.
private theorem value_one_lt_treatAll (hF0 : 0 < G.F G.T) (hF1 : G.F G.T < 1)
    (hc : 0 < G.α * (G.r2 - G.r1)) (hcond : G.F G.T * G.pH < (1 + G.F G.T) * G.pL) :
    (continuationGame G 1).payoff 0 highOnlyProfile <
      (continuationGame G 1).payoff 0 (Function.update highOnlyProfile 0 fun _ => .treatAll) := by
  have hF' : 0 < 1 + G.F G.T := by linarith
  change totalValue G highOnlyProfile 0 1 <
    totalValue G (Function.update highOnlyProfile 0 fun _ => .treatAll) 0 1
  rw [totalValue_highOnly_one G hF0 hF1]
  simp only [totalValue]
  rw [bellmanStep_zero_of_treatAll G (by rw [Function.update_self])
    (by rw [Function.update_of_ne (by decide)]; rfl)]
  unfold hStep aStep priorProb
  rw [div_lt_iff₀ hF']
  push_cast
  nlinarith [mul_pos hc (mul_pos hF0 (sub_pos.2 hcond))]

-- The hypothesis `pH ≤ 1` belongs to the statement and is kept, although the proof does not use
-- it. The unused-variables linter is off for this reason.
set_option linter.unusedVariables false in
/-- **Coarsened signals make high-signal treatment a Markov perfect equilibrium.** Under
the dichotomous signal, the symmetric profile in which both physicians treat only
high-signal patients in every E-state is a Markov perfect equilibrium if and only if the
gap between the two posteriors is at least the prior probability of infection,
`pH - pL ≥ P(B)`. The condition involves only the information structure (`pH`, `pL`,
`F T`), not the utilities, the effectiveness levels or the depletion rate. The hypotheses are
`α > 0`, `r1 < r2`, `M ≥ 1`, `0 < F(T) < 1`, and `0 ≤ pL < T ≤ pH ≤ 1` for the posteriors, which
the source obtains as the conditional expectations `E[p | p ≥ T]` and `E[p | p < T]` of a
strictly positive continuous density on `[0,1]`.

Sources: M. Diamant, S. Baruch, E. Kassem, K. Muhsen, D. Samet, M. Leshno, U. Obolski,
"A game theoretic approach reveals that discretizing clinical information can reduce
antibiotic misuse", Nature Communications 12:1148 (2021), Methods (model, Eqs (4)–(5),
(11)–(17)), Theorem 9 and Claim 8,
https://doi.org/10.1038/s41467-021-21088-5, PMCID PMC7895914. -/
theorem highOnlyProfile_isMarkovPerfect_iff (G : DichotomousGame) (M : ℕ)
    (hα : 0 < G.α) (hr : G.r1 < G.r2) (hM : 1 ≤ M)
    (hq0 : 0 < G.F G.T) (hq1 : G.F G.T < 1)
    (hpL : 0 ≤ G.pL) (hLT : G.pL < G.T) (hTH : G.T ≤ G.pH) (hpH1 : G.pH ≤ 1) :
    IsMarkovPerfect G M highOnlyProfile ↔ G.pH - G.pL ≥ priorProb G := by
  have hc : 0 < G.α * (G.r2 - G.r1) := mul_pos hα (sub_pos.2 hr)
  have hpH : 0 ≤ G.pH := hpL.trans (hLT.le.trans hTH)
  have hcond : G.pH - G.pL ≥ priorProb G ↔ (1 + G.F G.T) * G.pL ≤ G.F G.T * G.pH := by
    unfold priorProb
    constructor <;> intro h <;> linarith
  rw [hcond]
  constructor
  · intro h
    by_contra hlt
    have hk := (MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le _ _).1
      (h ⟨1, Nat.lt_succ_of_le hM⟩) 0 fun _ => .treatAll
    exact absurd hk (not_le.2 (value_one_lt_treatAll G hq0 hq1 hc (not_le.1 hlt)))
  · intro h k
    rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
    intro i t
    exact (totalValue_update_le G hq0 hq1 hc hpH h i t k.val).1

end Domains.Biology.Epidemiology.CoarsenedSignalEquilibrium
