/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Binned logarithmic score and linear-pool ensembles

A forecasting target takes values in one of finitely many bins `{1, …, B}` (for
example peak week, or binned peak incidence). A forecast is a probability vector
`p = (p_1, …, p_B)` with `p_b ≥ 0` and `∑_b p_b = 1`. If the observed outcome
falls in bin `o`, the logarithmic score of the forecast is `log p_o` (equal to
`-∞` if `p_o = 0`), and over `n` forecasts with observed bins `o_1, …, o_n` the
average score is `S_n = (1/n) ∑_i log p^{(i)}_{o_i}`. The null forecast assigns
`1/B` to every bin and scores `-log B`. An equal-weight ensemble (linear pool)
of forecasts `p^{(1)}, …, p^{(J)}` is `p̄ = (1/J) ∑_j p^{(j)}`.

The Proposition states strict propriety of the logarithmic score (the expected
score `∑_b q_b log p_b` under the outcome distribution `q` is uniquely maximized
by `p = q`, with shortfall equal to the Kullback–Leibler divergence `KL(q ‖ p)`)
and the linear-pool advantage (for every outcome `o`,
`log p̄_o ≥ (1/J) ∑_j log p^{(j)}_o`, so the ensemble's average score is at least
the mean of its members' average scores, and `p̄_o > 0` whenever any member gives
the outcome positive probability, so the ensemble never scores `-∞` unless all
members do).

Encoding notes. Bins are `Fin B`. `elog` is the extended log score, `⊥` (`-∞`)
at vanishing probability. `expectedScoreE` and `klDivergenceE` take values in
`EReal`, where `0 * ⊥ = 0` makes zero-weight terms contribute `0`; the KL
divergence is `⊤` (`+∞`) exactly when some bin with positive `q` has `p = 0`.
The `Real`-valued `expectedScore` and `klDivergence` use `Real.log`
(`log 0 = 0`) under the support hypothesis `∀ b, 0 < q b → 0 < p b`, which covers
every forecast with a finite expected score, including `p = q`. Forecasts
putting zero probability where `q` is positive score `-∞` and have infinite KL
divergence; the `EReal` clauses cover them, since `Real.log` cannot express
`-∞`. `0 ≤ KL(q ‖ p)` is the instance
`Chemistry.FiniteEnsembles.sum_mul_log_div_nonneg` of Gibbs' inequality.

Source: M. A. Johansson, K. M. Apfeldorf, S. Dobson, et al., "An open challenge
to advance probabilistic forecasting for dengue epidemics", Proc. Natl. Acad.
Sci. USA 116 (2019), Materials and Methods ("Evaluation") and Results,
https://doi.org/10.1073/pnas.1909865116.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.LogSum
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.EReal.BigOperators

@[expose] public section

namespace WantedExt.Biology.BinnedLogScoreWanted

/-- The linear pool (equal-weight ensemble) of the member forecasts `ps`: the forecast
assigning the mean probability `(∑ j, ps j b) / J` to each bin `b`. -/
noncomputable def linearPool {B J : ℕ} (ps : Fin J → Fin B → ℝ) : Fin B → ℝ :=
  fun b => (∑ j, ps j b) / (J : ℝ)

/-- The `Real`-valued expected logarithmic score `∑ b, q b * log (p b)` of the forecast
`p` when the outcome is distributed according to `q` (correct under the support
hypothesis `∀ b, 0 < q b → 0 < p b`). -/
noncomputable def expectedScore {B : ℕ} (q p : Fin B → ℝ) : ℝ :=
  ∑ b, q b * Real.log (p b)

/-- The `Real`-valued Kullback–Leibler divergence `∑ b, q b * log (q b / p b)` of the
forecast `p` from the outcome distribution `q`, in nats (correct under the support
hypothesis `∀ b, 0 < q b → 0 < p b`). -/
noncomputable def klDivergence {B : ℕ} (q p : Fin B → ℝ) : ℝ :=
  ∑ b, q b * Real.log (q b / p b)

/-- The extended logarithmic score: `log x` for `0 < x`, `⊥` (`-∞`) otherwise. -/
noncomputable def elog (x : ℝ) : EReal :=
  if 0 < x then (Real.log x : EReal) else ⊥

/-- The `EReal`-valued expected logarithmic score `∑ b, (q b) * elog (p b)` of the
forecast `p` under the outcome distribution `q`. Zero-weight terms contribute `0`
via `0 * ⊥ = 0`; the score is `⊥` exactly when some bin with positive `q` has
`p = 0`. -/
noncomputable def expectedScoreE {B : ℕ} (q p : Fin B → ℝ) : EReal :=
  ∑ b, (q b : EReal) * elog (p b)

/-- The `EReal`-valued Kullback–Leibler divergence
`∑ b, (q b) * (elog (q b) - elog (p b))` of the forecast `p` from the outcome
distribution `q`, in nats. It is `⊤` (`+∞`) exactly when some bin with positive
`q` has `p = 0`. -/
noncomputable def klDivergenceE {B : ℕ} (q p : Fin B → ℝ) : EReal :=
  ∑ b, (q b : EReal) * (elog (q b) - elog (p b))

/-- The `EReal`-valued average logarithmic score `(∑ i, elog (fs i (os i))) / n`
of the `n` forecasts `fs` at the observed bins `os`. It is `⊥` when any occasion
scores `-∞`. -/
noncomputable def avgScoreE {B n : ℕ} (fs : Fin n → Fin B → ℝ) (os : Fin n → Fin B) : EReal :=
  (∑ i, elog (fs i (os i))) / ((n : ℝ) : EReal)

/-- **Strict propriety of the binned logarithmic score and the linear-pool advantage.**
Let forecasts be probability vectors over `B ≥ 1` bins. For a forecast `p` with the
support condition `∀ b, 0 < q b → 0 < p b`, the `Real`-valued expected score falls
short of the expected score of `q` itself by exactly `KL(q ‖ p) ≥ 0`, so `p = q`
is the unique maximizer among such forecasts. Over all nonnegative normalized
forecasts `pAll`, the `EReal`-valued expected score and KL divergence satisfy the
same shortfall identity, nonnegativity and unique-maximizer equivalence, with
`-∞` scores and `+∞` KL divergence where the support fails. For an ensemble of
`J ≥ 1` forecasts and every outcome `o`, the extended log score of the linear pool
is at least the mean of its members' extended log scores, the pool stays positive
whenever any member does, the pool scores `-∞` exactly when all members assign
zero probability, and over `n ≥ 1` occasions the pool's extended average score is
at least the mean of its members' extended average scores.

Source: M. A. Johansson et al., Proc. Natl. Acad. Sci. USA 116 (2019),
"An open challenge to advance probabilistic forecasting for dengue epidemics",
Materials and Methods ("Evaluation") and Results,
https://doi.org/10.1073/pnas.1909865116. -/
theorem_wanted binnedLogScore_propriety_ensembleAdvantage
    {B : ℕ} (hB : 0 < B)
    {J : ℕ} (hJ : 0 < J)
    {n : ℕ} (hn : 0 < n)
    (q : Fin B → ℝ) (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1)
    (p : Fin B → ℝ) (hp0 : ∀ b, 0 ≤ p b)
    (hpq : ∀ b, 0 < q b → 0 < p b) (hp1 : ∑ b, p b = 1)
    (pAll : Fin B → ℝ) (hpAll0 : ∀ b, 0 ≤ pAll b) (hpAll1 : ∑ b, pAll b = 1)
    (ps : Fin J → Fin B → ℝ) (hps : ∀ j b, 0 ≤ ps j b) (hps1 : ∀ j, ∑ b, ps j b = 1)
    (fs : Fin n → Fin J → Fin B → ℝ) (hfs : ∀ i j b, 0 ≤ fs i j b)
    (hfs1 : ∀ i j, ∑ b, fs i j b = 1)
    (o : Fin B) (os : Fin n → Fin B) :
    (expectedScore q q - expectedScore q p = klDivergence q p)
      ∧ (expectedScore q p = expectedScore q q ↔ p = q)
      ∧ 0 ≤ klDivergence q p
      ∧ (expectedScoreE q q - expectedScoreE q pAll = klDivergenceE q pAll)
      ∧ (expectedScoreE q pAll = expectedScoreE q q ↔ pAll = q)
      ∧ (0 : EReal) ≤ klDivergenceE q pAll
      ∧ ((∑ j, elog (ps j o)) / ((J : ℝ) : EReal) ≤ elog (linearPool ps o))
      ∧ ((∃ j, 0 < ps j o) → 0 < linearPool ps o)
      ∧ (elog (linearPool ps o) = (⊥ : EReal) ↔ ∀ j, ps j o = 0)
      ∧ ((∑ j, avgScoreE (fun i => fs i j) os) / ((J : ℝ) : EReal)
          ≤ avgScoreE (fun i => linearPool (fs i)) os)

end WantedExt.Biology.BinnedLogScoreWanted
