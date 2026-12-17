/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.IdenticalUntilBad

@[expose] public section

namespace Cslib.Crypto.Framework.LazySampling

open scoped ENNReal

/-- A sequence of states `s₀ = s 0, …, s n` (a function `Fin (n + 1) → σ`) such that for every
`i < n` the state `s i` is not in `Bad` and some query `x` and answer `y` satisfy
`(y, s (i + 1)) ∈ (H (s i) x).support`. The final state `s n` may lie in `Bad`. -/
def IsGoodQueryPath {σ X Y : Type*} (H : σ → X → PMF (Y × σ)) (Bad : Set σ)
    (s₀ : σ) {n : ℕ} (s : Fin (n + 1) → σ) : Prop :=
  s 0 = s₀ ∧ ∀ i : Fin n, s i.castSucc ∉ Bad ∧
    ∃ x y, (y, s i.succ) ∈ (H (s i.castSucc) x).support

/-- Fix the initial state `s₀`. Take the supremum of the sums of `δ` at the pre-query states
of all supported paths from `s₀` of at most `q` queries for which every pre-query state is
good. The final state may be bad, and the supremum is taken in the extended nonnegative reals:
`worstPathBound H Bad δ q s₀ = ⨆ n ≤ q, ⨆ s : Fin (n + 1) → σ, ⨆ (_ : IsGoodQueryPath H Bad s₀ s),
∑ i : Fin n, δ (s i.castSucc)`. -/
noncomputable def worstPathBound {σ X Y : Type*} (H : σ → X → PMF (Y × σ))
    (Bad : Set σ) (δ : σ → ℝ≥0∞) (q : ℕ) (s₀ : σ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : n ≤ q) (s : Fin (n + 1) → σ) (_ : IsGoodQueryPath H Bad s₀ s),
    ∑ i : Fin n, δ (s i.castSucc)

/-- A constant per-query bound accumulates to at most `q * δ`. -/
theorem worstPathBound_const_le {σ X Y : Type*} (H : σ → X → PMF (Y × σ))
    (Bad : Set σ) (δ : ℝ≥0∞) (q : ℕ) (s₀ : σ) :
    worstPathBound H Bad (fun _ => δ) q s₀ ≤ (q : ℝ≥0∞) * δ := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun s => iSup_le fun _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr

/-- If size grows by at most one per query from a good state, envelopes for the per-query bound at
sizes at most `size s₀ + i` give a sum of per-step bounds. No monotonicity of `δ`
is assumed. -/
theorem worstPathBound_le_sum_of_size {σ X Y : Type*} (H : σ → X → PMF (Y × σ))
    (Bad : Set σ) (δ : σ → ℝ≥0∞) (size : σ → ℕ)
    (hSize : ∀ s ∉ Bad, ∀ x p, p ∈ (H s x).support → size p.2 ≤ size s + 1)
    (q : ℕ) (s₀ : σ) (b : ℕ → ℝ≥0∞)
    (hEnvelope : ∀ i < q, ∀ s ∉ Bad, size s ≤ size s₀ + i → δ s ≤ b i) :
    worstPathBound H Bad δ q s₀ ≤ ∑ i ∈ Finset.range q, b i := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun s => iSup_le fun hp => ?_
  have hs : ∀ i : Fin (n + 1), size (s i) ≤ size s₀ + i.val := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hp.1]
    | succ i ih =>
      obtain ⟨hGood, x, y, hxy⟩ := hp.2 i
      exact (hSize (s i.castSucc) hGood x (y, s i.succ) hxy).trans
        (by simpa [Nat.add_assoc] using Nat.add_le_add_right ih 1)
  calc
    ∑ i : Fin n, δ (s i.castSucc) ≤ ∑ i : Fin n, b i.val := by
      apply Finset.sum_le_sum
      intro i _
      exact hEnvelope i.val (i.isLt.trans_le hn) (s i.castSucc) (hp.2 i).1
        (hs i.castSucc)
    _ = ∑ i ∈ Finset.range n, b i := Fin.sum_univ_eq_sum_range b n
    _ ≤ ∑ i ∈ Finset.range q, b i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => bot_le)

/-- **Accumulated bad-event probability over a query-bounded run.** Let `Bad` be
absorbing for a stateful oracle handler `H`. If every query from a good state `s`
enters `Bad` with probability at most `δ s`, then any oracle program making at most
`q` queries on every answer path, started in a good initial state `s₀`, ends in `Bad` with
probability at most the supremum of the sums of these bounds over supported prefixes
from `s₀` of at most `q` queries, with every pre-query state good.

The supported-prefix bound requires no size measure or finiteness assumption.
Both probabilities use the PMF's outer measure, which applies to every set of states.

Sources: Game-playing background: D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, v0.6 (2023), Theorem 4.7 (Difference Lemma); M. Bellare and
P. Rogaway, [full version of the EUROCRYPT 2006 paper](https://eprint.iacr.org/2004/331.pdf),
introduction (fundamental lemma of game playing). The cited difference lemmas bound
differences of outcome probabilities by bad-event probability; they do not state this
accumulation bound on bad-event probability. The supported-prefix supremum is the
formulation used here. -/
theorem_wanted accumulatedBadEventProbability {σ X Y α : Type*}
    (H : σ → X → PMF (Y × σ)) (Bad : Set σ)
    (hAbsorbing : IdenticalUntilBad Bad H H) (δ : σ → ℝ≥0∞)
    (hStep : ∀ s ∉ Bad, ∀ x, (H s x).toOuterMeasure (Prod.snd ⁻¹' Bad) ≤ δ s)
    (q : ℕ) (A : OracleComp X Y α) (hQueries : FreeM.IsQueryBounded q A)
    (s₀ : σ) (hInitial : s₀ ∉ Bad) :
    (runState H A s₀).toOuterMeasure (Prod.snd ⁻¹' Bad) ≤ worstPathBound H Bad δ q s₀

end Cslib.Crypto.Framework.LazySampling

end
