/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.ConcreteSecurity

/-!
# Concrete security and asymptotic reductions
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u

/-- **Asymptotic security from concrete reductions.** For each pair of polynomial source
budgets, a reduction sends every adversary within the fixed machine's time deadline and the
query cap for each oracle kind to an adversary within polynomial target budgets. Its exact
advantage loss is a monotone function `f n`. If the target experiments satisfy concrete security
at those budgets with error `ε n`, and both `ε` and the resulting loss `fun n => f n (ε n)` are
negligible, every admissible source family with polynomial time and query bounds has negligible
distinguishing advantage. The target budgets and negligible error may depend on both source
polynomials.

`ConcretelySecure` bounds the absolute difference of the experiments' probabilities of returning
`true`. `QueryKindBounded` counts queries of one kind along every execution path; private draws
consume no query budget. For query-only code with one kind, `concrete_one_kind_embed` identifies
this cap with `FreeM.IsQueryBounded`. Running time is supplied by the fixed machine model on the
same adversaries passed to the experiments.

Sources: M. Bellare, A. Desai, E. Jokipii, and P. Rogaway, *A Concrete Security Treatment of
Symmetric Encryption*, FOCS 1997, Sections 2–3; D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, 2023, Sections 2.3.2–2.3.3. This statement uses query counts
rather than bit-length budgets and worst-case polynomial deadlines. Monotonicity permits
substituting the target advantage bound; negligibility of the exact loss is required explicitly.
-/
theorem_wanted concreteSecurity_of_reduction
    {Adv Bdv Kind TargetKind Result TargetResult : ℕ → Type*}
    {Sig TargetSig : ℕ → PFunctor.{u, u}}
    {Samples TargetSamples : ℕ → SampleFam.{u}}
    [∀ n, DecidableEq (Kind n)] [∀ n, DecidableEq (TargetKind n)]
    (G₀ G₁ : (n : ℕ) → Adv n → PMF Bool)
    (H₀ H₁ : (n : ℕ) → Bdv n → PMF Bool)
    (runsWithin : (n : ℕ) → Adv n → ℕ → Prop)
    (targetTime : (n : ℕ) → Bdv n → ℕ → Prop)
    (code : (n : ℕ) → Adv n → (WithSample (Samples n) (Sig n)).FreeM (Result n))
    (targetCode : (n : ℕ) → Bdv n →
      (WithSample (TargetSamples n) (TargetSig n)).FreeM (TargetResult n))
    (kind : (n : ℕ) → (Sig n).A → Kind n)
    (targetKind : (n : ℕ) → (TargetSig n).A → TargetKind n)
    (Admissible : ((n : ℕ) → Adv n) → Prop)
    (red : (n : ℕ) → Adv n → Bdv n) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Monotone (f n))
    (timeBudget queryBudget : Polynomial ℕ → Polynomial ℕ → Polynomial ℕ)
    (hresources : ∀ (pt pq : Polynomial ℕ) n a,
      runsWithin n a (pt.eval n) →
      (∀ k, QueryKindBounded (kind n) k (pq.eval n) (code n a)) →
      targetTime n (red n a) ((timeBudget pt pq).eval n) ∧
        ∀ k, QueryKindBounded (targetKind n) k ((queryBudget pt pq).eval n)
          (targetCode n (red n a)))
    (hadv : ∀ (pt pq : Polynomial ℕ) n a,
      runsWithin n a (pt.eval n) →
      (∀ k, QueryKindBounded (kind n) k (pq.eval n) (code n a)) →
      advantage (G₀ n a) (G₁ n a) ≤ f n (advantage (H₀ n (red n a)) (H₁ n (red n a))))
    (hconcrete : ∀ pt pq : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      NegligibleAdv ε ∧ NegligibleAdv (fun n => f n (ε n)) ∧
        ∀ n, ConcretelySecure (H₀ n) (H₁ n) (targetTime n) (targetCode n) (targetKind n)
          ((timeBudget pt pq).eval n) ((queryBudget pt pq).eval n) (ε n))
    (htime : ∀ a, Admissible a →
      ∃ pt : Polynomial ℕ, ∀ n, runsWithin n (a n) (pt.eval n))
    (hquery : ∀ a, Admissible a →
      PolyQueryBounded (fun n q a => ∀ k, QueryKindBounded (kind n) k q (code n a)) a) :
    AsymptoticallySecure (fun n a => advantage (G₀ n a) (G₁ n a)) Admissible

end Cslib.Crypto.Framework

end
