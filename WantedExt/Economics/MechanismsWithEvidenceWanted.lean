/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace WantedExt.Economics.MechanismsWithEvidenceWanted

open Finset BigOperators

def IsLottery {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

structure Setup (I : ℕ) (A : Type*) (T : Fin I → Type*) [Fintype A]
    [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (T i)] where
  numAgents_pos : 0 < I
  prior : ∀ i, T i → ℝ
  prior_pos : ∀ i t, 0 < prior i t
  sum_prior : ∀ i, ∑ t, prior i t = 1
  agentUtility : ∀ i, A → T i → ℝ
  baseUtility : A → ℝ
  principalWeight : ∀ i, T i → ℝ
  actionUtility : Fin I → A → ℝ
  typeScale : ∀ i, T i → ℝ
  simpleTypeDependence : ∀ i a t, agentUtility i a t = actionUtility i a * typeScale i t
  typeScale_ne_zero : ∀ i t, typeScale i t ≠ 0
  evidence : ∀ i, T i → Finset (Finset (T i))
  evidence_nonempty : ∀ i t, (evidence i t).Nonempty
  mem_evidence_iff : ∀ i t e, (∃ t', e ∈ evidence i t') → (t ∈ e ↔ e ∈ evidence i t)
  normal : ∀ i t, (evidence i t).inf' (evidence_nonempty i t) id ∈ evidence i t

abbrev Mechanism (I : ℕ) (A : Type*) (T : Fin I → Type*) [Fintype A]
    [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (T i)] :=
  { P : ((∀ i, T i) × (∀ i, Finset (T i))) → A → ℝ // ∀ x, IsLottery (P x) }

abbrev AgentStrategy (I : ℕ) (A : Type*) (T : Fin I → Type*) [Fintype A]
    [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (T i)] (S : Setup I A T) (i : Fin I) :=
  { σ : T i → (T i × Finset (T i)) → ℝ //
    ∀ t, IsLottery (σ t) ∧ ∀ t s e, 0 < σ t (s, e) → e ∈ S.evidence i t }

abbrev AgentBelief (I : ℕ) (A : Type*) (T : Fin I → Type*) [Fintype A]
    [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (T i)] (i : Fin I) :=
  { μ : (T i × Finset (T i)) → T i → ℝ // ∀ r, IsLottery (μ r) }

structure MechanismWithEvidenceDefs (I : ℕ) (A : Type*) (T : Fin I → Type*)
    [Fintype A] [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] (S : Setup I A T) where
  posTypes : ∀ i, Finset (T i)
  negTypes : ∀ i, Finset (T i)
  agentPayoff : ∀ i, A → T i → ℝ
  typeValue : ∀ i, T i → ℝ
  principalUtility : A → (∀ i, T i) → ℝ
  IsTypeIndependent : Prop
  minEvidence : ∀ i, T i → Finset (T i)
  allEvidence : ∀ i, Finset (Finset (T i))
  IsDeterministic : Mechanism I A T → Prop
  reportUtility :
    ∀ i, (∀ j, T j) → (∀ j, Finset (T j)) → T i → Mechanism I A T → ℝ
  IsIncentiveCompatible : Mechanism I A T → Prop
  IsRobustlyIncentiveCompatible : Mechanism I A T → Prop
  IsOptimal : Mechanism I A T → Prop
  agentDeviationPayoff : ∀ i, (∀ j, AgentStrategy I A T S j) → Mechanism I A T →
    T i → (T i × Finset (T i)) → ℝ
  IsEquilibrium : (∀ i, AgentStrategy I A T S i) → Mechanism I A T →
    (∀ i, AgentBelief I A T i) → Prop
  IsRobust : (∀ i, AgentStrategy I A T S i) → Mechanism I A T →
    (∀ i, AgentBelief I A T i) → Prop
  auxLo : ℝ
  auxHi : ℝ
  auxInterval : Set ℝ
  auxAgentPayoff : ∀ i, T i → ℝ → ℝ
  auxPrincipalPayoff : ∀ i, T i → ℝ → ℝ
  IsAuxEquilibrium :
    ∀ i, AgentStrategy I A T S i → ((T i × Finset (T i)) → ℝ) → Prop
  EssentiallyEquivalent : ∀ i, AgentStrategy I A T S i →
    ((T i × Finset (T i)) → ℝ) → AgentStrategy I A T S i →
    ((T i × Finset (T i)) → ℝ) → Prop
  IsEssentiallyUnique :
    ∀ i, AgentStrategy I A T S i → ((T i × Finset (T i)) → ℝ) → Prop

structure Defines (I : ℕ) (A : Type*) (T : Fin I → Type*) [Fintype A]
    [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (T i)] (S : Setup I A T)
    (d : MechanismWithEvidenceDefs I A T S) : Prop where
  posTypes_eq : d.posTypes =
    fun i => Finset.univ.filter (fun t => 0 < S.typeScale i t)
  negTypes_eq : d.negTypes = fun i => Finset.univ \ d.posTypes i
  agentPayoff_eq : d.agentPayoff = fun i a t =>
    if 0 < S.typeScale i t then S.actionUtility i a else -S.actionUtility i a
  typeValue_eq : d.typeValue =
    fun i t => S.typeScale i t * S.principalWeight i t
  principalUtility_eq : d.principalUtility = fun a t =>
    S.baseUtility a + ∑ i, S.actionUtility i a * d.typeValue i (t i)
  typeIndependent_iff : d.IsTypeIndependent ↔ ∀ i, d.negTypes i = ∅
  minEvidence_eq : d.minEvidence =
    fun i t => (S.evidence i t).inf' (S.evidence_nonempty i t) id
  allEvidence_eq : d.allEvidence =
    fun i => Finset.univ.biUnion (fun t => S.evidence i t)
  deterministic_iff : ∀ P : Mechanism I A T, d.IsDeterministic P ↔
    ∀ s e, (∀ j, e j ∈ d.allEvidence j) → ∃ a, P.val (s, e) a = 1
  reportUtility_eq : d.reportUtility = fun i s e t P =>
    ∑ a, P.val (s, e) a * d.agentPayoff i a t
  incentiveCompatible_iff : ∀ P : Mechanism I A T,
    d.IsIncentiveCompatible P ↔
      ∀ i (tTrue sRep : T i) (eRep : Finset (T i)),
        eRep ∈ S.evidence i tTrue →
          (∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = tTrue),
            (∏ j ∈ Finset.univ \ {i}, S.prior j (t j)) *
              d.reportUtility i t (fun j => d.minEvidence j (t j)) tTrue P) ≥
          (∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = tTrue),
            (∏ j ∈ Finset.univ \ {i}, S.prior j (t j)) *
              d.reportUtility i (Function.update t i sRep)
                (Function.update (fun j => d.minEvidence j (t j)) i eRep)
                tTrue P)
  robustlyIncentiveCompatible_iff : ∀ P : Mechanism I A T,
    d.IsRobustlyIncentiveCompatible P ↔
      ∀ i (tTrue sRep : T i) (eRep : Finset (T i)),
        eRep ∈ S.evidence i tTrue →
          ∀ (s : ∀ j, T j) (e : ∀ j, Finset (T j)),
            (∀ j, j ≠ i → e j ∈ d.allEvidence j) →
              d.reportUtility i (Function.update s i tTrue)
                (Function.update e i (d.minEvidence i tTrue)) tTrue P ≥
              d.reportUtility i (Function.update s i sRep)
                (Function.update e i eRep) tTrue P
  optimal_iff : ∀ P : Mechanism I A T, d.IsOptimal P ↔
    (d.IsIncentiveCompatible P ∧ ∀ Q : Mechanism I A T,
      d.IsIncentiveCompatible Q →
        (∑ t, (∏ i, S.prior i (t i)) *
          (∑ a, Q.val (t, fun j => d.minEvidence j (t j)) a *
            d.principalUtility a t)) ≤
        (∑ t, (∏ i, S.prior i (t i)) *
          (∑ a, P.val (t, fun j => d.minEvidence j (t j)) a *
            d.principalUtility a t)))
  agentDeviationPayoff_eq : d.agentDeviationPayoff = fun i σ σP tTrue rRep =>
    ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = tTrue),
      ∑ se ∈ Finset.univ.filter
        (fun se : (∀ j, T j) × (∀ j, Finset (T j)) =>
          se.1 i = rRep.1 ∧ se.2 i = rRep.2),
        (∏ j ∈ Finset.univ \ {i},
          S.prior j (t j) * (σ j).val (t j) (se.1 j, se.2 j)) *
          (∑ a, σP.val se a * d.agentPayoff i a tTrue)
  equilibrium_iff : ∀ (σ : ∀ i, AgentStrategy I A T S i)
    (σP : Mechanism I A T) (μ : ∀ i, AgentBelief I A T i),
    d.IsEquilibrium σ σP μ ↔
      (∀ i (tTrue : T i) (r : T i × Finset (T i)),
        0 < (σ i).val tTrue r →
          ∀ rRep : T i × Finset (T i),
            rRep.2 ∈ S.evidence i tTrue →
              d.agentDeviationPayoff i σ σP tTrue rRep ≤
                d.agentDeviationPayoff i σ σP tTrue r) ∧
      (∀ s e, (∀ j, e j ∈ d.allEvidence j) →
        ∀ (a : A), 0 < σP.val (s, e) a → ∀ aRep : A,
          (∑ t, (∏ i, (μ i).val (s i, e i) (t i)) *
            d.principalUtility aRep t) ≤
          (∑ t, (∏ i, (μ i).val (s i, e i) (t i)) *
            d.principalUtility a t)) ∧
      (∀ i (sRep : T i) (eRep : Finset (T i)),
        eRep ∈ d.allEvidence i →
          0 < ∑ t, S.prior i t * (σ i).val t (sRep, eRep) →
            ∀ tRep, (μ i).val (sRep, eRep) tRep =
              (S.prior i tRep * (σ i).val tRep (sRep, eRep)) /
                (∑ tB, S.prior i tB * (σ i).val tB (sRep, eRep))) ∧
      ∀ i (sRep : T i) (eRep : Finset (T i)),
        eRep ∈ d.allEvidence i →
          ∀ tRep, eRep ∉ S.evidence i tRep → (μ i).val (sRep, eRep) tRep = 0
  robust_iff : ∀ (σ : ∀ i, AgentStrategy I A T S i) (σP : Mechanism I A T)
    (μ : ∀ i, AgentBelief I A T i),
    d.IsRobust σ σP μ ↔
      (d.IsEquilibrium σ σP μ ∧
        ∀ i (tTrue : T i) (r : T i × Finset (T i)),
          0 < (σ i).val tTrue r →
            ∀ (s : ∀ j, T j) (e : ∀ j, Finset (T j)),
              (∀ j, j ≠ i → e j ∈ d.allEvidence j) →
                ∀ rRep : T i × Finset (T i),
                  rRep.2 ∈ S.evidence i tTrue →
                    (∑ a, σP.val (Function.update s i rRep.1,
                      Function.update e i rRep.2) a * d.agentPayoff i a tTrue) ≤
                    (∑ a, σP.val (Function.update s i r.1,
                      Function.update e i r.2) a * d.agentPayoff i a tTrue))
  auxLo_le : ∀ j t, d.auxLo ≤ d.typeValue j t
  auxLo_eq : ∃ j t, d.auxLo = d.typeValue j t
  auxHi_le : ∀ j t, d.typeValue j t ≤ d.auxHi
  auxHi_eq : ∃ j t, d.auxHi = d.typeValue j t
  auxInterval_eq : d.auxInterval = Set.Icc d.auxLo d.auxHi
  auxAgentPayoff_eq : d.auxAgentPayoff =
    fun i t x => if t ∈ d.posTypes i then x else -x
  auxPrincipalPayoff_eq : d.auxPrincipalPayoff =
    fun i t x => -(x - d.typeValue i t) ^ 2
  auxEquilibrium_iff : ∀ i (σ : AgentStrategy I A T S i)
    (X : (T i × Finset (T i)) → ℝ), d.IsAuxEquilibrium i σ X ↔
      (∀ r, X r ∈ d.auxInterval) ∧
      (∀ t (r : T i × Finset (T i)), 0 < σ.val t r →
        ∀ rRep : T i × Finset (T i), rRep.2 ∈ S.evidence i t →
          d.auxAgentPayoff i t (X rRep) ≤ d.auxAgentPayoff i t (X r)) ∧
      (∀ r, 0 < ∑ t, S.prior i t * σ.val t r →
        X r = (∑ t, S.prior i t * σ.val t r * d.typeValue i t) /
          (∑ t, S.prior i t * σ.val t r)) ∧
      ∀ r, r.2 ∈ d.allEvidence i → ∑ t, S.prior i t * σ.val t r = 0 →
        ∃ p : T i → ℝ, IsLottery p ∧ (∀ t, r.2 ∉ S.evidence i t → p t = 0) ∧
          X r = ∑ t, p t * d.typeValue i t
  essentiallyEquivalent_iff : ∀ i (σ : AgentStrategy I A T S i)
    (X : (T i × Finset (T i)) → ℝ) (σHat : AgentStrategy I A T S i)
    (XHat : (T i × Finset (T i)) → ℝ),
    d.EssentiallyEquivalent i σ X σHat XHat ↔
      ∀ t, ∀ x ∈ d.auxInterval,
        (∑ r ∈ Finset.univ.filter
          (fun r : T i × Finset (T i) => X r = x), σ.val t r) =
        (∑ r ∈ Finset.univ.filter
          (fun r : T i × Finset (T i) => XHat r = x), σHat.val t r)
  essentiallyUnique_iff : ∀ i (σ : AgentStrategy I A T S i)
    (X : (T i × Finset (T i)) → ℝ), d.IsEssentiallyUnique i σ X ↔
      (d.IsAuxEquilibrium i σ X ∧ ∀ (σHat : AgentStrategy I A T S i)
        (XHat : (T i × Finset (T i)) → ℝ),
        d.IsAuxEquilibrium i σHat XHat →
          d.EssentiallyEquivalent i σ X σHat XHat)

/--
**Mechanisms with evidence and the game without commitment.** For `I ≥ 1` agents
indexed by `Fin I`, a finite nonempty action set `A`, and finite nonempty type
sets `T i`, with independent priors `ρ i` of full support
(`0 < ρ i t`, `∑ t, ρ i t = 1`, joint laws as products), agent utilities
`ū i`, principal base utility `u₀`, and weights `v̄ i`, simple type dependence
is `ū i a t = u i a * β i t` with `β i t ≠ 0`. With
`T⁺ i = {t | 0 < β i t}`, `T⁻ i = univ \ T⁺ i`,
`u i a t = u i a` on `T⁺ i` and `-u i a` on `T⁻ i`, and
`v i t = β i t * v̄ i t`, the principal utility is
`v a t = u₀ a + ∑ i, u i a * v i (t i)`; type-independence is
`T⁻ i = ∅` for all `i`.

Evidence `E i t` is a nonempty finite family of finite subsets of `T i`,
normal in that `M i t = ⋂_{e ∈ E i t} e ∈ E i t`, with `t ∈ e ↔ e ∈ E i t`
for existing evidence `e ∈ ℰ i`; `ℰ i = ⋃_t E i t`. A mechanism `P` is a
lottery-valued map on all report profiles `(s, e) ∈ T × ∏_i Finset (T i)`;
every mechanism condition below is imposed on admissible evidence profiles
`e ∈ ℰ` only, so values off `ℰ` are unconstrained. Determinism is `P (s, e)`
putting mass `1` on some action for every admissible `(s, e)`; with
`ũ i s e t P = ∑ a, P (s, e) a * u i a t`, incentive compatibility is
`E_{t₋ᵢ} ũ i t (M t) ≥ E_{t₋ᵢ} ũ i (update t s) (update (M t) e)` for all
deviations `e ∈ E i t`, robust incentive compatibility is the pointwise
inequality over all `(s, e)` with `e j ∈ ℰ j` for `j ≠ i`, and optimality is
maximizing `E_t ∑ a, P (t, M t) a * v a t` among incentive compatible
mechanisms.

In the game without commitment, `σ i : T i → Δ(T i × Finset (T i))` has
`σ i t (s, e) > 0` only for `e ∈ E i t`, with `σP` lottery-valued on all
report profiles and per-agent beliefs `μ i : T i × Finset (T i) → Δ(T i)`;
equilibrium is perfect Bayesian equilibrium for observed actions and
independent types (Fudenberg and Tirole 1991), adapted to type-dependent
feasible actions: agent optimality against `agentDeviationPayoff`, principal
optimality given the product belief `∏ i, μ i (s i, e i)` on admissible
`(s, e)`, per-agent on-path Bayes (`μ i (s i, e i)` from `ρ i` and `σ i`
for admissible `(s i, e i)` of positive probability), and
`μ i (s i, e i) t i = 0` when `e i ∈ ℰ i` is infeasible for `t i`. It is
robust when it is an equilibrium and every supported report maximizes
`∑ a, σP a * u i a t` over feasible deviations for every
`(s₋ᵢ, e₋ᵢ) ∈ T₋ᵢ × ℰ₋ᵢ`.

The auxiliary game for `i` has reports `(s, e) ∈ T i × E i t`, principal
choice `x ∈ X = [min v, max v]` (via lower/upper bound plus attainment),
payoffs `x` on `T⁺ i` and `-x` otherwise for the agent and `-(x - v i t)^2`
for the principal; its equilibria `(σ, X)` satisfy range in `X`, agent
optimality, `X r` equal to the posterior mean of `v i` on reports of positive
probability, and `X r` equal to the mean of `v i` under some lottery supported
on the types feasible for `r.2` on admissible reports of zero probability. Two
are essentially equivalent when every type induces the same distribution over
`x ∈ X` under both, and one is essentially unique when it is an equilibrium to
which every equilibrium is essentially equivalent.

Nonemptiness of `A`, each `T i`, and `I ≥ 1` are the source's implicit
finiteness conditions for lotteries, full-support priors, and minima;
independence is via product priors; degenerate means mass one.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence:
commitment and robustness", *Econometrica* 87(2) (2019), 529–566,
https://doi.org/10.3982/ECTA14991: Section 2 (the model, Sections 2.1–2.4,
with perfect Bayesian equilibrium and robustness defined on p. 538) and the
definition of essential equivalence in Section 3.1 (p. 540).
-/
def_wanted mechanismsWithEvidence (I : ℕ) (A : Type*) (T : Fin I → Type*)
    [Fintype A] [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] (S : Setup I A T) :
    { d : MechanismWithEvidenceDefs I A T S // Defines I A T S d }

theorem principalUtility_eq_original (I : ℕ) (A : Type*) (T : Fin I → Type*)
    [Fintype A] [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] (S : Setup I A T)
    (D : { d : MechanismWithEvidenceDefs I A T S // Defines I A T S d })
    (a : A) (t : ∀ i, T i) :
    D.val.principalUtility a t =
      S.baseUtility a + ∑ i, S.agentUtility i a (t i) * S.principalWeight i (t i) := by
  simp only [D.property.principalUtility_eq, D.property.typeValue_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [S.simpleTypeDependence]
  ring

theorem agentUtility_eq_abs_mul (I : ℕ) (A : Type*) (T : Fin I → Type*)
    [Fintype A] [DecidableEq A] [Nonempty A] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] (S : Setup I A T)
    (D : { d : MechanismWithEvidenceDefs I A T S // Defines I A T S d })
    (i : Fin I) (a : A) (t : T i) :
    S.agentUtility i a t = |S.typeScale i t| * D.val.agentPayoff i a t := by
  rw [S.simpleTypeDependence, D.property.agentPayoff_eq]
  by_cases h : 0 < S.typeScale i t
  · simp only [h, ite_true, abs_of_pos h]
    ring
  · have hle : S.typeScale i t ≤ 0 := not_lt.mp h
    have hlt : S.typeScale i t < 0 :=
      lt_of_le_of_ne hle (S.typeScale_ne_zero i t)
    simp only [h, ite_false, abs_of_neg hlt]
    ring

end WantedExt.Economics.MechanismsWithEvidenceWanted
