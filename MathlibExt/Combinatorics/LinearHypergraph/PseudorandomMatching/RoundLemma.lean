/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundProbabilities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# One round of the nibble: existence of a good outcome

For an `r`-uniform linear hypergraph `H` (`r ≥ 2`) with all degrees at most `D` and a family `F`
of vertex sets of large weight, one round of the nibble with edge probability
$p = \varepsilon / D$ has an outcome such that

* every degree after the round is at most $D \bigl((1 - p)^{(r-1)(D-1)} + r^2 \varepsilon^2\bigr)$;
* every `S ∈ F` has at least $\varepsilon \Psi(S) (1 - (r + 2)\varepsilon)$ vertices covered by
  the round matching, where $\Psi(S) = \Phi(S) / D$;
* every `S ∈ F` keeps weight at least $\Phi(S)(1 - p - r\varepsilon - \varepsilon^2)$.

This is `round_lemma`, the step of the nibble for the sparsified pseudorandom matching result
(Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}
  {ε D lam C : ℝ}

/-- **One round of the nibble.** Let $C$ be a constant for which the Kim–Vu bound holds (the Kim–Vu
inequality for polynomials of degree at most $2$ in independent coins, with constant $C$). Let
$r \ge 2$ be an integer and $H$ an $r$-uniform linear hypergraph (every edge has exactly $r$
vertices, and two distinct edges share at most one vertex) on a finite vertex set $V$. Let $D \ge 1$
with $d_H(v) \le D$ for every vertex $v$, where $d_H(v)$ is the number of edges containing $v$, let
$0 < \varepsilon \le 1/2$ and let $\lambda > 1$ with $1024 r^2 \lambda^2 / \varepsilon^2 \le \sqrt
D$. For $S \subseteq V$ write $\Phi_H(S) = \sum_{e \in H} |S \cap e|$. Let $\mathcal F$ be a finite
family of subsets of $V$ with $1024 r^2 \lambda^2 / \varepsilon^2 \le \sqrt{\Phi_H(S)/D}$ for every
$S \in \mathcal F$, and suppose that $(2|V| + 3|\mathcal F|)\, C \exp\bigl(-\lambda + \log(|H| +
|V|)\bigr) < 1$.

Then some outcome of the coins of a round (one coin for each edge and one equalising coin for each
vertex, each showing true or false) has the following properties, where $M$ is its round matching
(the selected edges that meet no other selected edge and no fired vertex) and $H'$ is the set of its
surviving edges (the edges of $H$ that meet no selected edge and no fired vertex):

* $d_{H'}(v) \le D \bigl((1 - \varepsilon/D)^{(r-1)(D-1)} + r^2 \varepsilon^2\bigr)$ for every
  vertex $v$, the power being a real power;
* $\sum_{e \in M} |S \cap e| \ge \varepsilon (\Phi_H(S)/D) (1 - (r + 2)\varepsilon)$ for every
  $S \in \mathcal F$; as $M$ is a matching, the left side is the number of vertices of $S$ covered
  by $M$;
* $\Phi_{H'}(S) \ge \Phi_H(S) (1 - \varepsilon/D - r \varepsilon - \varepsilon^2)$ for every
  $S \in \mathcal F$.

This lemma is the step of the direct Rödl nibble used here to prove Corollary 4.3 of Kang, Kelly,
Kühn, Methuku and Osthus; it is derived here and not stated in the paper. -/
theorem round_lemma (hC : KimVuBound C) (hH : IsLinear H) (hr2 : 2 ≤ r)
    (hr : ∀ e ∈ H, e.card = r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hD1 : 1 ≤ D)
    (hD : ∀ v, (degree H v : ℝ) ≤ D) (hlam : 1 < lam)
    (hDl : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt D) (F : Finset (Finset V))
    (hF : ∀ S ∈ F, 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (setWeight H S / D))
    (hcount : (2 * Fintype.card V + 3 * F.card : ℝ) *
      (C * Real.exp (-lam + Real.log (Fintype.card (Coin H)))) < 1) :
    ∃ ω : Coin H → Bool,
      (∀ v, (degree (survivors H (selOf H ω) (firedOf H ω)) v : ℝ) ≤
        D * ((1 - ε / D) ^ (((r : ℝ) - 1) * (D - 1)) + r ^ 2 * ε ^ 2)) ∧
      (∀ S ∈ F, ε * (setWeight H S / D) * (1 - (r + 2) * ε) ≤
        ∑ e ∈ roundMatching (selOf H ω) (firedOf H ω), ((S ∩ e).card : ℝ)) ∧
      (∀ S ∈ F, setWeight H S * (1 - ε / D - r * ε - ε ^ 2) ≤
        setWeight (survivors H (selOf H ω) (firedOf H ω)) S) := by
  obtain ⟨hp0, hp1, hpD, hpε⟩ := round_p_facts hε hε1 hD1
  have hD0 : 0 < D := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set q := C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) with hq
  set μ := roundLaw H (ε / D) D
  -- the bad events
  let Bv : V → Set (Coin H → Bool) := fun v =>
    {ω | ε ^ 2 * D < |degLin H v ω - ieffect (coinProb H (ε / D) D)
        ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v)) (fun j => {j.2})
        (fun _ => 1) ∅|} ∪
    {ω | ε ^ 2 * D < |degQuad H v ω - ieffect (coinProb H (ε / D) D)
        ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2) ∅|}
  let BS : Finset V → Set (Coin H → Bool) := fun S =>
    {ω | ε ^ 2 * (setWeight H S / D) < |covLin H S ω - ε / D * setWeight H S|} ∪
    {ω | ε ^ 2 * (setWeight H S / D) <
      |covQuad H S ω - ieffect (coinProb H (ε / D) D)
        ((covJ H S).sigma fun e => otherCoins H e.1)
        (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ)) ∅|} ∪
    {ω | ε ^ 2 * setWeight H S <
      |survLin H S ω - ieffect (coinProb H (ε / D) D)
        ((covJ H S).sigma fun e => hitCoinsOf H e.1) (fun j => {j.2})
        (fun j => ((S ∩ j.1.1).card : ℝ)) ∅|}
  have hBv : ∀ v, μ.real (Bv v) ≤ 2 * q := fun v =>
    (measureReal_union_le _ _).trans (by
      linarith [prob_degLin_le hC hr2 hr hε hε1 hD1 hlam hH hD v hDl,
        prob_degQuad_le hC hr2 hr hε hε1 hD1 hlam hH hD v hDl])
  have hBS : ∀ S ∈ F, μ.real (BS S) ≤ 3 * q := fun S hS =>
    (measureReal_union_le _ _).trans (by
      linarith [measureReal_union_le (μ := μ)
          {ω | ε ^ 2 * (setWeight H S / D) < |covLin H S ω - ε / D * setWeight H S|}
          {ω | ε ^ 2 * (setWeight H S / D) <
            |covQuad H S ω - ieffect (coinProb H (ε / D) D)
              ((covJ H S).sigma fun e => otherCoins H e.1)
              (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ)) ∅|},
        prob_covLin_le hC hr2 hr hε hε1 hD1 hlam S (hF S hS),
        prob_covQuad_le hC hr2 hr hε hε1 hD1 hlam hH hD S (hF S hS),
        prob_survLin_le hC hr2 hr hε hε1 hD1 hlam hH hD S (hF S hS)])
  have hsum : ∑ v ∈ (univ : Finset V), μ.real (Bv v) + ∑ S ∈ F, μ.real (BS S) < 1 := by
    have h1 : ∑ v ∈ (univ : Finset V), μ.real (Bv v) ≤ Fintype.card V * (2 * q) := by
      calc ∑ v ∈ (univ : Finset V), μ.real (Bv v) ≤ ∑ _v ∈ (univ : Finset V), 2 * q :=
            sum_le_sum fun v _ => hBv v
        _ = Fintype.card V * (2 * q) := by rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 : ∑ S ∈ F, μ.real (BS S) ≤ F.card * (3 * q) := by
      calc ∑ S ∈ F, μ.real (BS S) ≤ ∑ _S ∈ F, 3 * q := sum_le_sum fun S hS => hBS S hS
        _ = F.card * (3 * q) := by rw [sum_const, nsmul_eq_mul]
    nlinarith
  obtain ⟨ω, hωv, hωS⟩ := exists_forall_notMem_two μ univ F Bv BS hsum
  refine ⟨ω, fun v => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · -- degrees
    have hω := hωv v (mem_univ v)
    simp only [Bv, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨h1, h2⟩ := hω
    have hlin := (abs_le.1 h1).1
    have hquad := (abs_le.1 h2).2
    have hm1 := degLin_mean_ge (D := D) hH hr hp0 hp1 hD v
    have hm2 := degQuad_mean_le (D := D) hH hr hp0 hp1 hD v
    rw [hpD] at hm2
    have hdet := degree_survivors_le_degLin (H := H) v ω
    set P0 := (1 - ε / D) ^ (((r : ℝ) - 1) * (D - 1))
    have hP0 : 0 ≤ P0 := Real.rpow_nonneg (by linarith) _
    have hd0 : (0 : ℝ) ≤ degree H v := Nat.cast_nonneg _
    have hdD := hD v
    have hk : (((r : ℝ) - 1) * ε) ^ 2 / 2 + 2 * ε ^ 2 ≤ r ^ 2 * ε ^ 2 := by nlinarith
    have hk0 : 0 ≤ (((r : ℝ) - 1) * ε) ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hdD hP0, mul_le_mul_of_nonneg_right hdD hk0]
  · -- coverage
    have hω := hωS S hS
    simp only [BS, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨⟨h1, h2⟩, -⟩ := hω
    have hlin := (abs_le.1 h1).1
    have hquad := (abs_le.1 h2).2
    have hm := covQuad_mean_le (D := D) hH hr hp0 hp1 hD S
    rw [hpD] at hm
    have hdet := sum_roundMatching_ge_covLin_sub_covQuad (H := H) S ω
    have e1 : ε / D * setWeight H S = ε * (setWeight H S / D) := by ring
    have e2 : ε / D * (r * ε) * setWeight H S = r * ε ^ 2 * (setWeight H S / D) := by ring
    nlinarith
  · -- surviving weight
    have hω := hωS S hS
    simp only [BS, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨-, h3⟩ := hω
    have hsurv := (abs_le.1 h3).2
    have hm := survLin_mean_le (D := D) hH (by omega) hr hp0 hp1 hD S
    rw [hpD] at hm
    have hdet := setWeight_survivors_ge (H := H) S ω
    nlinarith

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
