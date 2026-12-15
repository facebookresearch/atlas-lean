/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Reservoir
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph
import MathlibExt.Probability.FiniteRandomSubsets

/-!
# A pseudorandom reservoir (Proposition 10.3)

Proposition 10.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered
as in arXiv v2. Every edge of $G = H^{(2)}$ is put into $R_{\mathrm{rnd}}$ independently with
probability $\rho$. Hoeffding's inequality bounds the probability that a degree $d_R(v)$, a
typicality count $|N_{R \cap G'}(v) \cap X|$ or $|N_{R \cap G'}(v) \setminus X|$, or an edge count
$e_{G' \cap R}(S, T)$ deviates from its mean, and a union bound over these $n + 2n|\mathcal V| +
4^n$ events yields an outcome where none deviates. The paper applies the weighted Chernoff bound
(Theorem 4.1) with unit weights; Hoeffding's inequality suffices for these deviations.

## Main results

* `eventually_exists_absorber_pseudorandomReservoir`: Proposition 10.3 for every hypergraph,
  with weaker conditions on the constants.
* `prop_10_3`: Proposition 10.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology MeasureTheory Real
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.FiniteRandomSubsets
open scoped unitInterval

/-- $\log x \le 4\sqrt{\sqrt x}$ for $x \ge 0$. -/
private theorem log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) : log x ≤ 4 * √(√x) := by
  rcases hx.lt_or_eq with hx | rfl
  · have h1 : log x = 4 * log (√(√x)) := by
      rw [log_sqrt (sqrt_nonneg x), log_sqrt hx.le]
      ring
    have h2 : log (√(√x)) ≤ √(√x) - 1 := log_le_sub_one_of_pos (sqrt_pos.2 (sqrt_pos.2 hx))
    linarith
  · simp

/-- The union bound of Proposition 10.3 is less than one for large $n$: for $\xi \in (0, 1)$ and
$c \le n^{\log n}$, $(n + 2cn) \cdot 2e^{-2\xi^2 n} + 4^n \cdot 2e^{-2\xi^4 n^2} < 1$. -/
private theorem eventually_union_bound_lt_one {ξ : ℝ} (hξ0 : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, c ≤ (n : ℝ) ^ log n →
      ((n : ℝ) + c * n * 2) * (2 * exp (-2 * ξ ^ 2 * n)) +
        (4 : ℝ) ^ n * (2 * exp (-2 * ξ ^ 4 * (n : ℝ) ^ 2)) < 1 := by
  filter_upwards [eventually_ge_atTop ⌈(20 / ξ ^ 2) ^ 2 + 2 / ξ ^ 4 + 1⌉₊] with n hn c hc
  have hn' : (20 / ξ ^ 2) ^ 2 + 2 / ξ ^ 4 + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h4 : (4 : ℝ) ^ n ≤ exp (2 * n) := by
    have h45 : (4 : ℝ) ≤ exp 2 := by
      have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      norm_num at this
      linarith
    calc (4 : ℝ) ^ n ≤ (exp 2) ^ n := pow_le_pow_left₀ (by norm_num) h45 n
      _ = exp (2 * n) := by rw [← exp_nat_mul, mul_comm]
  have h13 : (13 : ℝ) ≤ exp 4 := by
    have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
    norm_num at this
    linarith
  have h5 : (5 : ℝ) ≤ exp 2 := by
    have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at this
    linarith
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h13
  have he2 : exp (-2) ≤ 1 / 5 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h5
  generalize hx : (n : ℝ) = x at hn' hc h4 ⊢
  have hA0 : 0 ≤ (20 / ξ ^ 2) ^ 2 := by positivity
  have hB0 : 0 < 2 / ξ ^ 4 := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  -- Part A: the degree and typicality events
  have hL0 : 0 ≤ log x := log_nonneg hx1
  have hs2 : √x ^ 2 = x := sq_sqrt hxpos.le
  have hq2 : √(√x) ^ 2 = √x := sq_sqrt (sqrt_nonneg x)
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hq0 : 0 ≤ √(√x) := sqrt_nonneg _
  have hLq : log x ≤ 4 * √(√x) := log_le_four_mul_sqrt_sqrt hxpos.le
  have hsξ : 20 / ξ ^ 2 ≤ √x := by
    rw [← sqrt_sq (show 0 ≤ 20 / ξ ^ 2 by positivity)]
    exact sqrt_le_sqrt (by linarith)
  have hsξ' : 20 ≤ √x * ξ ^ 2 := (div_le_iff₀ (by positivity)).1 hsξ
  have hs1 : 1 ≤ √x := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt hx1
  have hq1 : 1 ≤ √(√x) := by nlinarith
  have hqs : √(√x) ≤ √x := by nlinarith [mul_le_mul_of_nonneg_left hq1 hq0]
  have hL2 : log x * log x ≤ 16 * √x := by
    have := mul_le_mul hLq hLq hL0 (by linarith)
    nlinarith
  have hexpA : log x + log x * log x - 2 * ξ ^ 2 * x ≤ -4 := by
    have := mul_le_mul_of_nonneg_left hsξ' hs0
    nlinarith
  have hP : x ^ log x = exp (log x * log x) := rpow_def_of_pos hxpos _
  have hP1 : 1 ≤ x ^ log x := one_le_rpow hx1 hL0
  have hA : (x + c * x * 2) * (2 * exp (-2 * ξ ^ 2 * x)) ≤ 6 * exp (-4) := by
    have he : 0 < exp (-2 * ξ ^ 2 * x) := exp_pos _
    have h1 : x + c * x * 2 ≤ 3 * (x * x ^ log x) := by nlinarith
    have h2 : x * x ^ log x * exp (-2 * ξ ^ 2 * x) =
        exp (log x + log x * log x - 2 * ξ ^ 2 * x) := by
      rw [hP, sub_eq_add_neg, exp_add, exp_add, exp_log hxpos]
      ring_nf
    have h3 : exp (log x + log x * log x - 2 * ξ ^ 2 * x) ≤ exp (-4) := exp_le_exp.2 hexpA
    calc (x + c * x * 2) * (2 * exp (-2 * ξ ^ 2 * x))
        ≤ 3 * (x * x ^ log x) * (2 * exp (-2 * ξ ^ 2 * x)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 6 * (x * x ^ log x * exp (-2 * ξ ^ 2 * x)) := by ring
      _ ≤ 6 * exp (-4) := by rw [h2]; linarith
  -- Part B: the pair events
  have hB : (4 : ℝ) ^ n * (2 * exp (-2 * ξ ^ 4 * x ^ 2)) ≤ 2 * exp (-2) := by
    have hξ4 : 2 ≤ x * ξ ^ 4 := (div_le_iff₀ (by positivity)).1 (by linarith)
    have hexp : 2 * x + -2 * ξ ^ 4 * x ^ 2 ≤ -2 := by
      have := mul_le_mul_of_nonneg_left hξ4 hxpos.le
      nlinarith
    calc (4 : ℝ) ^ n * (2 * exp (-2 * ξ ^ 4 * x ^ 2))
        ≤ exp (2 * x) * (2 * exp (-2 * ξ ^ 4 * x ^ 2)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * exp (2 * x + -2 * ξ ^ 4 * x ^ 2) := by rw [exp_add]; ring
      _ ≤ 2 * exp (-2) := by gcongr
  linarith

/-- **A pseudorandom reservoir and an absorber exist, for every hypergraph**
(Kang–Kelly–Kühn–Methuku–Osthus, Proposition 10.3). Let $\xi > 0$ and $0 \le \rho \le 1$ be real
numbers. For every sufficiently large $n$ (depending on $\xi$ and $\rho$ only), every real
$\varepsilon$, every finite vertex set $V$ with $|V| = n$, every hypergraph $H$ on $V$ (a set of
subsets of $V$, not necessarily linear) and every family $\mathcal V$ of subsets of $V$ with
$|\mathcal V| \le n^{\log n}$, the following holds. Let $G = H^{(2)}$ be the set of edges of $H$
with exactly two vertices, $U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of
$G$ that meet $U$. Then there is a set $R_{\mathrm{rnd}} \subseteq G$ such that

* $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$;
* $R_{\mathrm{rnd}} \cap G'$ is lower $(\rho, \xi, G')$-regular (Definition 9.3): for all disjoint
  $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, the number of edges of $R_{\mathrm{rnd}} \cap G'$
  between $S$ and $T$ is at least $\rho\, e_{G'}(S, T) - \xi |S| |T|$;
* $R_{\mathrm{rnd}}$ is a $(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir (Definition
  10.1): $\bigl|d_{R_{\mathrm{rnd}}}(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every vertex $v$, and
  $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$.

A $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$
(Definition 7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to
$\mathcal V$ and upper $(\rho, \xi, G')$-regular (Definition 7.1). Here $\log$ is the natural
logarithm.

This is Proposition 10.3 with $\xi > 0$ and $\rho \in [0, 1]$ in place of $\xi, \rho \in (0, 1)$,
without its assumptions $\varepsilon \in (0, 1)$ and that $H$ is linear, and with $n_0$ independent
of $\varepsilon$ (derived here). -/
theorem eventually_exists_absorber_pseudorandomReservoir {ξ ρ : ℝ} (hξ : 0 < ξ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (ε : ℝ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
    ∃ Rrnd ⊆ twoEdges id H,
      IsAbsorber id H 𝒱 (Rrnd ∩ nearFullGraph id H ε) ρ ξ ξ ε ∧
      IsLowerReg (Rrnd ∩ nearFullGraph id H ε) (nearFullGraph id H ε) ρ ξ ∧
      IsPseudorandomReservoir H 𝒱 Rrnd ρ ξ ε := by
  filter_upwards [eventually_union_bound_lt_one hξ, eventually_ge_atTop 1] with n hn hn1 ε V _ _
    hV H 𝒱 h𝒱
  subst hV
  set G := twoEdges id H with hG_def
  set G' := nearFullGraph id H ε with hG'_def
  have hG2 : ∀ e ∈ G, e.card = 2 := fun e he => card_eq_two_of_mem_twoEdges he
  have hG'G : G' ⊆ G := filter_subset _ _
  have hG'2 : ∀ e ∈ G', e.card = 2 := fun e he => hG2 e (hG'G he)
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
  have hξn : 0 ≤ ξ * Fintype.card V := by nlinarith [hξ]
  obtain ⟨p, hp⟩ : ∃ p : Finset V → I, ∀ e, (p e : ℝ) = ρ :=
    ⟨fun _ => ⟨ρ, hρ0, hρ1⟩, fun _ => rfl⟩
  have hsum : ∀ {β : Type} (B : Finset β) (f : β → Finset V), ∑ b ∈ B, (p (f b) : ℝ) =
      ρ * B.card := by
    intro β B f
    rw [sum_congr rfl fun b _ => hp (f b), sum_const, nsmul_eq_mul, mul_comm]
  -- the three families of bad events
  let B₂ : Finset V × V × Bool → Finset V := fun i =>
    cond i.2.2 (nbr G' i.2.1 ∩ i.1) (nbr G' i.2.1 \ i.1)
  let Q : Finset V × Finset V → Finset (V × V) := fun ST =>
    (ST.1 ×ˢ ST.2).filter fun q => ({q.1, q.2} : Finset V) ∈ G'
  let A₁ : V → Set (Finset V → Bool) := fun v =>
    {ω | ξ * Fintype.card V ≤ |(((nbr G v).filter fun u => ω {u, v} = true).card : ℝ) -
      ∑ u ∈ nbr G v, (p {u, v} : ℝ)|}
  let A₂ : Finset V × V × Bool → Set (Finset V → Bool) := fun i =>
    {ω | ξ * Fintype.card V ≤ |(((B₂ i).filter fun u => ω {u, i.2.1} = true).card : ℝ) -
      ∑ u ∈ B₂ i, (p {u, i.2.1} : ℝ)|}
  let A₃ : Finset V × Finset V → Set (Finset V → Bool) := fun ST =>
    {ω | ξ * ST.1.card * ST.2.card ≤
      |(((Q ST).filter fun q => ω {q.1, q.2} = true).card : ℝ) -
        ∑ q ∈ Q ST, (p {q.1, q.2} : ℝ)|}
  let s₂ : Finset (Finset V × V × Bool) := 𝒱 ×ˢ (univ ×ˢ univ)
  let s₃ : Finset (Finset V × Finset V) := univ.filter fun ST =>
    Disjoint ST.1 ST.2 ∧ ξ * Fintype.card V ≤ ST.1.card ∧ ξ * Fintype.card V ≤ ST.2.card
  set μ := randomSubsetLaw p with hμ
  -- probability bounds
  have hdiv : -2 * (ξ * Fintype.card V) ^ 2 / Fintype.card V = -2 * ξ ^ 2 * Fintype.card V := by
    rw [div_eq_iff hnpos.ne']
    ring
  have hP₁ : ∀ v, μ.real (A₁ v) ≤ 2 * exp (-2 * ξ ^ 2 * Fintype.card V) := by
    intro v
    have h := measureReal_abs_card_filter_sub_ge_le p (nbr G v) (fun u => ({u, v} : Finset V))
      (injOn_pair_left (notMem_nbr_self hG2 v)) (m := Fintype.card V)
      (by exact_mod_cast card_le_univ _) hnpos hξn
    rw [hdiv] at h
    exact h
  have hP₂ : ∀ i, μ.real (A₂ i) ≤ 2 * exp (-2 * ξ ^ 2 * Fintype.card V) := by
    intro i
    have hsub : B₂ i ⊆ nbr G' i.2.1 := by
      simp only [B₂]
      cases i.2.2
      · exact sdiff_subset
      · exact inter_subset_left
    have h := measureReal_abs_card_filter_sub_ge_le p (B₂ i)
      (fun u => ({u, i.2.1} : Finset V))
      (injOn_pair_left fun h => notMem_nbr_self hG'2 i.2.1 (hsub h)) (m := Fintype.card V)
      (by exact_mod_cast card_le_univ _) hnpos hξn
    rw [hdiv] at h
    exact h
  have hP₃ : ∀ ST ∈ s₃, μ.real (A₃ ST) ≤ 2 * exp (-2 * ξ ^ 4 * (Fintype.card V : ℝ) ^ 2) := by
    intro ST hST
    obtain ⟨hdisj, hS, hT⟩ := (mem_filter.1 hST).2
    have hS0 : (0 : ℝ) < ST.1.card := lt_of_lt_of_le (by nlinarith [hξ]) hS
    have hT0 : (0 : ℝ) < ST.2.card := lt_of_lt_of_le (by nlinarith [hξ]) hT
    have hQ : ((Q ST).card : ℝ) ≤ ST.1.card * ST.2.card := by
      have : (Q ST).card ≤ ST.1.card * ST.2.card :=
        (card_filter_le _ _).trans (card_product _ _).le
      exact_mod_cast this
    have h := measureReal_abs_card_filter_sub_ge_le p (Q ST)
      (fun q => ({q.1, q.2} : Finset V))
      ((injOn_pair_product hdisj).mono (filter_subset _ _)) (t := ξ * ST.1.card * ST.2.card) hQ
      (mul_pos hS0 hT0) (by have := hξ; positivity)
    refine h.trans ?_
    have hST2 : (ξ * Fintype.card V) * (ξ * Fintype.card V) ≤
        (ST.1.card : ℝ) * ST.2.card := mul_le_mul hS hT hξn hS0.le
    have heq : -2 * (ξ * ST.1.card * ST.2.card) ^ 2 / (ST.1.card * ST.2.card) =
        -2 * ξ ^ 2 * (ST.1.card * ST.2.card) := by
      rw [div_eq_iff (by positivity)]
      ring
    rw [show ξ * (ST.1.card : ℝ) * ST.2.card = ξ * ST.1.card * ST.2.card from rfl, heq]
    gcongr 2 * exp ?_
    have hξ2 : 0 < ξ ^ 2 := by have := hξ; positivity
    nlinarith [mul_le_mul_of_nonneg_left hST2 hξ2.le]
  -- the union bound
  have hsum₁ : ∑ v ∈ (univ : Finset V), μ.real (A₁ v) ≤
      Fintype.card V * (2 * exp (-2 * ξ ^ 2 * Fintype.card V)) := by
    refine (sum_le_card_nsmul _ _ _ fun v _ => hP₁ v).trans_eq ?_
    rw [nsmul_eq_mul, card_univ]
  have hsum₂ : ∑ i ∈ s₂, μ.real (A₂ i) ≤
      𝒱.card * Fintype.card V * 2 * (2 * exp (-2 * ξ ^ 2 * Fintype.card V)) := by
    refine (sum_le_card_nsmul _ _ _ fun i _ => hP₂ i).trans_eq ?_
    rw [nsmul_eq_mul]
    simp only [s₂, card_product, card_univ, Fintype.card_bool]
    push_cast
    ring
  have hsum₃ : ∑ ST ∈ s₃, μ.real (A₃ ST) ≤
      (4 : ℝ) ^ Fintype.card V * (2 * exp (-2 * ξ ^ 4 * (Fintype.card V : ℝ) ^ 2)) := by
    refine (sum_le_card_nsmul _ _ _ hP₃).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : s₃.card ≤ 4 ^ Fintype.card V := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow]
      norm_num
    exact_mod_cast this
  have htotal := hn 𝒱.card h𝒱
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_sum_lt_one (μ := μ)
    ((univ : Finset V).disjSum (s₂.disjSum s₃)) (Sum.elim A₁ (Sum.elim A₂ A₃)) (by
      rw [sum_disjSum, sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      nlinarith)
  have hω₁ : ∀ v, ω ∉ A₁ v := fun v => hω (Sum.inl v) (inl_mem_disjSum.2 (mem_univ v))
  have hω₂ : ∀ i ∈ s₂, ω ∉ A₂ i := fun i hi =>
    hω (Sum.inr (Sum.inl i)) (inr_mem_disjSum.2 (inl_mem_disjSum.2 hi))
  have hω₃ : ∀ ST ∈ s₃, ω ∉ A₃ ST := fun ST hST =>
    hω (Sum.inr (Sum.inr ST)) (inr_mem_disjSum.2 (inr_mem_disjSum.2 hST))
  -- the good outcome
  set R := G.filter fun e => ω e = true with hR_def
  have hRG : R ⊆ G := filter_subset _ _
  have hR2 : ∀ e ∈ R, e.card = 2 := fun e he => hG2 e (hRG he)
  have hnbrR : ∀ v, nbr R v = (nbr G v).filter fun u => ω {u, v} = true := by
    intro v
    ext u
    simp only [mem_nbr, mem_filter, hR_def]
  have hnbrRG' : ∀ v X,
      (nbr (R ∩ G') v ∩ X = (nbr G' v ∩ X).filter fun u => ω {u, v} = true) ∧
      (nbr (R ∩ G') v \ X = (nbr G' v \ X).filter fun u => ω {u, v} = true) := by
    intro v X
    constructor
    all_goals
      ext u
      simp only [mem_inter, Finset.mem_sdiff, mem_nbr, mem_filter, hR_def]
      constructor
      · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
        exact ⟨⟨h2, h3⟩, h1⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩
        exact ⟨⟨⟨hG'G h2, h1⟩, h2⟩, h3⟩
  have heB : ∀ S T : Finset V, eBetween (G' ∩ (R ∩ G')) S T =
      ((Q (S, T)).filter fun q => ω {q.1, q.2} = true).card := by
    intro S T
    unfold eBetween
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro q _
    simp only [mem_inter, hR_def, mem_filter]
    constructor
    · rintro ⟨h1, ⟨-, h2⟩, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨hG'G h1, h2⟩, h1⟩
  have habs : ∀ {a t : ℝ}, ¬ t ≤ |a| → |a| ≤ t := fun h => (not_le.1 h).le
  have hAbs : IsAbsorber id H 𝒱 (R ∩ G') ρ ξ ξ ε := by
    refine ⟨inter_subset_right, fun X hX v => ⟨?_, ?_⟩, fun S T hST hS hT => ?_⟩
    · have h := habs (hω₂ (X, v, true) (mem_product.2 ⟨hX, mem_product.2 ⟨mem_univ _,
        mem_univ _⟩⟩))
      have e1 : B₂ (X, v, true) = nbr G' v ∩ X := rfl
      rw [hsum, e1, ← (hnbrRG' v X).1] at h
      exact h
    · have h := habs (hω₂ (X, v, false) (mem_product.2 ⟨hX, mem_product.2 ⟨mem_univ _,
        mem_univ _⟩⟩))
      have e1 : B₂ (X, v, false) = nbr G' v \ X := rfl
      rw [hsum, e1, ← (hnbrRG' v X).2] at h
      exact h
    · have h := habs (hω₃ (S, T) (mem_filter.2 ⟨mem_univ _, hST, hS, hT⟩))
      rw [hsum, ← heB] at h
      have h' := (abs_le.1 h).2
      change (eBetween (G' ∩ (R ∩ G')) S T : ℝ) ≤ ρ * (Q (S, T)).card + ξ * S.card * T.card
      linarith
  refine ⟨R, hRG, hAbs, fun S T hST hS hT => ?_, hRG, fun v => ?_, hAbs⟩
  · have h := habs (hω₃ (S, T) (mem_filter.2 ⟨mem_univ _, hST, hS, hT⟩))
    rw [hsum, ← heB] at h
    have h' := (abs_le.1 h).1
    change ρ * ((Q (S, T)).card : ℝ) - ξ * S.card * T.card ≤ (eBetween (G' ∩ (R ∩ G')) S T : ℝ)
    linarith
  · have h := habs (hω₁ v)
    rw [hsum, ← hnbrR, ← degree_eq_card_nbr hR2, ← degree_eq_card_nbr hG2] at h
    exact h

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 10.3.** The existence of a pseudorandom reservoir
and an absorber. Let $\xi, \varepsilon, \rho \in (0, 1)$. For every sufficiently large $n$
(depending on $\xi, \varepsilon, \rho$; the paper's hierarchy
$0 < 1/n_0 \ll \xi, \varepsilon, \rho < 1$), every finite vertex set $V$ with $|V| = n$, every
linear hypergraph $H$ on $V$ (a set of subsets of $V$, any two distinct ones sharing at most one
vertex) and every family $\mathcal V$ of subsets of $V$ with $|\mathcal V| \le n^{\log n}$, the
following holds. Let $G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Then
there is a set $R_{\mathrm{rnd}} \subseteq G$ such that

* $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$;
* $R_{\mathrm{rnd}} \cap G'$ is lower $(\rho, \xi, G')$-regular (Definition 9.3): for all disjoint
  $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, the number of edges of $R_{\mathrm{rnd}} \cap G'$
  between $S$ and $T$ is at least $\rho\, e_{G'}(S, T) - \xi |S| |T|$;
* $R_{\mathrm{rnd}}$ is a $(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir (Definition
  10.1): $\bigl|d_{R_{\mathrm{rnd}}}(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every vertex $v$, and
  $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$.

A $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$
(Definition 7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to
$\mathcal V$ and upper $(\rho, \xi, G')$-regular (Definition 7.1). Here $\log$ is the natural
logarithm.

The proof uses only $\xi > 0$ and $\rho \in [0, 1]$, and not linearity.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Proposition 10.3. -/
theorem prop_10_3 : Prop103Statement := by
  intro ξ hξ ε _ ρ hρ
  filter_upwards [eventually_exists_absorber_pseudorandomReservoir hξ.1 hρ.1.le hρ.2.le] with n hn
    V _ _ hV H _ 𝒱 h𝒱
  exact hn ε V hV H 𝒱 h𝒱

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
