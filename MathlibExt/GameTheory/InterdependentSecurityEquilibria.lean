/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.GameTheory.InterdependentSecurity
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.NormalForm
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.GameTheory.CorrelatedEquilibrium
import MathlibExt.GameTheory.PotentialGameNormalForm

@[expose] public section

/-!
# Equilibria, Pigouvian taxation and tipping in interdependent security games

In the interdependent security game `interdependentSecurityGame c L p q`, investing saves player
`i` the amount `p i * L i * r - c i`, where `r` is the probability that no contagion reaches `i`.
That probability never falls as more peers invest, so investing is a best response exactly when
`c i ≤ p i * L i * r`, and the best responses are monotone in the profile (the investment choices
are strategic complements). Hence the iterated best responses from the all-unprotected profile
climb to a pure Nash equilibrium, in at most as many rounds as there are players.

For identical players with transmission probability `q₀`, the no-contagion probability when `k`
others do not invest is `(1 - q₀) ^ k`, which gives the range of costs where all-invest and
none-invest are both equilibria, and shows that investing stops being dominant once there are
enough players. A tax on non-investment above every investment cost makes investing strictly
dominant, so that all-invest is the only Nash equilibrium and its point mass the only coarse
correlated equilibrium. A coalition whose investment makes investing a best response for everyone
else tips the game to all-invest.

## Main definitions

* `InterdependentSecurity.noContagionProb`: the probability that no contagion reaches a player.
* `InterdependentSecurity.bestResponse`: the best-response map, which invests on ties.
* `InterdependentSecurity.taxedGame`: the game with a tax on non-investment.

## Main results

* `InterdependentSecurity.equilibria_pigouvianTaxation_tipping`.

## References

* Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and
  Uncertainty 26 (2003), 231–249; its working paper, *Interdependent Security: The Case of
  Identical Agents*, NBER Working Paper 8871 (2002), §2 ("Multiple agents"), §3 ("Taxation")
  and §4 ("Computer Security", Proposition 3).
* Geoffrey Heal and Howard Kunreuther, *Modeling Interdependent Risks*, Risk Analysis 27 (2007),
  621–634, and the working paper *Interdependent Security: A General Model*, NBER Working
  Paper 10706 (2004), §3 (Theorem 2, Proposition 3, Definition 4).
-/

namespace MathlibExt.GameTheory.InterdependentSecurity

open scoped NNReal
open Filter Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **No-contagion probability in an interdependent security game.** For transmission
probabilities `q`, a player `i` and a profile `s`, `noContagionProb q i s` is the product over
the other players `j` of `1 - q j i` if `j` does not invest and `1` if `j` invests: the
probability, with independent transmissions, that no other player transmits a disaster to `i`.

Source: Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and
Uncertainty 26 (2003), 231–249: in the computer-security case of its working paper (NBER Working
Paper 8871, 2002, §4), where every unprotected agent transmits with the same probability `q`, an
agent escapes contagion from `n - 1` unprotected agents with probability `(1 - q) ^ (n - 1)`;
here the transmission probabilities may differ, as in `interdependentSecurityGame`. -/
def noContagionProb (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) : ℝ :=
  ∏ j ∈ univ.erase i, if s j then 1 else 1 - (q j i : ℝ)

/-- **Best-response map of an interdependent security game.** At the profile `s`, player `i`
invests (`bestResponse c L p q s i = true`) exactly when
`c i ≤ p i * L i * noContagionProb q i s`, equality included.

Source: the investment threshold `c < p (L - X)` of Kunreuther and Heal, *Interdependent
Security*, Journal of Risk and Uncertainty 26 (2003), 231–249 (NBER Working Paper 8871, 2002,
§2, "Multiple agents"), and the critical cost `cᵢ(K)` of Heal and Kunreuther, *Interdependent
Security: A General Model*, NBER Working Paper 10706 (2004), §3, equation (3). -/
noncomputable def bestResponse (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (s : ι → Bool) : ι → Bool :=
  fun i => decide ((c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) * noContagionProb q i s)

/-- **Interdependent security game with a tax on non-investment.** The strategic game on `ι`
with the strategies of `interdependentSecurityGame c L p q` in which a player that does not
invest also pays the tax `τ`: its cost is its cost in `interdependentSecurityGame c L p q`, plus
`τ` if it does not invest, and its payoff is minus that cost.

Source: the tax of `t` dollars on any agent that does not invest in protection, Kunreuther and
Heal, *Interdependent Security*, Journal of Risk and Uncertainty 26 (2003), 231–249 (NBER Working
Paper 8871, 2002, §3, "Taxation"). -/
def taxedGame (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1) (q : ι → ι → Set.Icc (0 : ℝ) 1)
    (τ : ℝ) : StrategicGame ι (fun _ => Bool) :=
  StrategicGame.ofCost (fun i s =>
    (interdependentSecurityGame c L p q).cost i s + if s i then 0 else τ) fun _ => inferInstance

/-! ### Costs and best responses -/

omit [Fintype ι] [DecidableEq ι] in
private theorem pL_nonneg (p : ι → Set.Icc (0 : ℝ) 1) (L : ι → ℝ≥0) (i : ι) :
    0 ≤ (p i : ℝ) * (L i : ℝ) :=
  mul_nonneg (Set.mem_Icc.mp (p i).2).1 (NNReal.coe_nonneg (L i))

omit [Fintype ι] [DecidableEq ι] in
private theorem factor_nonneg (q : ι → ι → Set.Icc (0 : ℝ) 1) (i j : ι) (b : Bool) :
    0 ≤ (if b then 1 else 1 - (q j i : ℝ)) := by
  have := (Set.mem_Icc.mp (q j i).2).2
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

private theorem noContagionProb_nonneg (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    0 ≤ noContagionProb q i s :=
  prod_nonneg fun j _ => factor_nonneg q i j (s j)

private theorem noContagionProb_le_one (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    noContagionProb q i s ≤ 1 := by
  refine prod_le_one₀ (fun j _ => factor_nonneg q i j (s j)) fun j _ => ?_
  have := (Set.mem_Icc.mp (q j i).2).1
  cases s j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

private theorem noContagionProb_top (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) :
    noContagionProb q i (fun _ => true) = 1 := by
  simp [noContagionProb]

private theorem noContagionProb_update (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool)
    (b : Bool) : noContagionProb q i (Function.update s i b) = noContagionProb q i s := by
  unfold noContagionProb
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

-- More investing peers never lower the no-contagion probability.
private theorem noContagionProb_mono (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) {s s' : ι → Bool}
    (h : s ≤ s') : noContagionProb q i s ≤ noContagionProb q i s' := by
  refine prod_le_prod₀ (fun j _ => factor_nonneg q i j (s j)) fun j _ => ?_
  have hj : s j ≤ s' j := h j
  have hq := (Set.mem_Icc.mp (q j i).2).1
  revert hj
  cases s j <;> cases s' j <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, le_refl, implies_true] <;> intro hj
  · linarith
  · exact absurd hj (by decide)

private theorem cost_update_true (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).cost i (Function.update s i true) =
      (c i : ℝ) + (L i : ℝ) * (1 - noContagionProb q i s) := by
  rw [cost_interdependentSecurityGame, ← noContagionProb_update q i s true]
  simp only [Function.update_self, ite_true]
  rfl

private theorem cost_update_false (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).cost i (Function.update s i false) =
      (L i : ℝ) * (1 - (1 - (p i : ℝ)) * noContagionProb q i s) := by
  rw [cost_interdependentSecurityGame, ← noContagionProb_update q i s false]
  simp only [Function.update_self, Bool.false_eq_true, ite_false]
  rfl

-- Investing saves `p i * L i * noContagionProb q i s - c i`.
private theorem gain_eq (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).cost i (Function.update s i false) -
        (interdependentSecurityGame c L p q).cost i (Function.update s i true) =
      (p i : ℝ) * (L i : ℝ) * noContagionProb q i s - c i := by
  rw [cost_update_false, cost_update_true]
  ring

omit [Fintype ι] in
private theorem isBestResponse_true_iff_cost (G : StrategicGame ι fun _ => Bool) (i : ι)
    (s : ι → Bool) :
    G.IsBestResponse i s true ↔
      G.cost i (Function.update s i true) ≤ G.cost i (Function.update s i false) := by
  simp only [StrategicGame.IsBestResponse, Bool.forall_bool, le_refl, and_true,
    StrategicGame.cost_eq, neg_le_neg_iff]

omit [Fintype ι] in
private theorem isBestResponse_false_iff_cost (G : StrategicGame ι fun _ => Bool) (i : ι)
    (s : ι → Bool) :
    G.IsBestResponse i s false ↔
      G.cost i (Function.update s i false) ≤ G.cost i (Function.update s i true) := by
  simp only [StrategicGame.IsBestResponse, Bool.forall_bool, le_refl, true_and,
    StrategicGame.cost_eq, neg_le_neg_iff]

private theorem isBestResponse_true_iff (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).IsBestResponse i s true ↔
      (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) * noContagionProb q i s := by
  rw [isBestResponse_true_iff_cost, ← sub_nonneg, gain_eq, sub_nonneg]

private theorem isBestResponse_false_iff (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).IsBestResponse i s false ↔
      (p i : ℝ) * (L i : ℝ) * noContagionProb q i s ≤ c i := by
  rw [isBestResponse_false_iff_cost, ← sub_nonpos, gain_eq, sub_nonpos]

private theorem isBestResponse_bestResponse (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (s : ι → Bool) (i : ι) :
    (interdependentSecurityGame c L p q).IsBestResponse i s (bestResponse c L p q s i) := by
  by_cases h : (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) * noContagionProb q i s
  · have hb : bestResponse c L p q s i = true := decide_eq_true h
    rw [hb, isBestResponse_true_iff]
    exact h
  · have hb : bestResponse c L p q s i = false := decide_eq_false h
    rw [hb, isBestResponse_false_iff]
    exact (not_le.mp h).le

private theorem bestResponse_mono (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) : Monotone (bestResponse c L p q) := by
  intro s s' h i
  simp only [bestResponse, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hc =>
    hc.trans (mul_le_mul_of_nonneg_left (noContagionProb_mono q i h) (pL_nonneg p L i))

private theorem isNash_of_bestResponse_eq (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {σ : ι → Bool} (h : bestResponse c L p q σ = σ) :
    (interdependentSecurityGame c L p q).IsNash σ := by
  intro i
  have hi := isBestResponse_bestResponse c L p q σ i
  rwa [h] at hi

private theorem isNash_top_iff (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) :
    (interdependentSecurityGame c L p q).IsNash (fun _ => true) ↔
      ∀ i, (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) := by
  refine forall_congr' fun i => ?_
  change (interdependentSecurityGame c L p q).IsBestResponse i (fun _ => true) true ↔ _
  rw [isBestResponse_true_iff, noContagionProb_top, mul_one]

private theorem isNash_bot_iff (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) :
    (interdependentSecurityGame c L p q).IsNash (fun _ => false) ↔
      ∀ i, (p i : ℝ) * (L i : ℝ) * noContagionProb q i (fun _ => false) ≤ c i := by
  refine forall_congr' fun i => ?_
  change (interdependentSecurityGame c L p q).IsBestResponse i (fun _ => false) false ↔ _
  rw [isBestResponse_false_iff]

/-! ### Monotone best-response dynamics -/

omit [DecidableEq ι] in
private theorem card_filter_lt_of_lt {a b : ι → Bool} (hab : a ≤ b) (hne : a ≠ b) :
    (univ.filter fun i => a i = true).card < (univ.filter fun i => b i = true).card := by
  refine card_lt_card ((ssubset_iff_of_subset fun i hi => ?_).mpr ?_)
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact Bool.le_iff_imp.mp (hab i) hi
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h : a i = true → b i = true := Bool.le_iff_imp.mp (hab i)
    refine ⟨i, ?_, ?_⟩ <;> simp only [mem_filter, mem_univ, true_and] <;> revert h hi <;>
      cases a i <;> cases b i <;> simp

-- A monotone self-map of `ι → Bool` iterated from the all-`false` profile is fixed after
-- `card ι` steps: until it is fixed, every step adds a player.
omit [DecidableEq ι] in
private theorem iterate_card_succ_eq (f : (ι → Bool) → (ι → Bool)) (hf : Monotone f) :
    f^[Fintype.card ι + 1] (fun _ => false) = f^[Fintype.card ι] (fun _ => false) := by
  set x₀ : ι → Bool := fun _ => false
  have hmono : Monotone fun n => f^[n] x₀ :=
    hf.monotone_iterate_of_le_map fun i => Bool.false_le _
  have hstep : ∀ n, f^[n + 1] x₀ = f (f^[n] x₀) := fun n => Function.iterate_succ_apply' f n x₀
  have key : ∀ n, f^[n] x₀ ≠ f^[n + 1] x₀ →
      n + 1 ≤ (univ.filter fun i => f^[n + 1] x₀ i = true).card := by
    intro n
    induction n with
    | zero =>
      intro hne
      have h : (univ.filter fun i => f^[0] x₀ i = true).card <
          (univ.filter fun i => f^[0 + 1] x₀ i = true).card :=
        card_filter_lt_of_lt (hmono (Nat.le_succ 0)) hne
      omega
    | succ n ih =>
      intro hne
      have hne' : f^[n] x₀ ≠ f^[n + 1] x₀ := by
        intro heq
        apply hne
        calc f^[n + 1] x₀ = f (f^[n] x₀) := hstep n
          _ = f (f^[n + 1] x₀) := by rw [heq]
          _ = f^[n + 1 + 1] x₀ := (hstep (n + 1)).symm
      have h1 := ih hne'
      have h2 : (univ.filter fun i => f^[n + 1] x₀ i = true).card <
          (univ.filter fun i => f^[n + 1 + 1] x₀ i = true).card :=
        card_filter_lt_of_lt (hmono (Nat.le_succ (n + 1))) hne
      omega
  by_contra hne
  have h1 := key (Fintype.card ι) (Ne.symm hne)
  have h2 := card_le_univ (univ.filter fun i => f^[Fintype.card ι + 1] x₀ i = true)
  omega

omit [DecidableEq ι] in
private theorem iterate_eq_of_card_le (f : (ι → Bool) → (ι → Bool)) (hf : Monotone f) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    f^[k] (fun _ => false) = f^[Fintype.card ι] (fun _ => false) := by
  have hfix : f (f^[Fintype.card ι] fun _ => false) = f^[Fintype.card ι] fun _ => false := by
    rw [← Function.iterate_succ_apply' f]
    exact iterate_card_succ_eq f hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix m

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_eq_top {f : (ι → Bool) → (ι → Bool)} {P : (ι → Bool) → Prop}
    (htop : P fun _ => true) (hf : ∀ s, P s → f s = fun _ => true) {s₀ : ι → Bool}
    (hs₀ : P s₀) {k : ℕ} (hk : 1 ≤ k) : f^[k] s₀ = fun _ => true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_succ_apply, hf s₀ hs₀]
  exact Function.iterate_fixed (hf _ htop) m

/-! ### Identical players -/

private theorem noContagionProb_const (q₀ : Set.Icc (0 : ℝ) 1) (i : ι) (s : ι → Bool) :
    noContagionProb (fun _ _ => q₀) i s =
      (1 - (q₀ : ℝ)) ^ (univ.filter fun j => j ≠ i ∧ s j = false).card := by
  unfold noContagionProb
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 2
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, Bool.not_eq_true]

private theorem noContagionProb_const_bot (q₀ : Set.Icc (0 : ℝ) 1) (i : ι) :
    noContagionProb (fun _ _ => q₀) i (fun _ => false) =
      (1 - (q₀ : ℝ)) ^ (Fintype.card ι - 1) := by
  simp only [noContagionProb, Bool.false_eq_true, ite_false, prod_const,
    card_erase_of_mem (mem_univ i), card_univ]

private theorem isNash_top_and_bot_iff [Nonempty ι] (c₀ L₀ : ℝ≥0) (p₀ q₀ : Set.Icc (0 : ℝ) 1) :
    ((interdependentSecurityGame (fun _ : ι => c₀) (fun _ => L₀) (fun _ => p₀)
          (fun _ _ => q₀)).IsNash (fun _ => true) ∧
        (interdependentSecurityGame (fun _ : ι => c₀) (fun _ => L₀) (fun _ => p₀)
          (fun _ _ => q₀)).IsNash (fun _ => false)) ↔
      (p₀ : ℝ) * (L₀ : ℝ) * (1 - (q₀ : ℝ)) ^ (Fintype.card ι - 1) ≤ c₀ ∧
        (c₀ : ℝ) ≤ (p₀ : ℝ) * (L₀ : ℝ) := by
  rw [isNash_top_iff, isNash_bot_iff]
  simp only [noContagionProb_const_bot, forall_const]
  exact and_comm

-- With `0 < c₀` and `0 < q₀`, the threshold `p₀ * L₀ * (1 - q₀) ^ (n - 1)` is eventually
-- below `c₀`.
private theorem eventually_threshold_lt (c₀ L₀ : ℝ≥0) (p₀ q₀ : Set.Icc (0 : ℝ) 1) (hc : 0 < c₀)
    (hq : 0 < (q₀ : ℝ)) :
    ∀ᶠ n in atTop, (p₀ : ℝ) * (L₀ : ℝ) * (1 - (q₀ : ℝ)) ^ (n - 1) < c₀ := by
  have h0 : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr (Set.mem_Icc.mp q₀.2).2
  have h1 : 1 - (q₀ : ℝ) < 1 := by linarith
  have ht : Tendsto (fun m : ℕ => (p₀ : ℝ) * (L₀ : ℝ) * (1 - (q₀ : ℝ)) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ((p₀ : ℝ) * (L₀ : ℝ))
  have hc' : (0 : ℝ) < c₀ := by exact_mod_cast hc
  exact (tendsto_sub_atTop_nat 1).eventually (ht.eventually (gt_mem_nhds hc'))

private theorem not_isWeaklyDominant_of_lt {n : ℕ} (c₀ L₀ : ℝ≥0) (p₀ q₀ : Set.Icc (0 : ℝ) 1)
    (h : (p₀ : ℝ) * (L₀ : ℝ) * (1 - (q₀ : ℝ)) ^ (n - 1) < c₀) (i : Fin n) :
    ¬ (interdependentSecurityGame (fun _ : Fin n => c₀) (fun _ => L₀) (fun _ => p₀)
        (fun _ _ => q₀)).IsWeaklyDominant i true := by
  intro hw
  have h1 := hw (fun _ => false) false
  have h2 := gain_eq (fun _ : Fin n => c₀) (fun _ => L₀) (fun _ => p₀) (fun _ _ => q₀) i
    (fun _ => false)
  rw [noContagionProb_const_bot, Fintype.card_fin] at h2
  simp only [StrategicGame.cost_eq] at h2
  linarith

/-! ### Tax on non-investment -/

private theorem cost_taxedGame (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (τ : ℝ) (i : ι) (s : ι → Bool) :
    (taxedGame c L p q τ).cost i s =
      (interdependentSecurityGame c L p q).cost i s + if s i then 0 else τ := by
  rw [taxedGame, StrategicGame.cost_ofCost]

-- Under the tax, investing saves `p i * L i * noContagionProb q i s - c i + τ`.
private theorem taxed_gain_eq (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (τ : ℝ) (i : ι) (s : ι → Bool) :
    (taxedGame c L p q τ).cost i (Function.update s i false) -
        (taxedGame c L p q τ).cost i (Function.update s i true) =
      (p i : ℝ) * (L i : ℝ) * noContagionProb q i s - c i + τ := by
  rw [cost_taxedGame, cost_taxedGame, Function.update_self, Function.update_self]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  linarith [gain_eq c L p q i s]

private theorem taxed_gain_pos {c : ι → ℝ≥0} (L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : ∀ i, (c i : ℝ) < τ) (i : ι) (s : ι → Bool) :
    0 < (p i : ℝ) * (L i : ℝ) * noContagionProb q i s - c i + τ := by
  have h1 := mul_nonneg (pL_nonneg p L i) (noContagionProb_nonneg q i s)
  linarith [hτ i]

private theorem isStrictlyDominant_taxedGame {c L : ι → ℝ≥0} (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : ∀ i, (c i : ℝ) < τ) (i : ι) :
    DominantStrategy.IsStrictlyDominant (taxedGame c L p q τ).payoff i true := by
  intro s t ht
  obtain rfl : t = false := by simpa using ht
  have h1 := taxed_gain_eq c L p q τ i s
  have h2 := taxed_gain_pos L p q hτ i s
  simp only [StrategicGame.cost_eq] at h1
  linarith

private theorem isNash_taxedGame_iff {c L : ι → ℝ≥0} (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : ∀ i, (c i : ℝ) < τ) (σ : ι → Bool) :
    (taxedGame c L p q τ).IsNash σ ↔ σ = fun _ => true := by
  constructor
  · exact StrategicGame.eq_of_isNash_of_forall_isStrictlyDominant _ _ σ
      (isStrictlyDominant_taxedGame p q hτ)
  · rintro rfl
    exact StrategicGame.isNash_of_forall_isStrictlyDominant _ _
      (isStrictlyDominant_taxedGame p q hτ)

-- Under the tax, a player's deviation to investing saves `0` if it already invests and the
-- positive taxed gain otherwise.
private theorem taxed_cost_sub_update_true (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) (τ : ℝ) (i : ι) (s : ι → Bool) :
    (taxedGame c L p q τ).cost i s - (taxedGame c L p q τ).cost i (Function.update s i true) =
      if s i then 0 else (p i : ℝ) * (L i : ℝ) * noContagionProb q i s - c i + τ := by
  cases hs : s i
  · have h := taxed_gain_eq c L p q τ i s
    rw [Function.update_eq_self_iff.mpr hs.symm] at h
    simpa using h
  · rw [Function.update_eq_self_iff.mpr hs.symm, sub_self]
    simp

private theorem isCoarseCorrelatedEq_taxedGame_iff {c L : ι → ℝ≥0} (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : ∀ i, (c i : ℝ) < τ) (μ : (ι → Bool) → ℝ) :
    NoRegretDynamics.IsCoarseCorrelatedEq (taxedGame c L p q τ).cost μ 0 ↔
      μ = fun s => if s = (fun _ => true) then 1 else 0 := by
  constructor
  · rintro ⟨⟨hμ0, hμ1⟩, hdev⟩
    have hzero : ∀ s, s ≠ (fun _ => true) → μ s = 0 := by
      intro s hs
      obtain ⟨i, hi⟩ : ∃ i, s i = false := by
        by_contra h
        simp only [not_exists] at h
        exact hs (funext fun j => by simpa using h j)
      have hnn : ∀ s', 0 ≤ μ s' * ((taxedGame c L p q τ).cost i s' -
          (taxedGame c L p q τ).cost i (Function.update s' i true)) := by
        intro s'
        refine mul_nonneg (hμ0 s') ?_
        rw [taxed_cost_sub_update_true]
        split_ifs
        · exact le_rfl
        · exact (taxed_gain_pos L p q hτ i s').le
      have hsum : ∑ s', μ s' * ((taxedGame c L p q τ).cost i s' -
          (taxedGame c L p q τ).cost i (Function.update s' i true)) ≤ 0 := by
        simp only [mul_sub, sum_sub_distrib]
        linarith [hdev i true]
      have hs0 := (sum_eq_zero_iff_of_nonneg fun s' _ => hnn s').mp
        (le_antisymm hsum (sum_nonneg fun s' _ => hnn s')) s (mem_univ s)
      rw [taxed_cost_sub_update_true, hi] at hs0
      simp only [Bool.false_eq_true, ite_false] at hs0
      rcases mul_eq_zero.mp hs0 with h | h
      · exact h
      · exact absurd h (taxed_gain_pos L p q hτ i s).ne'
    funext s
    by_cases hs : s = fun _ => true
    · subst hs
      have hsingle : ∑ s, μ s = μ (fun _ => true) :=
        sum_eq_single (fun _ => true) (fun b _ hb => hzero b hb) (by simp)
      rw [ite_eq_left rfl]
      linarith
    · rw [ite_eq_right hs]
      exact hzero s hs
  · rintro rfl
    have hpure : PotentialGame.IsPureNash (taxedGame c L p q τ).cost (fun _ => true) :=
      (PotentialGame.isPureNash_cost_iff_isNash _ _).mpr ((isNash_taxedGame_iff p q hτ _).mpr rfl)
    exact (CorrelatedEquilibrium.isCorrelatedEq_dirac hpure).isCoarseCorrelatedEq fun i => by simp

/-! ### Tipping coalitions -/

-- If, at the profile where exactly the members of `K` invest, investing is a best response of
-- every player outside `K`, it stays one at every profile where the members of `K` invest.
private theorem bestResponse_eq_true_of_tipping (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {K : Finset ι}
    (hK : ∀ i ∉ K, (interdependentSecurityGame c L p q).IsBestResponse i
      (fun j => decide (j ∈ K)) true)
    {s : ι → Bool} (hs : ∀ i ∈ K, s i = true) {i : ι} (hi : i ∉ K) :
    bestResponse c L p q s i = true := by
  have hle : (fun j => decide (j ∈ K)) ≤ s := by
    intro j
    by_cases hj : j ∈ K
    · simp [hj, hs j hj]
    · simp [hj]
  have h1 := (isBestResponse_true_iff c L p q i _).mp (hK i hi)
  simp only [bestResponse, decide_eq_true_eq]
  exact h1.trans (mul_le_mul_of_nonneg_left (noContagionProb_mono q i hle) (pL_nonneg p L i))

private theorem isNash_top_iff_of_tipping (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1)
    (q : ι → ι → Set.Icc (0 : ℝ) 1) {K : Finset ι}
    (hK : ∀ i ∉ K, (interdependentSecurityGame c L p q).IsBestResponse i
      (fun j => decide (j ∈ K)) true) :
    (interdependentSecurityGame c L p q).IsNash (fun _ => true) ↔
      ∀ i ∈ K, (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) := by
  rw [isNash_top_iff]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i ∈ K
  · exact h i hi
  · have h1 := (isBestResponse_true_iff c L p q i _).mp (hK i hi)
    calc (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) * noContagionProb q i (fun j => decide (j ∈ K)) := h1
      _ ≤ (p i : ℝ) * (L i : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (noContagionProb_le_one q i _) (pL_nonneg p L i)
      _ = (p i : ℝ) * (L i : ℝ) := mul_one _

/-! ### Main result -/

omit [Fintype ι] in
private theorem isWeaklyDominant_of_isStrictlyDominant (G : StrategicGame ι fun _ => Bool)
    (i : ι) (a : Bool) (h : DominantStrategy.IsStrictlyDominant G.payoff i a) :
    G.IsWeaklyDominant i a := by
  intro τ t
  by_cases ht : t = a
  · rw [ht]
  · exact (h τ t ht).le

/-- **Equilibria, Pigouvian taxation and tipping in interdependent security games.** Let `c`,
`L`, `p` and `q` be the investment costs, losses, direct-loss probabilities and transmission
probabilities of the interdependent security game `G = interdependentSecurityGame c L p q` on a
finite player type `ι`, where investing is `true`; let `noContagionProb q i s` be the
probability that no contagion reaches player `i` at the profile `s`, and order profiles
pointwise, with `false < true`.

1. Investing is a best response of `i` to `s` if and only if
   `c i ≤ p i * L i * noContagionProb q i s`.
2. The incentive to invest, the cost saving
   `G.cost i (Function.update s i false) - G.cost i (Function.update s i true)`, is monotone in
   `s`: if `s ≤ s'`, it is at most the saving at `s'`, so it does not grow when fewer peers
   invest.
3. The iterates of the best-response map `bestResponse c L p q` from the all-unprotected
   profile are equal, from step `card ι` on, to one pure Nash equilibrium of `G`.
4. `G` has a pure Nash equilibrium.
5. In the symmetric game with cost `c₀`, loss `L₀`, direct-loss probability `p₀` and transmission
   probability `q₀` on `ι`, the probability that no contagion reaches a player when exactly `k`
   others do not invest is `π k = (1 - q₀) ^ k`; and, when `ι` is nonempty, all-invest and
   none-invest are both Nash equilibria if and only if `p₀ * L₀ * π (card ι - 1) ≤ c₀` and
   `c₀ ≤ p₀ * L₀`.
6. For the symmetric games on `Fin n` with fixed `c₀ > 0`, `L₀`, `p₀` and `q₀ > 0`, for all
   large `n`, investing is neither a weakly dominant (`StrategicGame.IsWeaklyDominant`) nor a
   strictly dominant strategy of any player.
7. For a tax `τ` on non-investment with `c i < τ` for every `i` (`taxedGame c L p q τ`),
   investing is strictly dominant for every player, all-invest is the only Nash equilibrium, and
   the point mass at all-invest is the only coarse correlated equilibrium (`IsCoarseCorrelatedEq`
   with error `0`).
8. Let `K` be a tipping coalition: at the profile where exactly the members of `K` invest,
   investing is a best response of every player outside `K`. Then, from every profile where the
   members of `K` invest, the best responses of the other players with `K` held at investing (the
   map `s ↦ (i ↦ if i ∈ K then true else bestResponse c L p q s i)`) reach all-invest in one round
   and stay there; and all-invest is a Nash equilibrium if and only if `c i ≤ p i * L i` for every
   `i ∈ K`.

Source: Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and
Uncertainty 26 (2003), 231–249, cited by section of its working paper (NBER Working Paper 8871,
2002); Geoffrey Heal and Howard Kunreuther, *Interdependent Security: A General Model*, NBER
Working Paper 10706 (2004), and *Modeling Interdependent Risks*, Risk Analysis 27 (2007),
621–634. Clauses 1 and 2 are the critical cost `cᵢ(K) = pᵢ (Lᵢ - qᵢ(K, N))` of Working
Paper 10706, §3, equations (2) and (3), below which an agent invests and which rises with the
set `K` of investing agents (for identical agents, Working Paper 8871, §2, "Multiple agents").
Clauses 3 and 4 are Theorem 2 of Working Paper 10706, whose algorithm descends from the
all-invest profile; here the iteration ascends from the all-unprotected one. Clause 5 is the
range `c*(n, 0) ≤ c ≤ c**` with two equilibria of Working Paper 8871, §2, where `c** = p L` and,
for the independent transmissions of its §4 ("Computer Security"),
`c*(n, 0) = p (L - X(n, 0)) = p L (1 - q) ^ (n - 1)`; Proposition 3 of Working Paper 10706 states
it with strict inequalities for heterogeneous agents. Clause 6 is Proposition 3 of Working
Paper 8871, §4. Clause 7 concerns the tax of Working Paper 8871, §3 ("Taxation"), which makes an
agent invest when no one else does once `t > c - p (L - X(n, 0))`; a tax above every cost exceeds
the corresponding bound at every profile, and the uniqueness of the coarse correlated equilibrium
is the standard consequence of strict dominance. Clause 8 is the critical coalition of Working
Paper 10706, Definition 4 (§3.1, "Tipping"); its members keep investing at all-invest exactly
when `cᵢ ≤ cᵢ(A - i) = pᵢ Lᵢ`. -/
theorem equilibria_pigouvianTaxation_tipping
    (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1) (q : ι → ι → Set.Icc (0 : ℝ) 1) :
    (∀ (i : ι) (s : ι → Bool), (interdependentSecurityGame c L p q).IsBestResponse i s true ↔
      (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ) * noContagionProb q i s) ∧
    (∀ (i : ι) (s s' : ι → Bool), s ≤ s' →
      (interdependentSecurityGame c L p q).cost i (Function.update s i false) -
          (interdependentSecurityGame c L p q).cost i (Function.update s i true) ≤
        (interdependentSecurityGame c L p q).cost i (Function.update s' i false) -
          (interdependentSecurityGame c L p q).cost i (Function.update s' i true)) ∧
    (∃ σ, (interdependentSecurityGame c L p q).IsNash σ ∧
      ∀ k, Fintype.card ι ≤ k → (bestResponse c L p q)^[k] (fun _ => false) = σ) ∧
    (∃ σ, (interdependentSecurityGame c L p q).IsNash σ) ∧
    (∀ (c₀ L₀ : ℝ≥0) (p₀ q₀ : Set.Icc (0 : ℝ) 1),
      (∀ (i : ι) (s : ι → Bool), noContagionProb (fun _ _ => q₀) i s =
        (1 - (q₀ : ℝ)) ^ (univ.filter fun j => j ≠ i ∧ s j = false).card) ∧
      (Nonempty ι →
        ((interdependentSecurityGame (fun _ : ι => c₀) (fun _ => L₀) (fun _ => p₀)
              (fun _ _ => q₀)).IsNash (fun _ => true) ∧
            (interdependentSecurityGame (fun _ : ι => c₀) (fun _ => L₀) (fun _ => p₀)
              (fun _ _ => q₀)).IsNash (fun _ => false) ↔
          (p₀ : ℝ) * (L₀ : ℝ) * (1 - (q₀ : ℝ)) ^ (Fintype.card ι - 1) ≤ c₀ ∧
            (c₀ : ℝ) ≤ (p₀ : ℝ) * (L₀ : ℝ)))) ∧
    (∀ (c₀ L₀ : ℝ≥0) (p₀ q₀ : Set.Icc (0 : ℝ) 1), 0 < c₀ → 0 < (q₀ : ℝ) →
      ∀ᶠ n in atTop, ∀ i : Fin n,
        ¬ (interdependentSecurityGame (fun _ : Fin n => c₀) (fun _ => L₀) (fun _ => p₀)
            (fun _ _ => q₀)).IsWeaklyDominant i true ∧
          ¬ DominantStrategy.IsStrictlyDominant
            (interdependentSecurityGame (fun _ : Fin n => c₀) (fun _ => L₀) (fun _ => p₀)
              (fun _ _ => q₀)).payoff i true) ∧
    (∀ τ : ℝ, (∀ i, (c i : ℝ) < τ) →
      (∀ i, DominantStrategy.IsStrictlyDominant (taxedGame c L p q τ).payoff i true) ∧
      (∀ σ, (taxedGame c L p q τ).IsNash σ ↔ σ = fun _ => true) ∧
      ∀ μ : (ι → Bool) → ℝ,
        NoRegretDynamics.IsCoarseCorrelatedEq (taxedGame c L p q τ).cost μ 0 ↔
          μ = fun s => if s = (fun _ => true) then 1 else 0) ∧
    (∀ K : Finset ι,
      (∀ i ∉ K, (interdependentSecurityGame c L p q).IsBestResponse i
        (fun j => decide (j ∈ K)) true) →
      (∀ s₀ : ι → Bool, (∀ i ∈ K, s₀ i = true) → ∀ k, 1 ≤ k →
        (fun (s : ι → Bool) (i : ι) => if i ∈ K then true else bestResponse c L p q s i)^[k] s₀ =
          fun _ => true) ∧
      ((interdependentSecurityGame c L p q).IsNash (fun _ => true) ↔
        ∀ i ∈ K, (c i : ℝ) ≤ (p i : ℝ) * (L i : ℝ))) := by
  have hconv : ∃ σ, (interdependentSecurityGame c L p q).IsNash σ ∧
      ∀ k, Fintype.card ι ≤ k → (bestResponse c L p q)^[k] (fun _ => false) = σ := by
    refine ⟨_, isNash_of_bestResponse_eq c L p q ?_, fun k hk =>
      iterate_eq_of_card_le _ (bestResponse_mono c L p q) hk⟩
    rw [← Function.iterate_succ_apply' (bestResponse c L p q)]
    exact iterate_card_succ_eq _ (bestResponse_mono c L p q)
  refine ⟨isBestResponse_true_iff c L p q, fun i s s' h => ?_, hconv, ?_,
    fun c₀ L₀ p₀ q₀ => ⟨noContagionProb_const q₀, fun _ => isNash_top_and_bot_iff c₀ L₀ p₀ q₀⟩,
    ?_, fun τ hτ => ⟨isStrictlyDominant_taxedGame p q hτ, isNash_taxedGame_iff p q hτ,
      isCoarseCorrelatedEq_taxedGame_iff p q hτ⟩,
    fun K hK => ⟨?_, isNash_top_iff_of_tipping c L p q hK⟩⟩
  · rw [gain_eq, gain_eq]
    have := mul_le_mul_of_nonneg_left (noContagionProb_mono q i h) (pL_nonneg p L i)
    linarith
  · obtain ⟨σ, hσ, -⟩ := hconv
    exact ⟨σ, hσ⟩
  · intro c₀ L₀ p₀ q₀ hc hq
    filter_upwards [eventually_threshold_lt c₀ L₀ p₀ q₀ hc hq] with n hn i
    exact ⟨not_isWeaklyDominant_of_lt c₀ L₀ p₀ q₀ hn i, fun hs =>
      not_isWeaklyDominant_of_lt c₀ L₀ p₀ q₀ hn i
        (isWeaklyDominant_of_isStrictlyDominant _ i true hs)⟩
  · intro s₀ hs₀ k hk
    refine iterate_eq_top (P := fun s => ∀ i ∈ K, s i = true) (fun _ _ => rfl) (fun s hs => ?_)
      hs₀ hk
    funext i
    by_cases hi : i ∈ K
    · simp [hi]
    · simp only [hi, ite_false]
      exact bestResponse_eq_true_of_tipping c L p q hK hs hi

end MathlibExt.GameTheory.InterdependentSecurity
