/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Computability.CommunicationComplexity.ApproxRank
public import MathlibExt.Computability.CommunicationComplexity.Minimax
public import MathlibExt.Computability.CommunicationComplexity.NewmanPrivateCoins

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.Statistics.Learning.FiniteRisk

/-!
# Approximate rank lower bounds on randomized communication

The signed expectation of a private-coin protocol factors through its leaf rectangles.
Sampling a finite-support randomized protocol gives the logarithmic lower bound with
an absolute constant. The approximation is entrywise and additive.

Sources: T. Lee and A. Shraibman, "Lower bounds in communication complexity", *Foundations and
Trends in Theoretical Computer Science* 3 (2009), Definition 4.1, Theorem 4.3 and
Conjecture 4.1; I. Newman, "Private vs. common random bits in communication complexity",
*Information Processing Letters* 39 (1991), 67–71; A. Rao and A. Yehudayoff,
*Communication Complexity* (early draft).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted

open MathlibExt.Computability.CommunicationComplexity

open scoped Classical in
private noncomputable def aliceLeaf {X Y : Type} (p : Protocol X Y) : X → p.leaves → ℝ :=
  fun x π => if ∃ y, p.transcript x y = π.1 then 1 else 0

open scoped Classical in
private noncomputable def bobLeaf {X Y : Type} (p : Protocol X Y) : p.leaves → Y → ℝ :=
  fun π y => if ∃ x, p.transcript x y = π.1 then
    if ∃ x, p.transcript x y = π.1 ∧ p.eval x y = true then -1 else 1
  else 0

private theorem leaf_factor {X Y : Type} (p : Protocol X Y) (x : X) (y : Y) :
    ∑ π : p.leaves, aliceLeaf p x π * bobLeaf p π y =
      if p.eval x y then -1 else 1 := by
  classical
  rw [Finset.sum_eq_single ⟨p.transcript x y, p.transcript_mem_leaves x y⟩]
  · have hV : (∃ x', p.transcript x' y = p.transcript x y ∧ p.eval x' y = true) ↔
        p.eval x y = true :=
      ⟨fun ⟨x', h, he⟩ => (p.eval_eq_of_transcript_eq h).symm.trans he,
        fun he => ⟨x, rfl, he⟩⟩
    simp [aliceLeaf, bobLeaf, hV]
  · intro π _ hπ
    by_cases hA : ∃ y', p.transcript x y' = π.1
    · by_cases hB : ∃ x', p.transcript x' y = π.1
      · exact False.elim (hπ (Subtype.ext
          ((p.transcript_eq_iff π.1 x y).2 ⟨hA, hB⟩).symm))
      · simp [aliceLeaf, bobLeaf, hB]
    · simp [aliceLeaf, hA]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem private_bound {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (F : X → Y → ℝ)
    (hF : ∀ x y, F x y = if f x y then -1 else 1)
    (ε : ℝ) (RA RB : Type) [Fintype RA] [Fintype RB]
    [Nonempty RA] [Nonempty RB] (p : Protocol (X × RA) (Y × RB))
    (hp : ∀ x y, (privateErrorProb p f x y : ℝ) ≤ ε) :
    (approxRank F (2 * ε) : ℝ) ≤ 2 ^ p.depth := by
  classical
  let U : Matrix X p.leaves ℝ := fun x π =>
    (Fintype.card RA : ℝ)⁻¹ * ∑ a, aliceLeaf p (x, a) π
  let V : Matrix p.leaves Y ℝ := fun π y =>
    (Fintype.card RB : ℝ)⁻¹ * ∑ b, bobLeaf p π (y, b)
  let M := U * V
  have hM (x : X) (y : Y) : M x y =
      (Fintype.card RA * Fintype.card RB : ℝ)⁻¹ *
        ∑ r : RA × RB, if p.eval (x, r.1) (y, r.2) then -1 else 1 := by
    change (∑ π, ((Fintype.card RA : ℝ)⁻¹ * ∑ a, aliceLeaf p (x, a) π) *
      ((Fintype.card RB : ℝ)⁻¹ * ∑ b, bobLeaf p π (y, b))) = _
    rw [mul_inv_rev]
    calc
      _ = (Fintype.card RB : ℝ)⁻¹ * (Fintype.card RA : ℝ)⁻¹ *
          ∑ π, (∑ a, aliceLeaf p (x, a) π) * (∑ b, bobLeaf p π (y, b)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro π _
        ring
      _ = (Fintype.card RB : ℝ)⁻¹ * (Fintype.card RA : ℝ)⁻¹ *
          ∑ a, ∑ b, ∑ π, aliceLeaf p (x, a) π * bobLeaf p π (y, b) := by
        congr 1
        simp_rw [Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by simp_rw [leaf_factor]; rw [Fintype.sum_prod_type]
  have happrox (x : X) (y : Y) : |M x y - F x y| ≤ 2 * ε := by
    let N : ℝ := Fintype.card RA * Fintype.card RB
    have hN : 0 < N := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)
    let E : ℝ := (Finset.univ.filter fun r : RA × RB =>
      p.eval (x, r.1) (y, r.2) ≠ f x y).card
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hprob : E / N ≤ ε := by
      simpa only [privateErrorProb, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Nat.cast_mul, E, N] using hp x y
    have hsum : (∑ r : RA × RB,
        if p.eval (x, r.1) (y, r.2) then (-1 : ℝ) else 1) =
        N * F x y - 2 * F x y * E := by
      have hconst : (∑ _r : RA × RB, F x y) = N * F x y := by simp [N]
      dsimp only [E]
      rw [← hconst, Finset.natCast_card_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [hF x y]
      cases hf : f x y <;> cases he : p.eval (x, r.1) (y, r.2) <;> norm_num
    rw [hM, hsum]
    change |N⁻¹ * (N * F x y - 2 * F x y * E) - F x y| ≤ 2 * ε
    have heq : N⁻¹ * (N * F x y - 2 * F x y * E) - F x y =
        -2 * F x y * (E / N) := by field_simp; ring
    rw [heq, abs_mul, abs_mul]
    have hs : |F x y| = 1 := by rw [hF x y]; cases f x y <;> norm_num
    rw [hs, abs_of_nonneg (div_nonneg hE hN.le)]
    norm_num
    linarith
  have hr : approxRank F (2 * ε) ≤ 2 ^ p.depth :=
    (Nat.sInf_le (s := {r : ℕ | ∃ A : Matrix X Y ℝ,
      A.rank = r ∧ ∀ x y, |A x y - F x y| ≤ 2 * ε}) ⟨M, rfl, happrox⟩).trans
      ((Matrix.rank_mul_le_left U V).trans
        ((Matrix.rank_le_card_width U).trans (by
          rw [Fintype.card_coe]
          exact p.card_leaves_le)))
  exact_mod_cast hr

private theorem sample_bound {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    [Nonempty R] (f : X → Y → Bool) (F : X → Y → ℝ)
    (hF : ∀ x y, F x y = if f x y then -1 else 1) (p : R → Protocol X Y)
    (c : ℕ) (hc : ∀ r, (p r).depth ≤ c) (ε : ℝ)
    (he : ∀ x y, (Fintype.card R : ℝ)⁻¹ * ∑ r, errorIndicator (p r) f x y ≤ ε) :
    (approxRank F (2 * ε) : ℝ) ≤ Fintype.card R * 2 ^ c := by
  classical
  let L := (r : R) × (p r).leaves
  let U : Matrix X L ℝ := fun x l => (Fintype.card R : ℝ)⁻¹ * aliceLeaf (p l.1) x l.2
  let V : Matrix L Y ℝ := fun l y => bobLeaf (p l.1) l.2 y
  let M := U * V
  have hM (x : X) (y : Y) : M x y = (Fintype.card R : ℝ)⁻¹ *
      ∑ r, if (p r).eval x y then -1 else 1 := by
    change (∑ l : L, ((Fintype.card R : ℝ)⁻¹ * aliceLeaf (p l.1) x l.2) *
      bobLeaf (p l.1) l.2 y) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, Fintype.sum_sigma]
    simp_rw [leaf_factor]
  have happrox (x : X) (y : Y) : |M x y - F x y| ≤ 2 * ε := by
    have hcard : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hconst : (Fintype.card R : ℝ)⁻¹ * (∑ _r : R, F x y) = F x y := by
      simp [hcard.ne']
    have hdiff (r : R) : |(if (p r).eval x y then (-1 : ℝ) else 1) - F x y| =
        2 * errorIndicator (p r) f x y := by
      rw [hF x y]
      cases hf : f x y <;> cases ht : (p r).eval x y <;> norm_num [errorIndicator, hf, ht]
    rw [hM, ← hconst, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hcard.le)]
    calc
      _ ≤ (Fintype.card R : ℝ)⁻¹ * ∑ r,
          |(if (p r).eval x y then (-1 : ℝ) else 1) - F x y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
      _ = 2 * ((Fintype.card R : ℝ)⁻¹ * ∑ r, errorIndicator (p r) f x y) := by
        simp_rw [hdiff]
        rw [← Finset.mul_sum]
        ring
      _ ≤ 2 * ε := by linarith [he x y]
  have hL : Fintype.card L ≤ Fintype.card R * 2 ^ c := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _r : R, 2 ^ c := by
        apply Finset.sum_le_sum
        intro r _
        rw [Fintype.card_coe]
        exact (p r).card_leaves_le.trans (Nat.pow_le_pow_right (by norm_num) (hc r))
      _ = _ := by simp
  have hr : approxRank F (2 * ε) ≤ Fintype.card R * 2 ^ c :=
    (Nat.sInf_le (s := {r : ℕ | ∃ A : Matrix X Y ℝ,
      A.rank = r ∧ ∀ x y, |A x y - F x y| ≤ 2 * ε}) ⟨M, rfl, happrox⟩).trans
      ((Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans hL))
  exact_mod_cast hr

open MeasureTheory Convexity

private theorem sample_randomized {X Y : Type} [Fintype X] [Fintype Y]
    (P : RandomizedProtocol X Y) (f : X → Y → Bool) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) (hm : 0 < m)
    (htail : 2 * (Fintype.card (X × Y) : ℝ) * Real.exp (-2 * m * ε ^ 2) < 1) :
    ∃ S : Fin m → Protocol X Y, (∀ r, (S r).depth ≤ P.cost) ∧
      ∀ x y, (m : ℝ)⁻¹ * ∑ r, errorIndicator (S r) f x y ≤ P.error f x y + ε := by
  classical
  let R := P.weights.support
  let : MeasurableSpace R := ⊤
  have htot : ∑ r : R, P.weights r.1 = 1 := by
    rw [show (∑ r : R, P.weights r.1) = ∑ r ∈ P.weights.support, P.weights r from
      Finset.sum_attach _ _]
    exact P.total
  have hprob : ∑ r : R, ENNReal.ofReal (P.weights r.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => P.weights_nonneg r.1), htot]
    simp
  let μ := (PMF.ofFintype (fun r : R => ENNReal.ofReal (P.weights r.1)) hprob).toMeasure
  let e := Fintype.equivFin (X × Y)
  let loss (j : Fin (Fintype.card (X × Y))) (r : R) :=
    errorIndicator r.1 f (e.symm j).1 (e.symm j).2
  have hmean (x : X) (y : Y) : ∫ r : R, errorIndicator r.1 f x y ∂μ = P.error f x y := by
    rw [integral_fintype (μ := μ) (f := fun r : R => errorIndicator r.1 f x y)
      Integrable.of_finite]
    have hmass (r : R) : μ.real {r} = P.weights r.1 := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      exact ENNReal.toReal_ofReal (P.weights_nonneg r.1)
    simp_rw [hmass, smul_eq_mul]
    exact Finset.sum_attach P.weights.support (fun r => P.weights r * errorIndicator r f x y)
  have hb := ProbabilityTheory.measure_exists_abs_empirical_sub_integral_ge_le μ hm loss
    (fun _ => Measurable.of_discrete) (fun j => ae_of_all _ fun r => by
      dsimp [loss, errorIndicator]
      split <;> norm_num) hε.le
  have hex : ∃ S : Fin m → R, ∀ x y,
      (m : ℝ)⁻¹ * ∑ r, errorIndicator (S r).1 f x y ≤ P.error f x y + ε := by
    by_contra! h
    have hall : {S : Fin m → R | ∃ j, ε ≤
        |(m : ℝ)⁻¹ * ∑ r, loss j (S r) - ∫ z, loss j z ∂μ|} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro S
      obtain ⟨x, y, hxy⟩ := h S
      refine ⟨e (x, y), le_trans ?_ (le_abs_self _)⟩
      simpa only [loss, Equiv.symm_apply_apply, hmean] using (le_sub_iff_add_le'.2 hxy.le)
    rw [hall, probReal_univ] at hb
    exact (not_lt_of_ge hb) htail
  obtain ⟨S, hS⟩ := hex
  refine ⟨fun r => (S r).1, fun r => ?_, hS⟩
  exact Finset.le_sup (f := Protocol.depth) (S r).2

private theorem randomized_bound (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (_hquarter : ε < 1 / 4) (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (F : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hF : ∀ x y, F x y = if f x y then -1 else 1) :
    Real.logb 2 (approxRank F (4 * ε)) - Real.logb 2 ((n : ℝ) / ε ^ 2) - 2 ≤
      (randComplexity f ε : ℝ) := by
  classical
  obtain ⟨p, hp⟩ := Protocol.exists_computes f
  let Q : RandomizedProtocol (Fin n → Bool) (Fin n → Bool) := StdSimplex.single p
  have hQ : ∀ x y, Q.error f x y ≤ ε := by
    intro x y
    simpa [Q, RandomizedProtocol.error, StdSimplex.weights_single, errorIndicator, hp x y]
      using hε.le
  obtain ⟨P, hcost, herr⟩ := Nat.sInf_mem
    (s := {c | ∃ P : RandomizedProtocol (Fin n → Bool) (Fin n → Bool),
      P.cost ≤ c ∧ ∀ x y, P.error f x y ≤ ε}) ⟨Q.cost, Q, le_rfl, hQ⟩
  let q : ℝ := n / ε ^ 2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ hsq).2
    nlinarith
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let m := ⌈2 * q⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsize : 2 * (n : ℝ) ≤ m * ε ^ 2 := by
    have h := Nat.le_ceil (2 * q)
    have hqeq : q * ε ^ 2 = n := by dsimp [q]; field_simp
    nlinarith
  have hmupper : (m : ℝ) ≤ 4 * q := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * q)
    dsimp only [m]
    linarith
  have htail : 2 * (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) *
      Real.exp (-2 * m * ε ^ 2) < 1 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlogtwo : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (2 ^ n * 2 ^ n)),
      ← Real.exp_add, Real.exp_lt_one_iff,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hnl : (n : ℝ) * Real.log 2 ≤ n := by
      simpa using mul_le_mul_of_nonneg_left hlogtwo.le (Nat.cast_nonneg n)
    nlinarith
  obtain ⟨S, hSdepth, hSerror⟩ := sample_randomized P f ε hε m hm htail
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hr : (approxRank F (4 * ε) : ℝ) ≤ (m : ℝ) * 2 ^ P.cost := by
    have he : ∀ x y, (Fintype.card (Fin m) : ℝ)⁻¹ *
        ∑ r, errorIndicator (S r) f x y ≤ 2 * ε := by
      intro x y
      simp only [Fintype.card_fin]
      linarith [hSerror x y, herr x y]
    have h := sample_bound f F hF S P.cost hSdepth (2 * ε)
      he
    simpa only [Fintype.card_fin, ← mul_assoc, (by norm_num : (2 : ℝ) * 2 = 4)] using h
  have hlogm : Real.logb 2 m ≤ Real.logb 2 q + 2 := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hmR
      (by positivity : 0 < 4 * q)).2 hmupper
    rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) hqpos.ne'] at h
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
      norm_num [Real.logb_self_eq_one]
    linarith
  by_cases hz : approxRank F (4 * ε) = 0
  · rw [hz, Nat.cast_zero, Real.logb_zero]
    have hlogq := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hq
    have hcR : (0 : ℝ) ≤ randComplexity f ε := Nat.cast_nonneg _
    change 0 - Real.logb 2 q - 2 ≤ _
    linarith
  · have hpos : (0 : ℝ) < approxRank F (4 * ε) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos
      (by positivity : 0 < (m : ℝ) * 2 ^ P.cost)).2 hr
    rw [Real.logb_mul hmR.ne' (by positivity : (2 : ℝ) ^ P.cost ≠ 0),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hcostR : (P.cost : ℝ) ≤ randComplexity f ε := by exact_mod_cast hcost
    change Real.logb 2 (approxRank F (4 * ε)) - Real.logb 2 q - 2 ≤ _
    linarith

/-- **Approximate rank lower bounds on private-coin and randomized communication.** Let `X`
and `Y` be finite, let `F = (-1)^f` for `f : X × Y → {0, 1}`, and let `approxRank F ε` be the
`ε`-approximate rank of `F`.

1. If a private-coin protocol of cost `c` (a deterministic protocol on the parties' inputs
  paired with their private random strings, each drawn uniformly from a nonempty finite set)
  has private error probability (`privateErrorProb`) at most `ε` at every input pair, where
  `0 ≤ ε < 1 / 2`, then `rank_{2ε}(F) ≤ 2^c`.
2. There is an absolute real constant `C₀` such that for `X = Y = {0, 1}^n` with `n ≥ 1` and
  `0 < ε < 1 / 4`, the randomized communication complexity `randComplexity` satisfies
  `R_ε(f) ≥ log₂ rank_{4ε}(F) - log₂(n / ε²) - C₀`. The hypothesis `n ≥ 1` is that of
  Newman's theorem (`newman_private_coins`), and `log₂(n / ε²)` is undefined at `n = 0`.

Remark: Lee and Shraibman conjectured that randomized communication complexity is bounded
above by a polynomial in the logarithm of approximate rank (the log-approximate-rank
conjecture). It is background only, not part of this statement: A. Chattopadhyay,
N. S. Mande and S. Sherif, "The log-approximate-rank conjecture is false", STOC (2019) and
*Journal of the ACM* 67 (2020), refuted it.

Sources: T. Lee and A. Shraibman, "Lower bounds in communication complexity", *Foundations and
Trends in Theoretical Computer Science* 3 (2009), Definition 4.1, Theorem 4.3 and
Conjecture 4.1, for approximate rank, the private-coin bound and the conjecture; I. Newman,
"Private vs. common random bits in communication complexity", *Information Processing
Letters* 39 (1991), 67–71, for the public-to-private conversion; A. Rao and A. Yehudayoff,
*Communication Complexity* (early draft), for the textbook account of both. -/
public theorem approxRank_of_private_coins :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (F : X → Y → ℝ),
      (∀ x y, F x y = if f x y then -1 else 1) →
      ∀ (c : ℕ) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 →
      ∀ (RA RB : Type) [Fintype RA] [Fintype RB] [Nonempty RA] [Nonempty RB]
        (p : Protocol (X × RA) (Y × RB)),
      p.depth = c → (∀ x y, (privateErrorProb p f x y : ℝ) ≤ ε) →
      (approxRank F (2 * ε) : ℝ) ≤ 2 ^ c) ∧
    ∃ C₀ : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
        (F : (Fin n → Bool) → (Fin n → Bool) → ℝ),
      (∀ x y, F x y = if f x y then -1 else 1) →
      Real.logb 2 (approxRank F (4 * ε)) - Real.logb 2 ((n : ℝ) / ε ^ 2) - C₀ ≤
        (randComplexity f ε : ℝ)
    := by
  constructor
  · intro X Y _ _ f F hF c ε _ _ RA RB _ _ _ _ p hd hp
    simpa only [hd] using private_bound f F hF ε RA RB p hp
  · exact ⟨2, randomized_bound⟩

end MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted
