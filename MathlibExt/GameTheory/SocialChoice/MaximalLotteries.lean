/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import MathlibExt.GameTheory.ZeroSumMinimax
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Maximal lotteries

Given a profile of strict rankings of the candidates, the majority margin of `a` over `b` is the
number of voters ranking `a` above `b` minus the number ranking `b` above `a` (`netPreference`).
A maximal lottery (`IsMaximalLottery`) is a probability distribution `p` on the candidates such
that, for every candidate `b`, the expected margin `∑ a, p a * M a b` of a candidate drawn from `p`
over `b` is nonnegative: a maximin strategy of the symmetric zero-sum game whose payoff matrix is
the majority margin matrix. With at least one candidate a maximal lottery exists, it puts
probability one on a Condorcet winner whenever there is one, and it is unique when the number of
voters is odd (`exists_isMaximalLottery_and_eq_of_odd`).

## Main definitions

* `IsMaximalLottery`: lotteries whose expected margin over every candidate is nonnegative.

## Main results

* `exists_isMaximalLottery_and_eq_of_odd`: existence, the Condorcet winner, and uniqueness for an
  odd number of voters.

## Implementation notes

A lottery is a point of Mathlib's `Convexity.StdSimplex ℝ C`. Existence comes from the library's
saddle point of a finite matrix game, applied to the margin matrix with the candidates numbered;
the game's value is zero, as the matrix is skew-symmetric. For uniqueness, every margin between two
distinct candidates is odd when the number of voters is odd, so modulo 2 every principal
submatrix of the margin matrix is `1 + J`, with `J` the all-ones matrix, whose determinant is
`1 + k` for size `k`; a principal submatrix of even size is therefore nonsingular. Two maximal
lotteries `p` and `q` both make the expected margin over every candidate in the union `S` of their
supports zero, and from them one builds a nonzero vector, supported on a subset of `S` of even
size, on which the corresponding principal submatrix vanishes, unless `p = q`.

Maximal lotteries are one ingredient of the randomized voting rule of Charikar, Ramakrishnan,
Wang and Wu, whose metric distortion is below `2.753`.

## References

* F. Brandt, *Rolling the dice: recent results in probabilistic social choice*, in U. Endriss
  (ed.), Trends in Computational Social Choice, AI Access (2017), 3–26, Section 1.2.
* M. Le Breton, *On the uniqueness of equilibrium in symmetric two-player zero-sum games with
  integer payoffs*, Économie publique 17 (2005/2), 187–195.
* M. Charikar, P. Ramakrishnan, K. Wang and H. Wu, *Breaking the metric voting distortion
  barrier*, SODA 2024, arXiv:2306.17838, Section 4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

open Finset MathlibExt.Order Matrix Convexity
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

/-- **Maximal lottery.** Given a profile of strict rankings `≻_v` of the candidates `C` by the
voters, let `M` be the skew-symmetric majority margin matrix,
`M_ab = |{v : a ≻_v b}| - |{v : b ≻_v a}|`. A maximal lottery is a probability distribution
`p ∈ Δ(C)` with `pᵀ M e_b = ∑_a p_a M_ab ≥ 0` for every candidate `b`.

Source: F. Brandt, "Rolling the dice: recent results in probabilistic social choice", in
U. Endriss (ed.), Trends in Computational Social Choice, AI Access (2017), 3–26 (read in the copy
posted by the author's group at the Technical University of Munich), Section 1.2, p. 7, after
G. Kreweras, "Aggregation of preference orderings", in Mathematics and Social Sciences I (1965),
73–79, and P. C. Fishburn, "Probabilistic social choice based on simple voting comparisons",
Review of Economic Studies 51(4) (1984), 683–692 (neither read here); also M. Charikar,
P. Ramakrishnan, K. Wang and H. Wu, "Breaking the metric voting distortion barrier", SODA 2024
(read in arXiv:2306.17838), Section 4. -/
def IsMaximalLottery (P : Profile C V) (p : StdSimplex ℝ C) : Prop :=
  ∀ b, 0 ≤ ∑ a, p.weights a * (netPreference P a b : ℝ)

/-! ### Skew-symmetry -/

-- A skew-symmetric quadratic form vanishes.
private theorem sum_sum_mul_eq_zero_of_antisymm {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : ι → ι → ℝ)
    (h : ∀ i j, A i j = -A j i) : ∑ i, ∑ j, r i * r j * A i j = 0 := by
  have key : ∑ i, ∑ j, r i * r j * A i j = ∑ i, ∑ j, -(r i * r j * A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [h y x]
    ring
  simp only [Finset.sum_neg_distrib] at key
  linarith

-- The expected margin of a weighting `r` of the candidates over `b`.
noncomputable def expectedMargin (P : Profile C V) (r : C → ℝ) (b : C) : ℝ :=
  ∑ a, r a * (netPreference P a b : ℝ)

-- The expected margins of `r` weighted by `s`, plus those of `s` weighted by `r`, vanish.
theorem sum_expectedMargin_add (P : Profile C V) (r s : C → ℝ) :
    ∑ b, s b * expectedMargin P r b + ∑ b, r b * expectedMargin P s b = 0 := by
  have h₁ : ∑ b, s b * expectedMargin P r b =
      ∑ b, ∑ a, s b * r a * (netPreference P a b : ℝ) := by
    simp only [expectedMargin, Finset.mul_sum, mul_assoc]
  have h₂ : ∑ b, r b * expectedMargin P s b =
      -∑ b, ∑ a, s b * r a * (netPreference P a b : ℝ) := by
    simp only [expectedMargin, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [netPreference_antisymm P b a, Int.cast_neg]
    ring
  rw [h₁, h₂]
  ring

-- A maximal lottery has expected margin zero over every candidate in the support of a maximal
-- lottery.
theorem expectedMargin_eq_zero {P : Profile C V} {p q : StdSimplex ℝ C} (hp : IsMaximalLottery P p)
    (hq : IsMaximalLottery P q) {b : C} (hb : 0 < q.weights b) :
    expectedMargin P p.weights b = 0 := by
  have h := sum_expectedMargin_add P p.weights q.weights
  have h₁ : ∀ x ∈ (univ : Finset C), 0 ≤ q.weights x * expectedMargin P p.weights x :=
    fun x _ => mul_nonneg (q.weights_nonneg x) (hp x)
  have h₂ : ∀ x ∈ (univ : Finset C), 0 ≤ p.weights x * expectedMargin P q.weights x :=
    fun x _ => mul_nonneg (p.weights_nonneg x) (hq x)
  have hs : ∑ x, q.weights x * expectedMargin P p.weights x = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg h₂]) (Finset.sum_nonneg h₁)
  have hb' := (Finset.sum_eq_zero_iff_of_nonneg h₁).1 hs b (mem_univ b)
  rcases mul_eq_zero.1 hb' with h | h
  · exact absurd h hb.ne'
  · exact h

/-! ### Odd margins -/

-- When the number of voters is odd, the margin between two distinct candidates is odd.
theorem odd_netPreference (P : Profile C V) (hodd : Odd (Fintype.card V)) {a b : C}
    (hab : a ≠ b) : Odd (netPreference P a b) := by
  classical
  have hiff : ∀ i ∈ (univ : Finset V), ¬ (P i).lt a b ↔ (P i).lt b a := fun i _ =>
    ⟨fun h => ((P i).total hab).resolve_left h, fun h h' => (P i).irrefl a ((P i).trans h' h)⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun i => (P i).lt a b)
  rw [Finset.filter_congr hiff, Finset.card_univ] at hsum
  have hcast : ((univ.filter fun i => (P i).lt a b).card : ℤ) +
      ((univ.filter fun i => (P i).lt b a).card : ℤ) = (Fintype.card V : ℤ) := by
    exact_mod_cast hsum
  have hn : netPreference P a b = (univ.filter fun i => (P i).lt a b).card -
      (univ.filter fun i => (P i).lt b a).card := by
    unfold netPreference
    congr 2
  obtain ⟨k, hk⟩ := hodd
  refine ⟨((univ.filter fun i => (P i).lt a b).card : ℤ) - k - 1, ?_⟩
  rw [hn]
  have : (Fintype.card V : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  omega

-- Modulo 2, the margins form the matrix `1 + J`.
theorem netPreference_cast_zmod_two (P : Profile C V) (hodd : Odd (Fintype.card V)) (a b : C) :
    (netPreference P a b : ZMod 2) = if a = b then 0 else 1 := by
  split_ifs with hab
  · rw [hab, netPreference_self, Int.cast_zero]
  · exact ZMod.intCast_eq_one_iff_odd.2 (odd_netPreference P hodd hab)

-- A principal submatrix of the margin matrix of even size has odd determinant.
theorem det_netPreference_cast_zmod_two (P : Profile C V) (hodd : Odd (Fintype.card V))
    (T : Finset C) (hT : Even T.card) :
    ((Matrix.of fun a b : T => netPreference P a b).det : ZMod 2) = 1 := by
  have hmap : (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of fun a b : T => netPreference P a b) =
      1 + replicateCol Unit (fun _ : T => (1 : ZMod 2)) *
        replicateRow Unit (fun _ : T => (1 : ZMod 2)) := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      netPreference_cast_zmod_two P hodd, Matrix.add_apply, Matrix.mul_apply]
    simp only [replicateCol_apply, replicateRow_apply, mul_one, Finset.univ_unique,
      Finset.sum_singleton, Matrix.one_apply, Subtype.ext_iff]
    split_ifs <;> decide
  rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, hmap,
    det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  rw [(ZMod.natCast_eq_zero_iff_even).2 hT, add_zero]

-- With an odd number of voters, a weighting supported on a set of even size whose expected margin
-- over every candidate of the set is zero is zero.
theorem eq_zero_of_expectedMargin_eq_zero (P : Profile C V) (hodd : Odd (Fintype.card V))
    (T : Finset C) (hT : Even T.card) (w : C → ℝ) (hw : ∀ a ∉ T, w a = 0)
    (hk : ∀ b ∈ T, expectedMargin P w b = 0) : w = 0 := by
  set K := Matrix.of fun a b : T => netPreference P a b
  have hdet : K.det ≠ 0 := fun h => by
    have := det_netPreference_cast_zmod_two P hodd T hT
    rw [h, Int.cast_zero] at this
    exact absurd this (by decide)
  have hdetR : ((Int.castRingHom ℝ).mapMatrix K).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (Int.cast_ne_zero).2 hdet
  have hv : (fun a : T => w a) ᵥ* (Int.castRingHom ℝ).mapMatrix K = 0 := by
    funext b
    have h := hk b b.2
    simp only [expectedMargin] at h
    rw [← Finset.sum_subset (subset_univ T) fun a _ ha => by rw [hw a ha, zero_mul]] at h
    rw [← Finset.sum_coe_sort T] at h
    simpa [vecMul, dotProduct, K] using h
  by_contra hne
  have hne' : (fun a : T => w a) ≠ 0 := by
    intro h0
    apply hne
    funext a
    by_cases ha : a ∈ T
    · exact congrFun h0 ⟨a, ha⟩
    · exact hw a ha
  exact hdetR (exists_vecMul_eq_zero_iff.1 ⟨_, hne', hv⟩)

/-! ### The theorem -/

/-- **Maximal lotteries exist, pick the Condorcet winner, and are unique for odd electorates.**
Given a profile of strict rankings of a finite nonempty set $C$ of candidates by
finitely many voters, with skew-symmetric majority margin matrix $M$,
$M_{ab} = \lvert \{v : a \succ_v b\} \rvert - \lvert \{v : b \succ_v a\} \rvert$, a maximal
lottery, a probability distribution $p \in \Delta(C)$ with $\sum_a p_a M_{ab} \ge 0$ for every
candidate $b$, exists; when there is a Condorcet winner, a candidate $a$ with $M_{ab} > 0$ for
every other candidate $b$, every maximal lottery puts probability one on it; and when the number
of voters is odd, the maximal lottery is unique.

Source's version: Brandt allows preferences with ties, and states the uniqueness for an odd
number of agents with strict preferences; Brandl, Brandt and Seedig and Le Breton take linear
orders. Brandt obtains the existence from von Neumann's minimax theorem, maximal lotteries being
the maximin strategies of the symmetric zero-sum game with payoff matrix $M$. Le Breton proves the
uniqueness for every symmetric two-player zero-sum game whose off-diagonal payoffs are odd
integers, as are the margins when the number of voters is odd, by showing that the support's
payoff submatrix with one row replaced by a row of ones has nonzero determinant; the proof here
shows instead that every principal submatrix of even size has odd determinant.

Source: F. Brandt, "Rolling the dice: recent results in probabilistic social choice", in
U. Endriss (ed.), Trends in Computational Social Choice, AI Access (2017), 3–26 (read in the copy
posted by the author's group at the Technical University of Munich), Section 1.2, p. 7, and the
Condorcet-consistency of maximal lotteries in Table 1.1, p. 15; F. Brandl, F. Brandt and
H. G. Seedig, "Consistent probabilistic social choice", Econometrica 84(5) (2016), 1839–1880 (read
in arXiv:1503.00694), Section 1, for the Condorcet winner; and, for the uniqueness, M. Le Breton,
"On the uniqueness of equilibrium in symmetric two-player zero-sum games with integer payoffs",
Économie publique 17 (2005/2), 187–195 (read in the journal's posting on OpenEdition), Sections 2
and 3, after G. Laffond, J.-F. Laslier and M. Le Breton, "A theorem on symmetric two-player
zero-sum games", Journal of Economic Theory 72 (1997), 426–431 (not read here). -/
theorem exists_isMaximalLottery_and_eq_of_odd [Nonempty C] (P : Profile C V) :
    (∃ p : StdSimplex ℝ C, IsMaximalLottery P p) ∧
    (∀ a, IsCondorcetWinner P a → ∀ p, IsMaximalLottery P p → p.weights a = 1) ∧
    (Odd (Fintype.card V) → ∀ p q, IsMaximalLottery P p → IsMaximalLottery P q → p = q) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Existence, from the saddle point of the margin game with the candidates numbered.
    set e := Fintype.equivFin C
    have hm : 0 < Fintype.card C := Fintype.card_pos
    set A : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
      Matrix.of fun i j => (netPreference P (e.symm i) (e.symm j) : ℝ) with hA
    obtain ⟨p₀, q₀, h₁, h₂⟩ := matrixGame_exists_isSaddlePointOn hm hm A
    have hpay : ∀ r s : Fin (Fintype.card C) → ℝ, r ⬝ᵥ (A *ᵥ s) =
        ∑ i, ∑ j, r i * s j * A i j := fun r s => by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hskew : ∀ i j, A i j = -A j i := fun i j => by
      simp only [hA, Matrix.of_apply]
      rw [netPreference_antisymm, Int.cast_neg]
    have hv : 0 ≤ p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) := by
      have h := h₁ q₀
      rw [hpay q₀.weights q₀.weights, sum_sum_mul_eq_zero_of_antisymm _ _ hskew] at h
      exact h
    refine ⟨p₀.map e.symm, fun b => ?_⟩
    have hw : ∀ a, (p₀.map e.symm).weights a = p₀.weights (e a) := fun a => by
      have := Finsupp.mapDomain_apply_of_injective e.symm.injective p₀.weights (e a)
      rw [Equiv.symm_apply_apply] at this
      exact this
    have hb := h₂ (StdSimplex.single (e b))
    simp only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec_single_one] at hb
    have hsum : ∑ a, (p₀.map e.symm).weights a * (netPreference P a b : ℝ) =
        p₀.weights ⬝ᵥ A.col (e b) := by
      simp only [hw, dotProduct, col_apply, hA, Matrix.of_apply]
      exact Fintype.sum_equiv e _ _ fun a => by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hsum]
    exact hv.trans hb
  · -- A Condorcet winner gets probability one.
    intro a ha p hp
    have hneg : ∀ x, x ≠ a → (netPreference P x a : ℝ) < 0 := fun x hx => by
      have := (majorityPrefers_iff_netPreference_pos P a x).1 (ha x hx)
      rw [netPreference_antisymm P x a, Int.cast_neg, neg_neg_iff_pos, Int.cast_pos]
      exact this
    have hle : ∀ x ∈ (univ : Finset C), p.weights x * (netPreference P x a : ℝ) ≤ 0 := by
      intro x _
      by_cases hx : x = a
      · rw [hx, netPreference_self, Int.cast_zero, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg x) (hneg x hx).le
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle).1
      (le_antisymm (Finset.sum_nonpos hle) (hp a))
    have hp0 : ∀ x, x ≠ a → p.weights x = 0 := fun x hx => by
      rcases mul_eq_zero.1 (hzero x (mem_univ x)) with h | h
      · exact h
      · exact absurd h (hneg x hx).ne
    have htot := p.total_of_fintype
    rw [← Finset.add_sum_erase _ _ (mem_univ a),
      Finset.sum_eq_zero fun x hx => hp0 x (ne_of_mem_erase hx), add_zero] at htot
    exact htot
  · -- Uniqueness for an odd number of voters.
    intro hodd p q hp hq
    set S := univ.filter fun a => 0 < p.weights a ∨ 0 < q.weights a with hS
    have hpS : ∀ a ∉ S, p.weights a = 0 := fun a ha => by
      simp only [hS, mem_filter, mem_univ, true_and, not_or, not_lt] at ha
      exact le_antisymm ha.1 (p.weights_nonneg a)
    have hqS : ∀ a ∉ S, q.weights a = 0 := fun a ha => by
      simp only [hS, mem_filter, mem_univ, true_and, not_or, not_lt] at ha
      exact le_antisymm ha.2 (q.weights_nonneg a)
    have hmS : ∀ b ∈ S, expectedMargin P p.weights b = 0 ∧ expectedMargin P q.weights b = 0 := by
      intro b hb
      simp only [hS, mem_filter, mem_univ, true_and] at hb
      rcases hb with hb | hb
      · exact ⟨expectedMargin_eq_zero hp hp hb, expectedMargin_eq_zero hq hp hb⟩
      · exact ⟨expectedMargin_eq_zero hp hq hb, expectedMargin_eq_zero hq hq hb⟩
    have hp1 := p.total_of_fintype
    have hq1 := q.total_of_fintype
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := fun a => p.weights a) (by rw [hp1]; exact one_ne_zero)
    have hcpos : 0 < p.weights c := lt_of_le_of_ne (p.weights_nonneg c) (Ne.symm hc)
    have hcS : c ∈ S := by simp [hS, hcpos]
    rcases Nat.even_or_odd S.card with heven | hoddS
    · -- The support of `p` would be killed by an even principal submatrix.
      have h0 := eq_zero_of_expectedMargin_eq_zero P hodd S heven p.weights hpS
        fun b hb => (hmS b hb).1
      have := congrFun h0 c
      exact absurd this hc
    · -- Kill the coordinate `c` and use the even set `S \ {c}`.
      set w : C → ℝ := fun a => p.weights c * (p.weights a - q.weights a) -
        (p.weights c - q.weights c) * p.weights a with hwdef
      have hwT : ∀ a ∉ S.erase c, w a = 0 := fun a ha => by
        by_cases hac : a = c
        · rw [hac, hwdef]
          ring
        · have haS : a ∉ S := fun h => ha (mem_erase.2 ⟨hac, h⟩)
          simp only [hwdef, hpS a haS, hqS a haS]
          ring
      have hwM : ∀ b ∈ S.erase c, expectedMargin P w b = 0 := fun b hb => by
        obtain ⟨hpb, hqb⟩ := hmS b (mem_of_mem_erase hb)
        have : expectedMargin P w b = p.weights c * (expectedMargin P p.weights b -
            expectedMargin P q.weights b) - (p.weights c - q.weights c) *
              expectedMargin P p.weights b := by
          simp only [expectedMargin, hwdef, sub_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, hpb, hqb]
        ring
      have hcard : Even (S.erase c).card := by
        rw [card_erase_of_mem hcS]
        obtain ⟨k, hk⟩ := hoddS
        exact ⟨k, by omega⟩
      have h0 := eq_zero_of_expectedMargin_eq_zero P hodd (S.erase c) hcard w hwT hwM
      have hsum : ∑ a, w a = 0 := by simp [h0]
      have hsum' : ∑ a, w a = -(p.weights c - q.weights c) := by
        simp only [hwdef, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]
        ring
      have hcq : p.weights c = q.weights c := by linarith
      ext a
      have ha := congrFun h0 a
      simp only [hwdef, hcq, sub_self, zero_mul, sub_zero, Pi.zero_apply] at ha
      have hqc : 0 < q.weights c := hcq ▸ hcpos
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd h hqc.ne'
      · linarith

end MathlibExt.GameTheory.SocialChoice
