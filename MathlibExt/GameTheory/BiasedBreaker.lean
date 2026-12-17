/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.BiasedBreaker

open Finset
variable {α : Type*} [DecidableEq α]

private noncomputable def wt (L : ℝ) (M B e : Finset α) : ℝ :=
  if Disjoint e B then L ^ (e ∩ M).card / L ^ e.card else 0

private noncomputable def pot (F : Finset (Finset α)) (L : ℝ) (M B : Finset α) : ℝ :=
  ∑ e ∈ F, wt L M B e

private noncomputable def danger (F : Finset (Finset α)) (L : ℝ) (M B : Finset α) (v : α) : ℝ :=
  ∑ e ∈ F, if v ∈ e then wt L M B e else 0

private lemma wt_nn {L : ℝ} (h : 1 ≤ L) (M B e : Finset α) : 0 ≤ wt L M B e := by
  have : 0 ≤ L := by linarith
  unfold wt; split <;> positivity

private lemma dn {L : ℝ} (h : 1 ≤ L) (F : Finset (Finset α)) (M B : Finset α) (v : α) :
    0 ≤ danger F L M B v :=
  sum_nonneg fun e _ => ite_nonneg (wt_nn h M B e) le_rfl

private lemma kill (F : Finset (Finset α)) (L : ℝ) (M B : Finset α) (v : α) :
    pot F L M (insert v B) + danger F L M B v = pot F L M B := by
  unfold pot danger; rw [← sum_add_distrib]; apply sum_congr rfl; intro e _
  by_cases hv : v ∈ e <;> simp [wt, disjoint_insert_right, hv]

private lemma danger_anti {L : ℝ} (h : 1 ≤ L) (F : Finset (Finset α))
    (M : Finset α) {B C : Finset α} (hbc : B ⊆ C) (v : α) :
    danger F L M C v ≤ danger F L M B v := by
  apply sum_le_sum; intro e _; by_cases he : Disjoint e C
  · simp [wt,he,he.mono_right hbc]
  · have h₀ : wt L M C e = 0 := by simp [wt,he]
    by_cases hv : v ∈ e <;> simp only [hv,ite_true,ite_false,h₀,le_refl]
    exact wt_nn h ..

private lemma bound_wt {L : ℝ} (h : 1 ≤ L) (M B X e : Finset α) :
    wt L (M ∪ X) B e ≤ L ^ X.card * wt L M B e := by
  have hL : 0 < L := by linarith
  by_cases dis : Disjoint e B
  · simp only [wt,dis,ite_true, ← mul_div_assoc, ← pow_add]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hL.le _)
    apply pow_le_pow_right₀ h
    rw [inter_union_distrib_left, Nat.add_comm]
    exact (card_union_le ..).trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  · simp [wt,dis]

private lemma bound_danger {L : ℝ} (h : 1 ≤ L) (F : Finset (Finset α)) (M B X : Finset α) (v : α) :
    danger F L (M ∪ X) B v ≤ L ^ X.card * danger F L M B v := by
  unfold danger; rw [mul_sum]; apply sum_le_sum; intro e _
  by_cases hv : v ∈ e <;> simp only [hv,ite_true,ite_false,mul_zero,le_refl]
  exact bound_wt h ..

private lemma gain (F : Finset (Finset α)) (L : ℝ) (M B : Finset α) {v : α} (hv : v ∉ M) :
    pot F L (insert v M) B = pot F L M B + (L-1) * danger F L M B v := by
  unfold pot danger; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro e _
  by_cases hd : Disjoint e B <;> by_cases he : v ∈ e <;>
    simp [wt, hd, he, inter_insert_of_mem, inter_insert_of_notMem, hv, pow_succ]; ring

private lemma many_gain {L : ℝ} (hL : 1 ≤ L) (F : Finset (Finset α)) (M B X : Finset α)
    {d : ℝ} (dis : Disjoint X M) (hd : ∀ v ∈ X, danger F L M B v ≤ d) :
    pot F L (M ∪ X) B ≤ pot F L M B + (L ^ X.card - 1) * d := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert v X hv ih =>
    obtain ⟨hvM,hXM⟩ := disjoint_insert_left.mp dis
    have hi := ih hXM (fun x hx => hd x (mem_insert_of_mem hx))
    rw [Finset.union_insert, gain F L _ B (by simp [hvM,hv]), card_insert_of_notMem hv, pow_succ]
    have h₁ := bound_danger hL F M B X v
    have h₂ := mul_le_mul_of_nonneg_left (hd v (mem_insert_self ..))
      (pow_nonneg (by linarith : 0 ≤ L) X.card)
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (sub_nonneg.mpr hL)
    linarith only [hi,h₃]

private lemma greedy {L : ℝ} (hL : 1 ≤ L) (F : Finset (Finset α)) (M : Finset α) (q : ℕ)
    (B S : Finset α) : ∃ U ⊆ S, U.card = min q S.card ∧
    pot F L M (B ∪ U) ≤ pot F L M B ∧ ∀ x ∈ S \ U,
    pot F L M (B ∪ U) + U.card * danger F L M (B ∪ U) x ≤ pot F L M B := by
  induction q generalizing B S with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp,by simp⟩
  | succ q ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅,by simp,by simp,by simp,by simp⟩
    obtain ⟨y,hy,hm⟩ := exists_max_image S (danger F L M B) hS
    obtain ⟨U,hU,hcard,hle,hr⟩ := ih (insert y B) (S.erase y)
    have hyU : y ∉ U := fun h => notMem_erase y S (hU h)
    have hcut := kill F L M B y
    have hD := dn hL F M B y
    refine ⟨insert y U,insert_subset hy (hU.trans (erase_subset ..)),?_,?_,?_⟩
    · rw [card_insert_of_notMem hyU,hcard]; have := card_erase_add_one hy; omega
    · rw [union_insert,← insert_union]; linarith
    · intro x hx; obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
      have hn : x ≠ y ∧ x ∉ U := by simpa using hxU
      have e := hr x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn.1,hxS⟩,hn.2⟩)
      have hB : B ⊆ insert y B ∪ U := (subset_insert y B).trans subset_union_left
      have d := (danger_anti hL F M hB x).trans (hm x hxS)
      rw [union_insert,← insert_union,card_insert_of_notMem hyU,Nat.cast_succ,add_mul,one_mul]
      linarith

/-- **Positions after Maker's turn.** On a finite board $V$, Maker opens a round by taking
$p$ free sites, or all remaining sites if fewer are free. A fixed response rule returns the
sites Breaker takes from the current free set. A later position follows by adding that
response to Breaker's sites and making the next legal Maker move. The two sets in the
relation record all sites accumulated by the respective players.

Source: E. L. Sundberg, [*Extremal hypergraphs for the biased Erdős–Selfridge theorem*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i1p26/pdf),
Electronic Journal of Combinatorics 20(1), P26 (2013), §2, Theorem 1 and Claim 1; the finite
reachability relation and final partial turn convention are used here. -/
inductive AfterMaker (V : Finset α) (p : ℕ) (reply : Finset α → Finset α → Finset α) :
    Finset α → Finset α → Prop where
  | first (X : Finset α) (hX : X ⊆ V) (hs : X.card = min p V.card) : AfterMaker V p reply X ∅
  | next {M B : Finset α} (prev : AfterMaker V p reply M B) (X : Finset α)
      (hX : X ⊆ (V \ (M ∪ B)) \ reply M B)
      (hs : X.card = min p (((V \ (M ∪ B)) \ reply M B).card)) :
      AfterMaker V p reply (M ∪ X) (B ∪ reply M B)

private theorem safe_of_root (V : Finset α) (F : Finset (Finset α)) (p q : ℕ)
    (L : ℝ) (hL : 1 < L) (hpow : L ^ p = q + 1)
    (hinit : (∑ e ∈ F, 1 / L ^ e.card) < 1 / ((q : ℝ) + 1)) :
    ∃ reply : Finset α → Finset α → Finset α,
      (∀ M B, reply M B ⊆ V \ (M ∪ B) ∧ (reply M B).card = min q (V \ (M ∪ B)).card) ∧
      ∀ M B, AfterMaker V p reply M B → ∀ e ∈ F, ¬e ⊆ M := by
  classical
  choose R hsub hcard hle hgreedy using fun M B => greedy hL.le F M q B (V \ (M ∪ B))
  refine ⟨R,fun M B => ⟨hsub M B,hcard M B⟩,?_⟩
  intro M B hist
  have inv : Disjoint M B ∧ pot F L M B < 1 := by
    induction hist with
    | first X hX hs =>
      refine ⟨by simp,?_⟩
      have gain₀ : pot F L X ∅ ≤ L^X.card * (∑ e ∈ F, 1 / L^e.card) := by
        unfold pot; rw [mul_sum]; apply sum_le_sum; intro e _
        simpa [wt] using bound_wt hL.le (∅ : Finset α) ∅ X e
      have bound := pow_le_pow_right₀ hL.le (hs.le.trans (min_le_left ..))
      have pos : 0 < (q : ℝ) + 1 := by positivity
      have strict := (lt_div_iff₀ pos).mp hinit
      have nn : 0 ≤ ∑ e ∈ F, 1 / L^e.card := sum_nonneg fun _ _ => by positivity
      rw [hpow] at bound; nlinarith [mul_le_mul_of_nonneg_right bound nn]
    | @next M B prev X hX hs ih =>
      obtain ⟨dis,old⟩ := ih
      have hu := hsub M B; have hc := hcard M B; have hl := hle M B
      have free x (hx : x ∈ V \ (M ∪ B)) : x ∉ M ∧ x ∉ B := by
        simpa using (mem_sdiff.mp hx).2
      have xfree x (hx : x ∈ X) := mem_sdiff.mp (hX hx)
      have xm : Disjoint X M := disjoint_left.mpr fun x hx => (free x (xfree x hx).1).1
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · intro x hx hb; rcases mem_union.mp hx with hm|hx
        · rcases mem_union.mp hb with hb|hr
          · exact disjoint_left.mp dis hm hb
          · exact (free x (hu hr)).1 hm
        · rcases mem_union.mp hb with hb|hr
          · exact (free x (xfree x hx).1).2 hb
          · exact (xfree x hx).2 hr
      rcases X.eq_empty_or_nonempty with rfl|hne
      · simpa using hl.trans_lt old
      obtain ⟨a,ha,hmax⟩ := exists_max_image X (danger F L M (B ∪ R M B)) hne
      have ha' := hX ha; have greedy' := hgreedy M B a ha'
      have sz : (R M B).card = q := by
        rw [hc,min_eq_left]; by_contra! hbad
        have heq : R M B = V \ (M ∪ B) := eq_of_subset_of_card_le hu (by omega)
        exact (mem_sdiff.mp ha').2 (heq ▸ (mem_sdiff.mp ha').1)
      have dg := dn hL.le F M (B ∪ R M B) a
      have inc := many_gain hL.le F M (B ∪ R M B) X xm hmax
      have bound := pow_le_pow_right₀ hL.le (hs.le.trans (min_le_left ..))
      rw [hpow] at bound; rw [sz] at greedy'
      nlinarith only [inc,greedy',old,mul_le_mul_of_nonneg_right bound dg]
  intro e he hf
  have hv : wt L M B e = 1 := by
    rw [wt,ite_eq_left (inv.1.mono_left hf),inter_eq_left.mpr hf,div_self (by positivity)]
  have bound := single_le_sum (f := wt L M B) (fun _ _ => wt_nn hL.le ..) he
  change wt L M B e ≤ pot F L M B at bound; linarith [inv.2]

/-- **Biased Erdős–Selfridge criterion.** On a finite board $V$ with target family $F$, Maker
aims to occupy all sites of a target; Breaker tries to prevent this. They take $p,q>0$ free
sites, respectively, per turn (all remaining sites on a short final turn), with Maker first.
For the real root $L>1$ satisfying $L^p=q+1$, suppose the initial sum of $L^{-|e|}$ over
targets $e$ is less than $1/(q+1)$. Breaker then has a legal position-dependent reply rule
under which Maker never completes a target, regardless of Maker's choices.

Source: E. L. Sundberg, [*Extremal hypergraphs for the biased Erdős–Selfridge theorem*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i1p26/pdf),
Electronic Journal of Combinatorics 20(1), P26 (2013), §2, Theorem 1 (Beck) and Claim 1.
For the unbiased case see P. Erdős and J. L. Selfridge, [*On a Combinatorial Game*](https://www.renyi.hu/~p_erdos/1973-10.pdf),
J. Combinatorial Theory A 14 (1973), pp. 298–300. -/
theorem exists_winning_reply (V : Finset α) (F : Finset (Finset α)) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hinit : (∑ e ∈ F, 1 / (((q : ℝ) + 1) ^ ((p : ℝ)⁻¹)) ^ e.card) < 1 / ((q : ℝ) + 1)) :
    ∃ reply : Finset α → Finset α → Finset α,
      (∀ M B, reply M B ⊆ V \ (M ∪ B) ∧ (reply M B).card = min q (V \ (M ∪ B)).card) ∧
      ∀ M B, AfterMaker V p reply M B → ∀ e ∈ F, ¬e ⊆ M := by
  have base : 1 < (q : ℝ) + 1 := by exact_mod_cast (show 1 < q + 1 by omega)
  have e : 0 < (p : ℝ) := by exact_mod_cast hp
  exact safe_of_root V F p q _ (Real.one_lt_rpow base (inv_pos.mpr e))
    (Real.rpow_inv_natCast_pow (by positivity) hp.ne') hinit

end MathlibExt.GameTheory.BiasedBreaker
