/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ExpanderChernoff
public import MathlibExt.Probability.MedianOfMeans
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# A single expander walk through affine block seeds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5, pp. 123–124.
The problem asks for near-optimal sampling parameters and suggests medians along an expander. The
finite scheme and its sufficient parameters are proved here; no unproved efficient graph-family
construction is asserted. -/

public section

namespace ProbabilityTheory.ExpanderBlocks

open Finset MathlibExt.Combinatorics.SpectralExpander MathlibExt.Probability.MedianOfMeans
open MathlibExt.GraphTheory.SpectralExpanderWanted
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
private noncomputable abbrev μ {A : Type} [Fintype A] (f : A → ℝ) := univ.expect f
private abbrev Seed (F : Type) := F × F

/-- **Affine sample at one block position.**
Choose a slope and intercept uniformly from a finite field. At label $u$, return $au+b$.
Distinct labels give pairwise uniform samples; a zero slope is a legitimate seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1), p. 123; its hint uses pairwise-independent blocks. This affine-field implementation and its seed law are used here. -/
@[expose] def sample (s : F × F) (u : F) := s.1 * u + s.2

private lemma rearrange {A : Type} [Fintype A] (g : A → A) (hg : Function.Injective g) (f : A → ℝ) :
    μ (fun a ↦ f (g a)) = univ.expect f := by
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  simp only [μ, expect_eq_sum_div_card]; exact congrArg (fun z : ℝ ↦ z / _) (Equiv.sum_comp e f)

omit [DecidableEq F] in
private lemma marginal (u : F) (f : F → ℝ) : μ (fun s ↦ f (sample s u)) = univ.expect f := by
  let g (s : Seed F) := (s.1, sample s u)
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; obtain rfl : a = c := congrArg Prod.fst h
    exact Prod.ext rfl (add_left_cancel (show a * u + b = a * u + d from congrArg Prod.snd h))
  refine (rearrange g inj (fun s ↦ f s.2)).trans ?_
  simp [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, nsmul_eq_mul,
    Fintype.card_prod]; field_simp

omit [DecidableEq F] in
private lemma pair (u v : F) (hu : u ≠ v) (f : F → ℝ) :
    μ (fun s ↦ f (sample s u) * f (sample s v)) = (univ.expect f) ^ 2 := by
  let g (s : Seed F) := (sample s u, sample s v)
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : a * u + b = c * u + d := congrArg Prod.fst h
    have h2 : a * v + b = c * v + d := congrArg Prod.snd h
    have h0 : (a - c) * (u - v) = 0 := by linear_combination h1 - h2
    have ac := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hu))
    subst c; exact Prod.ext rfl (add_left_cancel h1)
  refine (rearrange g inj (fun s ↦ f s.1 * f s.2)).trans ?_
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    Fintype.card_prod, Nat.cast_mul]; ring

/-- **Average of one seeded block.**
At $k$ distinct field labels a block makes $k$ queries to $f$ using just the slope and
intercept. On a zero slope these are repeated physical queries, not independent samples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1), p. 123; the exercise asks to estimate a uniform mean. This block average is the estimator amplified here. -/
@[expose] noncomputable def block (u : Fin k ↪ F) (f : F → ℝ) (s : F × F) :=
  univ.expect fun i ↦ f (sample s (u i))

omit [DecidableEq F] in
/-- **Exact squared error of one block.**
For positive block size over a finite field, averaging over the affine seed gives population
variance divided by $k$. This applies to a general real score and needs no independence of
triples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1), p. 123; its hint proposes pairwise averaging. This finite variance identity is proved here for affine blocks. -/
theorem block_variance [NeZero k] (u : Fin k ↪ F) (f : F → ℝ) :
    univ.expect (fun s ↦ (block u f s - univ.expect f) ^ 2) =
      (univ.expect fun x ↦ (f x - univ.expect f) ^ 2) / k := by
  let h x := f x - univ.expect f
  have hz : univ.expect h = 0 := by
    simp only [h, expect_sub_distrib, expect_const univ_nonempty, sub_self]
  have cross (i j : Fin k) : μ (fun s ↦ h (sample s (u i)) * h (sample s (u j))) =
      if i = j then μ (fun x ↦ h x ^ 2) else 0 := by
    split_ifs with H
    · subst j; simp only [← sq]; exact marginal (u i) (fun x ↦ h x ^ 2)
    · rw [pair _ _ (u.injective.ne H), hz]; norm_num
  have ctr s : (block u f s - univ.expect f) * k = ∑ i, h (sample s (u i)) := by
    rw [block, Fintype.expect_eq_sum_div_card]; simp only [h, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sub_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k) : (k : ℝ) ≠ 0)]; ring
  have eq : (univ.expect fun s ↦ ((block u f s - univ.expect f) * k) ^ 2) =
      k * μ (fun x ↦ h x ^ 2) := by
    simp only [ctr, sq, sum_mul, mul_sum, expect_sum_comm]
    change (∑ i : Fin k, ∑ j : Fin k, μ (fun s ↦ h (sample s (u j)) * h (sample s (u i)))) = _
    simp only [cross, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq]
  simp only [mul_pow, ← expect_mul] at eq
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne k))).mpr
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)) (by linear_combination eq)

private lemma mark {A : Type} [Fintype A] (X : A → ℝ) (θ : ℝ) (bad : A → Prop) [DecidablePred bad]
    (h : ∀ x, bad x → θ ^ 2 ≤ X x ^ 2) :
    (univ.expect fun x ↦ if bad x then (1 : ℝ) else 0) * θ ^ 2 ≤ univ.expect fun x ↦ X x ^ 2 := by
  rw [expect_mul]; apply expect_le_expect; intro x _; split_ifs with H
  · simpa using h x H
  · simp [sq_nonneg]

/-- **Single-block averaging and hitting bounds.**
Over a finite field, a bounded score has probability at most $1/(kε^2)$ of strict error beyond
$ε>0$. For a set of positive density $p$, a block misses it with probability at most
$(1-p)/(kp)$. The second estimate uses indicator variance rather than a range-only bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1)–(2), pp. 123–124; these explicit one-block failure bounds are proved here before the walk amplification. -/
theorem block_bounds [NeZero k] (u : Fin k ↪ F) (f : F → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {ε : ℝ} (he : 0 < ε) (T : Finset F) :
    (univ.expect fun s ↦ if ε < |block u f s - univ.expect f| then (1 : ℝ) else 0) ≤
      1 / (k * ε ^ 2) ∧
    let p := T.card / (Fintype.card F : ℝ)
    0 < p → (univ.expect fun s ↦ if ∀ i, sample s (u i) ∉ T then (1 : ℝ) else 0) ≤
      (1 - p) / (k * p) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hm : univ.expect f ∈ Set.Icc 0 1 := ⟨expect_nonneg (fun x _ ↦ (hf x).1),
    (expect_le_expect (s := univ) (fun x _ ↦ (hf x).2)).trans_eq (expect_const univ_nonempty _)⟩
  constructor
  · have H := mark (fun s ↦ block u f s - univ.expect f) ε
      (fun s ↦ ε < |block u f s - univ.expect f|)
      (fun x h ↦ (sq_le_sq.mpr (by simpa [abs_of_pos he] using h.le)))
    rw [block_variance] at H
    have hvar : (univ.expect fun x ↦ (f x - univ.expect f) ^ 2) ≤ 1 := by
      apply (expect_le_expect (g := fun _ ↦ (1 : ℝ)) (fun x _ ↦ ?_)).trans_eq
        (expect_const univ_nonempty 1)
      nlinarith only [(hf x).1, (hf x).2, hm.1, hm.2,
        mul_nonneg (show 0 ≤ 1 - (f x - univ.expect f) by linarith [(hf x).2, hm.1])
        (show 0 ≤ 1 + (f x - univ.expect f) by linarith [(hf x).1, hm.2])]
    rw [le_div_iff₀ (by positivity)]; nlinarith only [(le_div_iff₀ hk).mp H, hvar]
  · intro p hp; let g (x : F) : ℝ := if x ∈ T then 1 else 0
    have hy : univ.expect g = p := by simp [Fintype.expect_eq_sum_div_card, g, p]
    have hvar : (univ.expect fun x ↦ (g x - univ.expect g) ^ 2) = p * (1 - p) := by
      have eq x : (g x - univ.expect g) ^ 2 = g x * (1 - 2 * p) + p ^ 2  := by
        rw [hy]; dsimp [g]; split_ifs <;> ring
      simp_rw [eq]; rw [expect_add_distrib, ← expect_mul, expect_const univ_nonempty, hy]; ring
    have H := mark (fun s ↦ block u g s - univ.expect g) p
      (fun s ↦ ∀ i, sample s (u i) ∉ T) (fun s hs ↦ by
      have z : block u g s = 0 := by simp [block, g, hs]
      rw [z, hy]; simp)
    rw [block_variance, hvar] at H
    rw [le_div_iff₀ (by positivity)]; apply le_of_mul_le_mul_right (a := p) _ hp
    nlinarith only [(le_div_iff₀ hk).mp H]

/-- **Deterministic median on one seed trajectory.**
With $t$ moves use all $t+1$ visited vertices, including the initial seed. Take the upper
middle block mean when the length is even. Values equal to an accuracy endpoint are good.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1), p. 123; the hint asks for a median of averages. This definition fixes the median and indexing conventions. -/
@[expose] noncomputable def estimate (u : Fin k ↪ F) (f : F → ℝ) (w : Fin (t + 1) → F × F) :=
  sampleMedian fun i ↦ block u f (w i)

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {D : ℕ} {lam : ℝ}
private noncomputable abbrev C₀ := chernoff_bound_expander_walk.choose
private lemma cpos : 0 < C₀ := chernoff_bound_expander_walk.choose_spec.1
omit [DecidableEq V] in
private lemma walk_mono (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsSpectralExpander G D lam)
    (hd : 0 < D) (t : ℕ) (P Q : (Fin (t + 1) → V) → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ w, P w → Q w) : walkProb G D hG.1 hd t P ≤ walkProb G D hG.1 hd t Q := by
  unfold walkProb; apply sum_le_sum; intro w _
  split_ifs with ha hb hc <;> try exact le_rfl
  · exact (hb (h w ha)).elim
  · exact mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ div_nonneg
      (by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num) (by positivity))

omit [DecidableEq V] in
private lemma half_bad (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsSpectralExpander G D lam)
    (hd : 0 < D) (hl : lam ≤ 1 / 8) (B : V → Prop) [DecidablePred B]
    (hb : (univ.expect fun v ↦ if B v then (1 : ℝ) else 0) ≤ 1 / 8) (t : ℕ) :
    walkProb G D hG.1 hd t (fun w ↦ t + 1 ≤ 2 * (univ.filter fun i ↦ B (w i)).card) ≤
      2 * Real.exp (-(C₀ / 16 * (t + 1))) := by
  classical
  let b (v : V) : ℝ := if B v then 1 else 0
  have H := chernoff_bound_expander_walk.choose_spec.2 V G D lam hG hd b
    (fun v ↦ by dsimp [b]; split_ifs <;> norm_num) t (1 / 4) (by norm_num)
  apply (walk_mono G hG hd t _ _ ?_).trans (H.trans_eq ?_)
  · intro w hw; apply le_trans _ (le_abs_self _)
    have hf : (1 / (t + 1 : ℝ)) * ∑ i, b (w i) ≥ 1 / 2 := by
      rw [mul_comm, ← div_eq_mul_one_div]; change (1 / 2 : ℝ) ≤ _ / _
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < t + 1)]; simp only [b, sum_boole]
      have hh : (t : ℝ) + 1 ≤ 2 * ((univ.filter fun i ↦ B (w i)).card : ℝ) := by exact_mod_cast hw
      linarith
    change univ.expect b ≤ _ at hb; rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at hb
    simp only [one_div] at hf ⊢; change (Fintype.card V : ℝ)⁻¹ * ∑ i, b i ≤ 1 / 8 at hb
    linarith
  · congr 2; unfold C₀; ring

/-- **Averaging and hitting on the same kind of seed walk.**
There is an absolute $c>0$. For any finite field and a supplied positive-degree spectral expander
on its affine seeds with normalized bound at most $1/8$, a walk of $t$ moves has either failure
probability at most $2e^{-c(t+1)}$: for estimation take $kε^2\ge8$; for hitting a set of density
at least $ε>0$ take $kε\ge8$. Each visit uses $k$ calls. No independence between blocks is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1)–(2), pp. 123–124;
both are requests. The finite bounds here combine the affine block estimates with the
expander-walk Chernoff bound of §4.2, Theorem 4.22. -/
theorem sampler : ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (G : SimpleGraph (F × F)) [DecidableRel G.Adj] (D : ℕ) (lam : ℝ)
    (hG : IsSpectralExpander G D lam)
    (hd : 0 < D) (_hl : lam ≤ 1 / 8) (t k : ℕ) [NeZero k] (u : Fin k ↪ F) (ε : ℝ) (_he : 0 < ε),
    (∀ f : F → ℝ, (∀ x, f x ∈ Set.Icc 0 1) → 8 ≤ k * ε ^ 2 →
      walkProb G D hG.1 hd t (fun w ↦ ε < |estimate u f w - univ.expect f|) ≤
        2 * Real.exp (-(c * (t + 1)))) ∧
    (∀ T : Finset F, ε ≤ T.card / (Fintype.card F : ℝ) → 8 ≤ k * ε →
      walkProb G D hG.1 hd t (fun w ↦ ∀ j i, sample (w j) (u i) ∉ T) ≤
        2 * Real.exp (-(c * (t + 1)))) := by
  refine ⟨C₀ / 16, div_pos cpos (by norm_num), ?_⟩
  intro F _ _ _ G _ D lam hG hd hl t k _ u ε he; constructor
  · intro f hf hk
    let B (s : F × F) := ε < |block u f s - univ.expect f|
    have hb := (block_bounds u f hf he ∅).1
    have hb' : (univ.expect fun s ↦ if B s then (1 : ℝ) else 0) ≤ 1 / 8 :=
      hb.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    apply (walk_mono G hG hd t _ _ ?_).trans (half_bad G hG hd hl B hb' t)
    intro w hw; by_contra! h
    have same (i : Fin (t + 1)) : block u f (w i) ∉
        Set.Icc (univ.expect f - ε) (univ.expect f + ε) ↔
        B (w i) := by
      dsimp [B]; rw [← not_le, abs_le]; apply not_congr
      constructor <;> intro z <;> constructor <;> linarith [z.1, z.2]
    have H := sampleMedian_mem_Icc (fun i ↦ block u f (w i)) (a := univ.expect f - ε)
      (b := univ.expect f + ε) (by simpa only [same] using h)
    change estimate u f w ∈ _ at H
    apply hw.not_ge; rw [abs_le]; exact ⟨by linarith [H.1], by linarith [H.2]⟩
  · intro T hp hk
    let B (s : F × F) := ∀ i, sample s (u i) ∉ T
    have hpos : 0 < T.card / (Fintype.card F : ℝ) := he.trans_le hp
    have H := (block_bounds u (fun _ ↦ 0) (fun _ ↦ by constructor <;> norm_num) he T).2 hpos
    have hden : 8 ≤ (k : ℝ) * (T.card / (Fintype.card F : ℝ)) :=
      hk.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
    have hb : (univ.expect fun s ↦ if B s then (1 : ℝ) else 0) ≤ 1 / 8 :=
      H.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    apply (walk_mono G hG hd t _ _ ?_).trans (half_bad G hG hd hl B hb t)
    intro w hw; have hall : ∀ i, B (w i) := hw
    simp [filter_true_of_mem (fun i _ ↦ hall i)]

/-- **One trajectory from a start and a sequence of port labels.**
Given a bijective labeling of every neighborhood, the next seed is selected using exactly
one port. Only the resulting trajectory is used, never the other branches of the walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1), p. 123; the hint walks among the block seeds. This is the deterministic traversal given the sampled ports. -/
@[expose] def draw (G : SimpleGraph V) (port : ∀ x, Fin D ≃ G.neighborSet x)
    (start : V) (r : Fin t → Fin D) : Fin (t + 1) → V :=
  Fin.induction start (fun i v ↦ (port v (r i)).val)

private abbrev legal (G : SimpleGraph V) (w : Fin (t + 1) → V) :=
  ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ)

private def paths (G : SimpleGraph V) (port : ∀ x, Fin D ≃ G.neighborSet x) (t : ℕ) :
    (V × (Fin t → Fin D)) ≃ {w : Fin (t + 1) → V // legal G w} where
  toFun a := ⟨draw G port a.1 a.2, fun i ↦ (port _ (a.2 i)).property⟩
  invFun w := (w.val 0, fun i ↦ (port (w.val i.castSucc)).symm ⟨w.val i.succ, w.property i⟩)
  left_inv a := by
    rcases a with ⟨v, r⟩; apply Prod.ext
    · rfl
    · funext i; exact (port _).symm_apply_apply _
  right_inv w := by
    apply Subtype.ext; funext i; induction i using Fin.induction with
    | zero => rfl
    | succ i ih => simp only [draw, Fin.induction_succ] at *; rw [ih]; simp

omit [DecidableEq V] in
/-- **Uniform port sampling realizes the graph-theoretic walk law.**
For a positive-degree regular graph with a fixed neighborhood enumeration, a uniform start
and independent uniform ports give the weighted walk probability on every trajectory event.
Thus concentration proved for the matrix walk applies to this actual sampling procedure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5, pp. 123–124; the walk-law bridge and its finite seed count are verified here for the supplied seed graph. -/
theorem draw_law (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree D)
    (hd : 0 < D) (port : ∀ x, Fin D ≃ G.neighborSet x) (t : ℕ) (P : (Fin (t + 1) → V) → Prop)
    [DecidablePred P] : (univ.expect fun a : V × (Fin t → Fin D) ↦
      if P (draw G port a.1 a.2) then (1 : ℝ) else 0) = walkProb G D hr hd t P := by
  classical
  let L := legal (t := t) G
  let z : ℝ := 1 / (Fintype.card V * (D : ℝ) ^ t)
  have weight (w : Fin (t + 1) → V) : (1 / Fintype.card V : ℝ) * ∏ i : Fin t,
      G.adjMatrix ℝ (w i.castSucc) (w i.succ) / D = if L w then z else 0 := by
    split_ifs with H
    · have HH (i : Fin t) : G.adjMatrix ℝ (w i.castSucc) (w i.succ) = 1 :=
        ite_eq_left (H i)
      simp only [HH, prod_const, card_univ, Fintype.card_fin, z, one_div, mul_inv_rev, inv_pow]
      ring
    · obtain ⟨i, hi⟩ := not_forall.mp H
      rw [prod_eq_zero (mem_univ i) (by simp [SimpleGraph.adjMatrix_apply, hi]), mul_zero]
  let f (w : Fin (t + 1) → V) : ℝ := if P w then 1 else 0
  have H := Equiv.sum_comp (paths G port t) (fun w ↦ f w.val)
  have bridge : ∑ a : V × (Fin t → Fin D), f (draw G port a.1 a.2) = ∑ w with L w, f w := by
    rw [sum_subtype _ (by simp : ∀ x, x ∈ univ.filter L ↔ L x)]; exact H
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
  change (∑ a : V × (Fin t → Fin D), f (draw G port a.1 a.2)) * _ = _
  rw [bridge, sum_mul, sum_filter, walkProb]; apply sum_congr rfl; intro w _
  rw [weight]; by_cases l : L w <;> by_cases p : P w <;> simp [l, p, f, z, one_div]

omit [Field F] [DecidableEq F] in
/-- **Tuning queries and exact bit widths.**
For failure target $0<δ\le1$ choose $t=\lceil\ln(2/δ)/c\rceil$ moves when the walk bound is
$2e^{-c(t+1)}$. Block sizes $\lceil8/ε^2\rceil$ and $\lceil8/ε\rceil$ suffice respectively.
For field order $2^s$ and degree $2^b$, $2s+bt$ fair bits encode the start and all ports;
$k(t+1)$ queries are indexed by visits and positions. No rounding of non-dyadic uniforms
is assumed. Blocks require $k$ distinct labels in the field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5(1)–(2), p. 123;
the exercise gives asymptotic budgets. Here the finite schedule and dyadic seed-space equivalence
are derived explicitly. -/
theorem budgets (s b : ℕ) (q : Fintype.card F = 2 ^ s) {c ε δ : ℝ} (hc : 0 < c) (he : 0 < ε)
    (hδ : δ ∈ Set.Ioc 0 1) : let t := ⌈Real.log (2 / δ) / c⌉₊
    2 * Real.exp (-(c * (t + 1))) ≤ δ ∧ 8 ≤ (⌈8 / ε ^ 2⌉₊ : ℝ) * ε ^ 2 ∧ 8 ≤ (⌈8 / ε⌉₊ : ℝ) * ε ∧
    Nonempty ((Fin (2 * s + b * t) → Bool) ≃ ((F × F) × (Fin t → Fin (2 ^ b)))) ∧
    ∀ k : ℕ, Fintype.card (Fin (t + 1) × Fin k) = k * (t + 1) := by
  intro t
  have ht := (div_le_iff₀ hc).mp (Nat.le_ceil (Real.log (2 / δ) / c))
  have hex : Real.exp (-(c * (t + 1))) ≤ (Real.exp (Real.log (2 / δ)))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  rw [Real.exp_log (div_pos (by norm_num) hδ.1)] at hex
  refine ⟨?_, (div_le_iff₀ (sq_pos_of_pos he)).mp (Nat.le_ceil _),
    (div_le_iff₀ he).mp (Nat.le_ceil _), ⟨Fintype.equivOfCardEq ?_⟩, fun k ↦ by simp [Nat.mul_comm]⟩
  · calc _ ≤ 2 * (2 / δ)⁻¹ := by linarith
         _ = _ := by field_simp
  · simp [q, pow_add, pow_mul, two_mul]

omit [Field F] [DecidableEq F] in
/-- **Uniform projection to the requested bit domain.**
For $m$ output bits and $k$ block labels, choose field bit width $s=\max(1,m,\lceil\log_2 k\rceil)$.
A field of size $2^s$ has enough distinct labels and admits a projection with uniform $m$-bit
output. Pulling back the score (or a target-set indicator) preserves its uniform mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.5, pp. 123–124;
this width choice and equal-fiber encoding relate the affine-block construction to the exercise's
bit-word domain. -/
theorem layout (m k : ℕ) (q : Fintype.card F = 2 ^ max 1 (max m (Nat.clog 2 k))) :
    Nonempty (Fin k ↪ F) ∧ ∃ π : F → (Fin m → Bool), ∀ f : (Fin m → Bool) → ℝ,
      univ.expect (fun a ↦ f (π a)) = univ.expect f := by
  let s := max 1 (max m (Nat.clog 2 k)); have hm : m ≤ s := (le_max_left ..).trans (le_max_right ..)
  constructor
  · apply Function.Embedding.nonempty_of_card_le; rw [Fintype.card_fin, q]
    exact (Nat.le_pow_clog (by decide) k).trans (Nat.pow_le_pow_right (by decide)
      ((le_max_right ..).trans (le_max_right ..)))
  · let e : F ≃ ((Fin m → Bool) × (Fin (s-m) → Bool)) := Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_add]
      rw [Nat.add_sub_of_le hm]; exact q)
    refine ⟨fun a ↦ (e a).1, fun f ↦ ?_⟩
    simp only [Fintype.expect_eq_sum_div_card, ← Fintype.card_congr e.symm]
    rw [Equiv.sum_comp e (fun z ↦ f z.1), Fintype.sum_prod_type]
    simp [nsmul_eq_mul, ← mul_sum, Fintype.card_prod]; field_simp

end ProbabilityTheory.ExpanderBlocks
