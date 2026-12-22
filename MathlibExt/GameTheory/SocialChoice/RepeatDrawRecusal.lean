/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Repeated selections after a single recusal -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RepeatDrawRecusal
open Finset

/-- **Probability of naming one nominee on every draw from a common available slate.**
The positive weights $w$ sum to one. Nobody is absent with probability $u$; exactly
nominee $j$ is absent with probability $a_j$. Each draw uses the weights renormalized
on the remaining names. Conditional on that slate the draws are independent. The
formula below is used for one and two draws; an absent name can never win a draw.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns selection
outcomes. The weighted slate and common recusal experiment are specified here. -/
def reading {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (u : ℝ) (a : I → ℝ) (i : I)
    (k : ℕ) := (w i) ^ k * (u+∑ j ∈ univ.erase i, a j / (1 - w j) ^ k)

/-- **One named repeat resolves all the ambiguity left by the winner frequencies.**
For at least two nominees with weights strictly between zero and one, let $d_i$
be the observed winner frequency divided by $w_i$, with the observed total one.
Every compatible absence law has $a_i=(1-w_i)(T-d_i)$ and
$u=\sum_i d_i-(n-1)T$, for exactly the parameters $T$ at least every $d_i$ and at
most $\sum_i d_i/(n-1)$. An empty interval is impossible data. Thus the admissible
probability of no absence runs from zero to the value at the smallest such $T$
whenever data are possible. The unconditional probability that one fixed nominee
wins both draws, with the same slate on both, distinguishes any two of these laws.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, supplies the
selection context. The interval of recusal laws and the identifying repeat are derived here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (w d : I → ℝ) (star : I)
    (many : 2 ≤ Fintype.card I) (pos : ∀ i, w i ∈ Set.Ioo 0 1)
    (mass : ∑ i, w i = 1) (obs : ∑ i, w i * d i = 1) :
    let n : ℝ := Fintype.card I
    let U := fun T => (∑ i, d i) - (n - 1) * T
    let A := fun T i => (1 - w i) * (T - d i)
    let law := fun u (a : I → ℝ) => 0≤u ∧ (∀ i, 0≤a i) ∧ u+∑ i, a i=1 ∧
      ∀ i, reading w u a i 1=w i * d i
    (∀ u a, law u a ↔ ∃ T, (∀ i, d i≤T) ∧ T≤(∑ i, d i) / (n - 1) ∧ u=U T ∧ a=A T) ∧
      ∀ u a v b, law u a → law v b → reading w u a star 2=reading w v b star 2 → u=v ∧ a=b := by
  classical
  intro n U A law
  have ns : (2 : ℝ)≤n := by dsimp [n]; exact_mod_cast many
  have den := fun i => sub_pos.mpr (pos i).2
  have weight i := (pos i).1
  have sumA T : (∑ i, A T i)=(n - 1) * T - (∑ i, d i) + 1 := by
    have e i : A T i=T - d i - T * w i + w i * d i := by dsimp [A]; ring
    simp_rw [e]; rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,← mul_sum, mass, obs]
    simp [n]; ring
  have rate T i : A T i / (1 - w i)=T - d i := by dsimp [A]; field_simp [(den i).ne']
  have trunc i (f : I → ℝ) : (∑ j ∈ univ.erase i, f j)=(∑ j, f j) - f i := by
    linarith only [sum_erase_add (s := univ) f (mem_univ i)]
  have rule u a : law u a ↔ ∃ T, (∀ i, d i≤T) ∧ T≤(∑ i, d i) / (n - 1) ∧ u=U T ∧ a=A T := by
    constructor
    · rintro ⟨uz, az, total, report⟩; let T := u+∑ j, a j / (1 - w j)
      have ai : a=A T := by
        funext i; have e := report i; simp only [reading, pow_one, trunc] at e
        have cancel := mul_left_cancel₀ (weight i).ne' e
        have z : a i / (1 - w i)=T - d i := by dsimp [T]; linarith only [cancel]
        have s := (div_eq_iff (den i).ne').1 z; dsimp [A]; linarith only [s]
      rw [ai, sumA] at total; have ui : u=U T := by dsimp [U]; linarith only [total]
      refine ⟨T, ?_, (le_div_iff₀ (show 0<n - 1 by linarith)).2 ?_, ui, ai⟩
      · intro i; rw [ai] at az; exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (az i) (den i))
      · dsimp [U] at ui; nlinarith only [ui, uz]
    · rintro ⟨T, lo, hi, rfl, rfl⟩; have b := (le_div_iff₀ (show 0<n - 1 by linarith)).1 hi
      refine ⟨by dsimp [U]; nlinarith only [b],
        fun i => mul_nonneg (den i).le (sub_nonneg.mpr (lo i)),
        by rw [sumA]; dsimp [U]; ring, ?_⟩
      intro i; dsimp [reading]
      simp only [pow_one, rate, trunc, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul]; dsimp [U, n]; ring
  refine ⟨rule, ?_⟩; intro u a v b old new both
  obtain ⟨T, _, _, rfl, rfl⟩ := (rule ..).1 old; obtain ⟨S, _, _, rfl, rfl⟩ := (rule ..).1 new
  let F := univ.erase star
  have mulw := mul_left_cancel₀ (pow_ne_zero 2 (weight star).ne') both
  have ii : ∀ t j, A t j / (1 - w j) ^ 2=(t - d j) / (1 - w j) := by
    intro t j; dsimp [A]; field_simp [(den j).ne']
  change U T + (∑ j ∈ F, A T j / (1 - w j) ^ 2)=U S + (∑ j ∈ F, A S j / (1 - w j) ^ 2) at mulw
  simp only [ii, div_eq_mul_inv, sub_mul, sum_sub_distrib,← mul_sum] at mulw
  have cardF : (F.card : ℝ)=n - 1 := by
    dsimp [F, n]
    rw [card_erase_of_mem (mem_univ star), card_univ, Nat.cast_sub (by omega)]; norm_num
  have nonempty : F.Nonempty := card_pos.mp (by exact_mod_cast (show (0 : ℝ)<F.card by linarith))
  have z : (∑ j ∈ F, (1 - w j)⁻¹)>n - 1 := by
    have h1 : (∑ _j ∈ F, (1 : ℝ))=n - 1 := by simpa using cardF
    rw [← h1]; apply sum_lt_sum_of_nonempty nonempty
    intro i _; rw [← one_div, (lt_div_iff₀ (den i))]; linarith only [weight i]
  have eq : (T - S) * ((∑ j ∈ F, (1 - w j)⁻¹) - (n - 1))=0 := by
    dsimp [U] at mulw; nlinarith only [mulw]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr z).ne')
  rw [same]; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.RepeatDrawRecusal
