/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # A signed residual certificate for greedy discounted decisions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GreedyResidualSpan

/-- **One-step return against a continuation table.** In a deterministic decision problem,
a state and action specify a real current reward and the next state. For discount $0≤d<1$
and a real continuation table, add the current reward to the discounted continuation. Here
rewards are not normalized by multiplying them by $1-d$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 5.2.1, p. 101, gives an error bound for
contraction iteration. The discounted decision operator is defined here. -/
def backup {S A : Type*} (d : ℝ) (r : S → A → ℝ) (next : S → A → S)
    (v : S → ℝ) (s : S) (a : A) := r s a + d * v (next s a)

/-- **Signed residuals bound both continuation error and greedy loss.** In a nonempty finite
state space with arbitrary actions, take a policy attaining the optimal Bellman equation for
$v$, and a policy greedy for an approximation $w$ with its own exact value $u$. If the greedy
one-step return minus $w$ lies everywhere in $[L,H]$, then $v-w≤H/(1-d)$ and $u-w≥L/(1-d)$.
At every state the greedy loss is nonnegative and at most $d(H-L)/(1-d)$. This depends on
the range of the residuals, not their common offset. The discount is in $[0,1)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 5.2.1, p. 101, bounds fixed-point error
in a complete metric space for a uniform contraction. The signed and policy-specific bounds
for these Bellman equations are proved here. -/
theorem certificate {S A : Type*} [Finite S] [Nonempty S] (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1)
    (r : S → A → ℝ) (next : S → A → S) (v w u : S → ℝ) (opt greedy : S → A)
    (vo : ∀ s, v s = backup d r next v s (opt s)) (vm : ∀ s a, backup d r next v s a ≤ v s)
    (wg : ∀ s a, backup d r next w s a ≤ backup d r next w s (greedy s))
    (ug : ∀ s, u s = backup d r next u s (greedy s)) (L H : ℝ)
    (res : ∀ s, backup d r next w s (greedy s) - w s ∈ Set.Icc L H) :
    ∀ s, v s - w s ≤ H / (1 - d) ∧ L / (1 - d) ≤ u s - w s ∧
      v s - u s ∈ Set.Icc 0 (d * (H - L) / (1 - d)) := by
  classical
  let _ := Fintype.ofFinite S
  have den := sub_pos.mpr h1
  obtain ⟨k, _, mx⟩ := Finset.exists_max_image Finset.univ (fun s => v s - w s) Finset.univ_nonempty
  obtain ⟨j, _, mn⟩ := Finset.exists_min_image Finset.univ (fun s => u s - w s) Finset.univ_nonempty
  obtain ⟨i, _, mu⟩ := Finset.exists_max_image Finset.univ (fun s => u s - v s) Finset.univ_nonempty
  have top (s : S) : v s - w s ≤ H / (1 - d) := by
    apply (mx s (Finset.mem_univ s)).trans; apply (le_div_iff₀ den).2
    have a := vo k; have b := wg k (opt k); have c := (res k).2
    dsimp [backup] at a b c
    have h := mul_le_mul_of_nonneg_left (mx (next k (opt k)) (Finset.mem_univ _)) hd
    linarith
  have bot (s : S) : L / (1 - d) ≤ u s - w s := by
    apply le_trans _ (mn s (Finset.mem_univ s)); apply (div_le_iff₀ den).2
    have a := ug j; have b := (res j).1; dsimp [backup] at a b
    have h := mul_le_mul_of_nonneg_left (mn (next j (greedy j)) (Finset.mem_univ _)) hd
    linarith
  have dom (s : S) : 0 ≤ v s - u s := by
    have a := ug i; have b := vm i (greedy i); dsimp [backup] at a b
    have h := mul_le_mul_of_nonneg_left (mu (next i (greedy i)) (Finset.mem_univ _)) hd
    by_contra! bad
    have pos : 0 < u i - v i := by linarith [mu s (Finset.mem_univ s)]
    nlinarith [mul_pos den pos]
  intro s; refine ⟨top s, bot s, dom s, ?_⟩
  have a := vo s; have b := ug s; have g := wg s (opt s); dsimp [backup] at a b g
  have z := mul_le_mul_of_nonneg_left
    (sub_le_sub (top (next s (opt s))) (bot (next s (greedy s)))) hd
  rw [← sub_div,← mul_div_assoc] at z; linarith

/-- **Sharpness on three states.** From state zero choose one of two absorbing states with
no immediate payoff. State one pays one per step and state two pays zero. An all-zero estimate
ties both initial actions; sending the player to state two is greedy but loses $d/(1-d)$.
The signed residuals take both zero and one. Thus no smaller constant multiplying their range
works uniformly for the stated discount $0\le d<1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 5.2.1, p. 101, gives a contraction estimate.
The three-state decision problem and its exact equality case are constructed here. -/
theorem sharp (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) :
    let r := fun (s : Fin 3) (_ : Bool) => if s=1 then (1 : ℝ) else 0
    let next := fun (s : Fin 3) (a : Bool) => if s=0 then (if a then 1 else 2) else s
    let w := fun _ : Fin 3 => (0 : ℝ)
    ∃ v u : Fin 3 → ℝ, (∀ s, v s = backup d r next v s true) ∧
      (∀ s a, backup d r next v s a ≤ v s) ∧ (∀ s, u s = backup d r next u s false) ∧
      (∀ s a, backup d r next w s a = backup d r next w s false) ∧
      Set.range (fun s => backup d r next w s false - w s) = ({0, 1} : Set ℝ) ∧
      v 0 - u 0 = d / (1 - d) := by
  intro r next w
  let v := fun s : Fin 3 => if s=0 then d / (1 - d) else if s=1 then 1 / (1 - d) else 0
  let u := fun s : Fin 3 => if s=1 then 1 / (1 - d) else 0
  have z : 0 ≤ d / (1 - d) := div_nonneg hd (sub_nonneg.mpr h1.le)
  have eq : 1 / (1 - d) = 1 + d * (1 / (1 - d)) := by field_simp [sub_ne_zero.mpr h1.ne']; ring
  simp only [div_eq_mul_inv, one_mul] at eq z
  refine ⟨v, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; fin_cases s <;> norm_num [v, backup, r, next, div_eq_mul_inv]; linarith
  · intro s a
    fin_cases s <;> cases a <;> norm_num [v, backup, r, next, div_eq_mul_inv] <;> linarith
  · intro s; fin_cases s <;> norm_num [u, backup, r, next, div_eq_mul_inv]; linarith
  · intro s a; simp [backup, w, r]
  · ext x; constructor
    · rintro ⟨s, rfl⟩; fin_cases s <;> norm_num [backup, w, r]
    · rintro (rfl|h)
      · exact ⟨0, by norm_num [backup, r, w]⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨1, by norm_num [backup, r, w]⟩
  · simp [v, u]

end MathlibExt.GameTheory.GreedyResidualSpan
