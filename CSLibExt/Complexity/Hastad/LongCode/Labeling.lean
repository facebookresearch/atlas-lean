/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Derandomizing independent labelings

If every vertex `i < N` of one side draws its label from a distribution `P i` and every vertex
`k < K` of the other side from `Q k`, independently, the expected value of a sum of edge
payoffs `∑_e F_e (σ (vi e)) (τ (vk e))` is `∑_e ∑_{a,b} P (vi e) a · Q (vk e) b · F_e a b`, so some
deterministic labelings reach it. We also record, in the `List` namespace, the list form of the
Cauchy–Schwarz inequality `(∑ x)² ≤ n ∑ x²` and two list-sum identities that pinned Mathlib does
not state for lists.

Source: N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley 2016, §1.1 (the
first-moment principle) and §2.1 (linearity of expectation).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad.LongCode

open Finset
open scoped BigOperators

/-- **Marginal of a product weight.** If `∑_a P i a = 1` for every `i`, then for every `i₀` and
`f : α → ℝ`, `∑_{σ : ι → α} (∏_i P i (σ i)) · f (σ i₀) = ∑_a P i₀ a · f a`. -/
theorem sum_prod_mul_apply {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ι → α → ℝ) (hP : ∀ i, ∑ a, P i a = 1) (i₀ : ι) (f : α → ℝ) :
    ∑ σ : ι → α, (∏ i, P i (σ i)) * f (σ i₀) = ∑ a, P i₀ a * f a := by
  let g (i : ι) (a : α) : ℝ := P i a * (if i = i₀ then f a else 1)
  calc ∑ σ : ι → α, (∏ i, P i (σ i)) * f (σ i₀) = ∑ σ : ι → α, ∏ i, g i (σ i) := by
        apply sum_congr rfl; intro σ _
        simp only [g, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ i, ∑ a, g i a := (Fintype.prod_sum g).symm
    _ = ∏ i, (if i = i₀ then ∑ a, P i₀ a * f a else 1) := by
        apply prod_congr rfl; intro i _
        by_cases hi : i = i₀
        · subst hi; simp [g]
        · simp [g, hi, hP]
    _ = _ := Fintype.prod_ite_eq' i₀ _

/-- **Extension of a labeling.** The labeling of `ℕ` that agrees with `s : Fin M → δ` below `M`
and is `d` from `M` on. -/
def extendLabel {δ : Type*} (d : δ) {M : ℕ} (s : Fin M → δ) (u : ℕ) : δ :=
  if h : u < M then s ⟨u, h⟩ else d

private theorem sum_list_map_comm {X γ : Type*} (s : Finset X) (l : List γ)
    (f : X → γ → ℝ) :
    ∑ x ∈ s, (l.map (f x)).sum = (l.map fun e => ∑ x ∈ s, f x e).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp [sum_add_distrib, ih]

/-- **Some labelings reach the expected payoff.** Let `P i` and `Q k` be probability distributions
on finite types `α` and `β` (nonnegative, summing to `1`), and let every edge `e` of a list `l`
join `vi e < N` and `vk e < K` with payoff `F e : α → β → ℝ`. Then there are labelings `σ`, `τ`
with `∑_e ∑_{a,b} P (vi e) a · Q (vk e) b · F e a b ≤ ∑_e F e (σ (vi e)) (τ (vk e))`. -/
theorem exists_labeling_ge_expectation {α β γ : Type*} [Fintype α] [Fintype β] (a₀ : α) (b₀ : β)
    (N K : ℕ) (P : ℕ → α → ℝ) (Q : ℕ → β → ℝ) (hP0 : ∀ i a, 0 ≤ P i a)
    (hP1 : ∀ i, ∑ a, P i a = 1) (hQ0 : ∀ k b, 0 ≤ Q k b) (hQ1 : ∀ k, ∑ b, Q k b = 1)
    (l : List γ) (vi vk : γ → ℕ) (hl : ∀ e ∈ l, vi e < N ∧ vk e < K) (F : γ → α → β → ℝ) :
    ∃ σ : ℕ → α, ∃ τ : ℕ → β,
      (l.map fun e => ∑ a, ∑ b, P (vi e) a * Q (vk e) b * F e a b).sum ≤
        (l.map fun e => F e (σ (vi e)) (τ (vk e))).sum := by
  classical
  let Φ : (Fin N → α) × (Fin K → β) → ℝ := fun st =>
    (l.map fun e => F e (extendLabel a₀ st.1 (vi e)) (extendLabel b₀ st.2 (vk e))).sum
  let Wt : (Fin N → α) × (Fin K → β) → ℝ := fun st =>
    (∏ i : Fin N, P i.val (st.1 i)) * ∏ k : Fin K, Q k.val (st.2 k)
  have : Nonempty ((Fin N → α) × (Fin K → β)) := ⟨(fun _ => a₀, fun _ => b₀)⟩
  obtain ⟨st, -, hst⟩ := exists_max_image (univ : Finset ((Fin N → α) × (Fin K → β))) Φ
    univ_nonempty
  refine ⟨extendLabel a₀ st.1, extendLabel b₀ st.2, ?_⟩
  have hWt0 : ∀ x, 0 ≤ Wt x := fun x =>
    mul_nonneg (prod_nonneg fun i _ => hP0 _ _) (prod_nonneg fun k _ => hQ0 _ _)
  have hWt1 : ∑ x, Wt x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Wt, ← mul_sum, ← sum_mul]
    rw [← Fintype.prod_sum (fun (i : Fin N) a => P i.val a),
      ← Fintype.prod_sum (fun (k : Fin K) b => Q k.val b)]
    simp [hP1, hQ1]
  have hexp : ∑ x, Wt x * Φ x =
      (l.map fun e => ∑ a, ∑ b, P (vi e) a * Q (vk e) b * F e a b).sum := by
    simp only [Φ, ← List.sum_map_mul_left]
    rw [sum_list_map_comm]
    congr 1; apply List.map_congr_left; intro e he
    obtain ⟨h1, h2⟩ := hl e he
    have hx : ∀ x : (Fin N → α) × (Fin K → β),
        extendLabel a₀ x.1 (vi e) = x.1 ⟨vi e, h1⟩ ∧
          extendLabel b₀ x.2 (vk e) = x.2 ⟨vk e, h2⟩ := by
      intro x; simp [extendLabel, h1, h2]
    simp only [hx, Wt]
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum]
    have inner : ∀ s : Fin N → α, ∑ t : Fin K → β, (∏ k : Fin K, Q k.val (t k)) *
        F e (s ⟨vi e, h1⟩) (t ⟨vk e, h2⟩) = ∑ b, Q (vk e) b * F e (s ⟨vi e, h1⟩) b := fun s =>
      sum_prod_mul_apply (fun (k : Fin K) b => Q k.val b) (fun k => hQ1 k) ⟨vk e, h2⟩ _
    simp only [inner]
    rw [sum_prod_mul_apply (fun (i : Fin N) a => P i.val a) (fun i => hP1 i) ⟨vi e, h1⟩
      (fun a => ∑ b, Q (vk e) b * F e a b)]
  calc _ = ∑ x, Wt x * Φ x := hexp.symm
    _ ≤ ∑ x, Wt x * Φ st :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hst x (mem_univ _)) (hWt0 x)
    _ = Φ st := by rw [← sum_mul, hWt1, one_mul]

end Cslib.Complexity.Hastad.LongCode

namespace List

/-- **Cauchy–Schwarz over a list.** `(∑_{e ∈ l} f e)² ≤ |l| · ∑_{e ∈ l} (f e)²`. -/
theorem sq_sum_map_le_length_mul_sum_map_sq {γ : Type*} (l : List γ) (f : γ → ℝ) :
    (l.map f).sum ^ 2 ≤ l.length * (l.map fun e => f e ^ 2).sum := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length)))
    (f := fun i => f l[i])
  have e1 : ∀ g : γ → ℝ, (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
    intro g; rw [← List.sum_ofFn]; congr 1; simp [List.ofFn_getElem_eq_map]
  rw [e1, e1]; simpa using this

/-- **Counting by indicators.** `|l.filter P| = ∑_{e ∈ l} [P e]` in `ℝ`. -/
theorem length_filter_eq_sum_map_ite {γ : Type*} (l : List γ) (P : γ → Bool) :
    ((l.filter P).length : ℝ) = (l.map fun e => if P e then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih => by_cases h : P e <;> simp [h, ih]; ring

/-- **Sum of shifted values over a list.** `∑_{e ∈ l} (f e - c) = ∑_{e ∈ l} f e - |l| · c`. -/
theorem sum_map_sub_const {γ : Type*} (l : List γ) (f : γ → ℝ) (c : ℝ) :
    (l.map fun e => f e - c).sum = (l.map f).sum - l.length * c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

end List
