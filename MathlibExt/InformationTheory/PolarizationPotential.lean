/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Weak polarization along fair binary branches

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemmas 16.5.13–16.5.14, pp. 335–337.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.PolarizationPotential

open Real Finset

/-- **Endpoint potential.** At $x\in[0,1]$, the potential is the square root of the distance
to the nearer endpoint.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.13, pp. 335–336 (potential). -/
noncomputable def potential (x : ℝ) := √(min x (1-x))

private lemma sqrt_pair {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    (√(1-u) + √(1+u))/2 ≤ 1-u^2/8 := by
  let a := √(1-u)
  let b := √(1+u)
  have ha : a^2 = 1-u := sq_sqrt (by linarith)
  have hb : b^2 = 1+u := sq_sqrt (by linarith)
  have hab : (a*b)^2 = 1-u^2 := by rw [mul_pow, ha, hb]; ring
  change (a+b)/2 ≤ _
  nlinarith only [ha, hb, hab, sq_nonneg (1-a*b), sq_nonneg (1-(a+b)/2)]

private lemma sqrt_split {x δ θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hd : θ * x ≤ δ) (hd' : δ ≤ x) :
    (√(x-δ) + √(x+δ))/2 ≤ (1-θ^2/16)*√x := by
  rcases hx.eq_or_lt with rfl | hx
  · have : δ = 0 := by linarith
    simp [this]
  have hratio : θ ≤ δ/x := (le_div_iff₀ hx).2 hd
  have h := sqrt_pair (hθ.trans hratio) ((div_le_one hx).2 hd')
  have hsq := pow_le_pow_left₀ hθ hratio 2
  have haux : (√(1-δ/x) + √(1+δ/x))/2 ≤ 1-θ^2/16 := by nlinarith [sq_nonneg θ]
  have hm : x-δ = x*(1-δ/x) := by field_simp
  have hp : x+δ = x*(1+δ/x) := by field_simp
  rw [hm, hp, sqrt_mul hx.le, sqrt_mul hx.le]
  linarith only [mul_le_mul_of_nonneg_left haux (sqrt_nonneg x)]

/-- **One fair split contracts the potential.** Let $0<\theta\le1$ and $0\le x\le1$.
If the two equally likely children $x-\delta,x+\delta$ stay in the interval and
$\delta\ge\theta\min(x,1-x)$, their average potential is at most $(1-\theta^2/16)\phi(x)$.
This includes $x=0$ and $x=1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.13, pp. 335–336 (one-step estimate). -/
theorem split_le {x δ θ : ℝ} (hx : x ∈ Set.Icc 0 1) (hθ : 0 < θ)
    (hd : θ * min x (1 - x) ≤ δ) (hlo : 0 ≤ x - δ) (hhi : x + δ ≤ 1) :
    (potential (x-δ) + potential (x+δ))/2 ≤ (1-θ^2/16)*potential x := by
  unfold potential
  rcases le_total x (1-x) with h | h
  · rw [min_eq_left h] at hd ⊢
    exact (div_le_div_of_nonneg_right (add_le_add (sqrt_le_sqrt (min_le_left ..))
      (sqrt_le_sqrt (min_le_left ..))) (by norm_num)).trans (sqrt_split hx.1 hθ.le hd (by linarith))
  · rw [min_eq_right h] at hd ⊢
    have hh := sqrt_split (sub_nonneg.mpr hx.2) hθ.le hd (show δ ≤ 1-x by linarith)
    have h₁ := sqrt_le_sqrt (min_le_right (x-δ) (1-(x-δ)))
    have h₂ := sqrt_le_sqrt (min_le_right (x+δ) (1-(x+δ)))
    rw [show 1-(x-δ) = 1-x+δ by ring, show 1-(x+δ) = 1-x-δ by ring] at *
    linarith only [h₁,h₂,hh]

/-- **Fair symmetric tree.** A history $u$ of $j$ fair bits has mass $2^{-j}$. Its value is
$X_j(u)\in[0,1]$. The two extensions by a bit have values $x\pm\delta$ in either order,
where $x=X_j(u)$ and $\delta\ge\theta\min(x,1-x)$ may depend on the entire history.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.13 and (16.14), pp. 335–336. GRS derive a
relative lower bound on the fair split from the polarizing process assumptions. Here that bound
is taken directly as a hypothesis at each history of an arbitrary binary tree. -/
structure FairSplit (X : (j : ℕ) → (Fin j → Bool) → ℝ) (θ : ℝ) : Prop where
  in_unit : ∀ j u, X j u ∈ Set.Icc 0 1
  split : ∀ j u, ∃ δ, θ * min (X j u) (1-X j u) ≤ δ ∧ ∃ b : Bool,
    X (j+1) (Fin.cons b u) = X j u - δ ∧ X (j+1) (Fin.cons (!b) u) = X j u + δ

private lemma sum_children {j : ℕ} (f : (Fin (j + 1) → Bool) → ℝ) :
    ∑ u, f u = ∑ u : Fin j → Bool, (f (Fin.cons false u) + f (Fin.cons true u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) ↦ Bool)).sum_comp, Fintype.sum_prod_type_right]
  simp [Fin.consEquiv_apply, add_comm]

/-- **Mean potential and middle-band probability.** Let $0<\theta\le1$ and label every node of a
binary tree by $x\in[0,1]$. Its children have labels $x\pm\delta$ in either order, where
$\delta\ge\theta\min\{x,1-x\}$ can depend on the node. Each branch is selected with
probability $1/2$. Write $c=1-\theta^2/16$ and $\phi(x)=\sqrt{\min\{x,1-x\}}$. At any depth
$j$ the mean of $\phi$ is at most $c^j$. For every $a>0$ the fraction of labels in $[a,1-a]$
is at most $c^j/\sqrt a$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, proof of Lemma 16.5.14, pp. 336–337, iterates the
potential bound and applies Markov’s inequality at the chosen exponential threshold. Here the
middle-band estimate is stated for every positive cutoff $a$ at each depth of a fair tree
satisfying the relative split condition.
-/
theorem tree_bounds {X : (j : ℕ) → (Fin j → Bool) → ℝ} {θ : ℝ}
    (h : FairSplit X θ) (hθ : θ ∈ Set.Ioc 0 1) (j : ℕ) :
    let c := 1-θ^2/16
    (∑ u, potential (X j u))/(2:ℝ)^j ≤ c^j ∧ ∀ a : ℝ, 0 < a →
      (#{u | X j u ∈ Set.Icc a (1-a)} : ℝ)/(2:ℝ)^j ≤ c^j/√a := by
  classical
  let c := 1-θ^2/16
  have hc : 0 ≤ c := by dsimp [c]; nlinarith [pow_le_pow_left₀ hθ.1.le hθ.2 2]
  have hsum (k : ℕ) : ∑ u, potential (X k u) ≤ (2:ℝ)^k*c^k := by
    induction k with
    | zero =>
      simp only [univ_unique, sum_singleton, pow_zero, one_mul]
      apply Real.sqrt_le_one.mpr; exact (min_le_left ..).trans (h.in_unit ..).2
    | succ k ih =>
      rw [sum_children, pow_succ, pow_succ]
      calc _ ≤ ∑ u : Fin k → Bool, 2*c*potential (X k u) := by
                 apply sum_le_sum; intro u _
                 obtain ⟨δ,hd,b,hl,hr⟩ := h.split k u
                 have hlo := (h.in_unit (k+1) (Fin.cons b u)).1
                 have hhi := (h.in_unit (k+1) (Fin.cons (!b) u)).2
                 rw [hl] at hlo; rw [hr] at hhi
                 have hs := split_le (h.in_unit k u) hθ.1 hd hlo hhi
                 cases b <;> simp only [Bool.not_false, Bool.not_true] at hl hr <;>
                   rw [← hl, ← hr] at hs <;> dsimp [c] <;> linarith
           _ = _ := (mul_sum ..).symm
           _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*c by positivity)]
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsum j), fun a ha ↦ ?_⟩
  let S := univ.filter fun u ↦ X j u ∈ Set.Icc a (1-a)
  have hm : (S.card : ℝ)*√a ≤ ∑ u, potential (X j u) := calc
    _ = ∑ _u ∈ S, √a := by simp
    _ ≤ ∑ u ∈ S, potential (X j u) := sum_le_sum fun u hu ↦ sqrt_le_sqrt
      (le_min (mem_filter.mp hu).2.1 (by linarith [(mem_filter.mp hu).2.2]))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦ sqrt_nonneg _
  rw [le_div_iff₀ (sqrt_pos.mpr ha), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (hm.trans (hsum j)).trans_eq (mul_comm ..)

/-- **Weak exponential polarization.** Let $0<\theta\le1$ and label every node of a binary tree by
$x\in[0,1]$. Its children have labels $x\pm\delta$ in either order, where
$\delta\ge\theta\min\{x,1-x\}$ can depend on the node. Each branch is selected with
probability $1/2$. Put $\alpha=(1-\theta^2/16)^{1/4}$. Then $0<\alpha<1$ and, at depth $j$ for
every $j\ge0$, the fraction of nodes whose labels belong to $[\alpha^{2j},1-\alpha^{2j}]$ is
at most $\alpha^{2j}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.3, Lemma 16.5.14, pp. 336–337 (even-time weak polarization;
closed middle band here). -/
theorem weak_polarization {X : (j : ℕ) → (Fin j → Bool) → ℝ} {θ : ℝ}
    (h : FairSplit X θ) (hθ : θ ∈ Set.Ioc 0 1) :
    let α := √(√(1-θ^2/16))
    α ∈ Set.Ioo 0 1 ∧ ∀ j : ℕ,
      (#{u | X j u ∈ Set.Icc (α^(2*j)) (1-α^(2*j))} : ℝ)/(2:ℝ)^j ≤ α^(2*j) := by
  let c := 1-θ^2/16
  let α := √(√c)
  have hc : 0 < c := by dsimp [c]; nlinarith [pow_le_pow_left₀ hθ.1.le hθ.2 2]
  have hc₁ : c < 1 := by dsimp [c]; nlinarith [sq_pos_of_pos hθ.1]
  have hα : 0 < α := sqrt_pos.mpr (sqrt_pos.mpr hc)
  have hα₁ : α < 1 := by simpa [α] using sqrt_lt_sqrt (sqrt_nonneg c) (sqrt_lt_sqrt hc.le hc₁)
  have h4 : α^4 = c := by rw [show (4:ℕ) = 2*2 by decide, pow_mul]; simp [α, hc.le]
  refine ⟨⟨hα,hα₁⟩, fun j ↦ ?_⟩
  apply ((tree_bounds h hθ j).2 (α^(2*j)) (pow_pos hα _)).trans
  change c^j / √(α^(2*j)) ≤ α^(2*j)
  rw [Nat.mul_comm 2 j, pow_mul, sqrt_sq (pow_nonneg hα.le j), div_le_iff₀ (pow_pos hα _),
    ← h4, ← pow_mul, ← pow_succ, ← pow_mul]
  apply pow_le_pow_of_le_one hα.le hα₁.le; omega

end MathlibExt.InformationTheory.PolarizationPotential
