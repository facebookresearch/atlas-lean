/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.HadamardLemma
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Instances.Sign

/-!
# Smooth division by a power of the coordinate

The derivatives that vanish at zero determine whether a smooth real function admits a smooth
quotient by a coordinate power. Its remaining derivatives determine the quotient's derivatives.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace SmoothDivisionJets

/-- **Derivatives at zero after multiplying by a coordinate power.**
For natural numbers $n,m$ and a real function $g$ of class $C^n$ at zero, the $n$th derivative
of $x^m g(x)$ at zero is $\binom{n}{m}m!\,g^{(n-m)}(0)$ if $n\ge m$, and zero otherwise.
The zeroth derivative is the function itself.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.3, p. 68, asks about smooth division by $x$ and the quotient at zero. The higher derivative
formula follows here from the iterated product rule. -/
theorem derivative_of_power_factor {n m : ℕ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ n g 0) :
    iteratedDeriv n (fun x => x ^ m * g x) 0 =
      (n.choose m : ℝ) * m.factorial * iteratedDeriv (n - m) g 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg, Finset.sum_eq_single m]
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
  · intro i _ hi; rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi]; simp
  · intro hm
    have hn : n < m := by simpa [Finset.mem_range] using hm
    simp [Nat.choose_eq_zero_of_lt hn]

private theorem one_factor {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h₀ : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x * g x := by
  have hf' : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞ω) f univ := by simpa using hf.contDiffOn
  obtain ⟨G, hG, -, he⟩ := convex_univ.exists_contDiffOn_eq_add_apply_sub
    (n := ⊤) isOpen_univ (mem_univ (0 : ℝ)) hf'
  refine ⟨fun x => G x 1, (contDiffOn_univ.mp hG).clm_apply contDiff_const, fun x => ?_⟩
  have H := he x (mem_univ x)
  rw [h₀, zero_add, sub_zero] at H
  exact H.trans (by simpa [smul_eq_mul] using (G x).map_smul x (1 : ℝ))

private theorem factor_exists (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hv : ∀ k < m, iteratedDeriv k f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x ^ m * g x := by
  induction m generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ m ih =>
    obtain ⟨g, hg, he⟩ := one_factor hf (hv 0 (by omega))
    have hjet (k : ℕ) : iteratedDeriv (k + 1) f 0 = (k + 1 : ℝ) * iteratedDeriv k g 0 := by
      rw [funext he]
      simpa using derivative_of_power_factor (m := 1) ((contDiff_infty.mp hg (k + 1)).contDiffAt)
    obtain ⟨u, hu, hgu⟩ := ih hg (fun k hk => by
      have H := hv (k + 1) (by omega); rw [hjet] at H
      exact (mul_eq_zero.mp H).resolve_left (by positivity))
    refine ⟨u, hu, fun x => ?_⟩; rw [he, hgu, pow_succ]; ring

private theorem leading_derivative {m : ℕ} {f g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, f x = x ^ m * g x) : iteratedDeriv m f 0 = m.factorial * g 0 := by
  rw [funext he]
  simpa using derivative_of_power_factor (m := m) ((contDiff_infty.mp hg m).contDiffAt)

/-- **Vanishing derivatives characterize unique smooth division by a monomial.**
For a smooth function $f:\mathbb R\to\mathbb R$ and a natural number $m$, the derivatives of
orders $0,\ldots,m-1$ at zero all vanish if and only if there is a unique smooth real function
$g$ on the whole line with $f(x)=x^m g(x)$ for every $x$. The condition is empty for $m=0$.

Source: division by $x$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise 9.1.3, p. 68. Its
hint averages the first derivative along a segment; the first division uses that integral form
of Hadamard's lemma. The arbitrary order, uniqueness and converse are derived here. -/
theorem vanishing_iff_unique_factor {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    (∀ k < m, iteratedDeriv k f 0 = 0) ↔
      ∃! g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x ^ m * g x := by
  constructor
  · intro hv; obtain ⟨g, hg, he⟩ := factor_exists m hf hv
    refine ⟨g, ⟨hg, he⟩, ?_⟩
    rintro u ⟨hu, heu⟩; funext x
    by_cases hx : x = 0
    · subst x
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        ((leading_derivative hu heu).symm.trans (leading_derivative hg he))
    · exact mul_left_cancel₀ (pow_ne_zero _ hx) ((heu x).symm.trans (he x))
  · rintro ⟨g, ⟨hg, he⟩, -⟩ k hk
    rw [funext he, derivative_of_power_factor ((contDiff_infty.mp hg k).contDiffAt)]
    simp [Nat.choose_eq_zero_of_lt hk]

/-- **Local sign of a smooth function of finite vanishing order.**
If the derivatives of a smooth real function $f$ through order $m-1$ vanish at zero and
$f^{(m)}(0)\ne0$, then throughout some neighborhood of zero the sign of $f(x)$ is the sign
of $x^m f^{(m)}(0)$. This includes $x=0$ and permits $m=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.3, p. 68, asks for nonvanishing of the smooth quotient at zero when $f'(0)\ne0$. The
local sign conclusion for arbitrary finite order is derived here. -/
theorem eventually_sign {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℕ}
    (hv : ∀ k < m, iteratedDeriv k f 0 = 0) (hn : iteratedDeriv m f 0 ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), SignType.sign (f x) = SignType.sign (x ^ m * iteratedDeriv m f 0) := by
  obtain ⟨g, ⟨hg, he⟩, -⟩ := (vanishing_iff_unique_factor hf m).mp hv
  have H := leading_derivative hg he
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hg₀ : g 0 ≠ 0 := fun h => hn (by simp [H, h])
  have hsg := (continuousAt_sign_of_ne_zero hg₀).comp hg.continuous.continuousAt
  have heq : ∀ᶠ x in 𝓝 (0 : ℝ), SignType.sign (g x) = SignType.sign (g 0) :=
    hsg ((isOpen_discrete ({SignType.sign (g 0)} : Set SignType)).mem_nhds rfl)
  filter_upwards [heq] with x hx
  rw [he, H, sign_mul, sign_mul, sign_mul, sign_pos hfac, one_mul, hx]

end SmoothDivisionJets
