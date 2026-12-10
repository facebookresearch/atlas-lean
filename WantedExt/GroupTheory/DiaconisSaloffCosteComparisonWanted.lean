/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Diaconis–Saloff-Coste spectral comparison between generating sets
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.GraphTheory.AMR11Problem33Wanted
public import MathlibExt.Probability.DirichletForm.SpectralGap

open scoped BigOperators

@[expose] public section

namespace MathlibExt.GroupTheory.DiaconisSaloffCosteComparisonWanted

open MathlibExt.GraphTheory.AMR11Problem33Wanted
open MathlibExt.Probability.DirichletForm

universe u

noncomputable def uniformDist (G : Type u) [Fintype G] : G → ℝ :=
  fun _ => 1 / (Fintype.card G : ℝ)

theorem uniformDist_nonneg (G : Type u) [Fintype G] (x : G) :
    0 ≤ uniformDist G x :=
  one_div_nonneg.mpr (Nat.cast_nonneg (Fintype.card G))

theorem uniformDist_sum (G : Type u) [Fintype G]
    (hcard : 2 ≤ Fintype.card G) :
    ∑ x, uniformDist G x = 1 := by
  have h0 : (Fintype.card G : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hcard))
  have hunfold : ∀ x : G, uniformDist G x = 1 / (Fintype.card G : ℝ) :=
    fun x => rfl
  simp only [hunfold, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel h0

noncomputable def cayleyKernel {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {d : ℕ} (Γ : AMR11Q33.RegularCayleyGraph G d) :
    Matrix G G ℝ :=
  fun x y => if x⁻¹ * y ∈ Γ.gen then 1 / (d : ℝ) else 0

noncomputable def comparisonConst {G : Type u} [Group G] [DecidableEq G]
    {d₁ d₂ : ℕ} (Γ₁ : AMR11Q33.RegularCayleyGraph G d₁)
    (Γ₂ : AMR11Q33.RegularCayleyGraph G d₂)
    (hne : Γ₁.gen.Nonempty) (word : G → List G) : ℝ :=
  (Finset.image (fun x => ((d₁ : ℝ) / (d₂ : ℝ)) *
    ∑ y ∈ Γ₂.gen, ((word y).length : ℝ) * (List.count x (word y) : ℝ))
    Γ₁.gen).max' (hne.image _)

/--
**Diaconis–Saloff-Coste spectral comparison between generating sets.** Let $G$ be a finite
group with $|G| \ge 2$ and let $S_1, S_2 \subseteq G \setminus \{1\}$ be symmetric generating
sets of sizes $d_1 = |S_1| \ge 1$ and $d_2 = |S_2| \ge 1$. For each $y \in S_2$ fix a word in
$S_1$ of length $|y| \ge 1$ evaluating to $y$, and let $N(x, y)$ count the occurrences of
$x \in S_1$ in that word. With the comparison constant
$A = \max_{x \in S_1} (d_1 / d_2) \sum_{y \in S_2} |y|\, N(x, y)$, the Dirichlet forms
$\mathcal{E}_{S_1}, \mathcal{E}_{S_2}$ of the uniform simple random walks on
$\mathrm{Cay}(G, S_1)$ and $\mathrm{Cay}(G, S_2)$ satisfy
$\mathcal{E}_{S_2}(f, f) \le A\,\mathcal{E}_{S_1}(f, f)$ for every $f : G \to \mathbb{R}$, and
their one-sided spectral gaps satisfy $\gamma(S_2) \le A\,\gamma(S_1)$.

Sources: P. Diaconis and L. Saloff-Coste, _Comparison techniques for random walk on finite
groups_, Ann. Probab. 21(4) (1993), 2131–2156, Section 3, Theorem 1,
https://doi.org/10.1214/aop/1176989013; D. A. Levin and Y. Peres, _Markov Chains and Mixing
Times_, 2nd ed., American Mathematical Society (2017), Section 13.4,
https://doi.org/10.1090/mbk/107.
-/
public theorem_wanted diaconisSaloffCosteSpectralComparison {G : Type u}
    [Group G] [Fintype G] [DecidableEq G] {d₁ d₂ : ℕ}
    (Γ₁ : AMR11Q33.RegularCayleyGraph G d₁)
    (Γ₂ : AMR11Q33.RegularCayleyGraph G d₂)
    (hcard : 2 ≤ Fintype.card G)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (word : G → List G)
    (hmem : ∀ y ∈ Γ₂.gen, ∀ x ∈ word y, x ∈ Γ₁.gen)
    (hprod : ∀ y ∈ Γ₂.gen, (word y).prod = y)
    (hlen : ∀ y ∈ Γ₂.gen, 0 < (word y).length)
    (hne : Γ₁.gen.Nonempty) :
    (∀ f : G → ℝ, form (uniformDist G) (cayleyKernel Γ₂ - 1) f f ≤
      comparisonConst Γ₁ Γ₂ hne word *
        form (uniformDist G) (cayleyKernel Γ₁ - 1) f f)
    ∧ spectralGap (uniformDist G) (uniformDist_nonneg G)
        (uniformDist_sum G hcard) (cayleyKernel Γ₂) ≤
      comparisonConst Γ₁ Γ₂ hne word *
        spectralGap (uniformDist G) (uniformDist_nonneg G)
          (uniformDist_sum G hcard) (cayleyKernel Γ₁)

end MathlibExt.GroupTheory.DiaconisSaloffCosteComparisonWanted
