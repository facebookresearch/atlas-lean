# Research frontier: obtaining the welfare guarantees without finding prices

**As of December 4, 2026.** In [Braverman, Liu, Xue & Zhou, *Hardness of Approximate Hylland–Zeckhauser Equilibria*, v2 (June 2026), §1.3, Open Problem 1](https://arxiv.org/html/2606.00951v2), the unknown is computational hardness. It is not existence of a linear Fisher equilibrium. This is a neighboring *priced fractional assignment* model, not ordinal matching: unlike the Fisher model in Weeks 9–11, every consumer must buy exactly one unit in total.

**Question.** For a positive number of agents and goods of equal cardinality $n$, give each good unit supply. For a finitely encoded instance, take rational utility coefficients $u_{ij}$; §2 normalizes them to $[0,1]$. A feasible fractional allocation $x$ is nonnegative, with every row and every column summing to one. Write $U_i(x_k)=\sum_j u_{ij}x_{kj}$. Does there exist a fixed constant $\varepsilon>0$, independent of $n$, for which finding an allocation satisfying **both** conditions is PPAD-hard?

1. For every pair $i,k$, $U_i(x_k)-U_i(x_i)\leq\varepsilon$ (additive envy).
2. There is no feasible $y$ with $U_i(y_i)\ge U_i(x_i)$ for every $i$ and $\sum_i U_i(y_i)-\sum_i U_i(x_i)\geq\varepsilon n$ (additive relaxed Pareto optimality).

There is **no price certificate** in the required output. The cited paper distinguishes this from producing an approximate price-supported Hylland–Zeckhauser equilibrium, including its restricted hardness result (Theorem B.3). Section 1.3 reports that exact PO+EF is PPAD-hard and that one can compute an exactly Pareto-optimal, $(2+\delta)$-*multiplicatively* envy-free allocation in polynomial time for fixed $\delta>0$, citing Tröbst and Vazirani (2024). Neither result answers the two additive requirements with a fixed fine error. This page records the authors' open problem, not an assumption in a proof or a claim that these are the only results on it.

**A checked tractable subclass.** When every agent has the same utility row $u$, assign $x_{ij}=1/n$. Each row and column sums to one; all agents get identical bundles, so there is no envy. Every feasible alternative has the same total utility: $\sum_i\sum_j u_j y_{ij}=\sum_j u_j\sum_i y_{ij}=\sum_j u_j$. It cannot improve that total by $\varepsilon n$. This proves both properties for **every** $n>0$ and $\varepsilon>0$ on this subclass alone. The proof is below; it uses no hardness conjecture.

```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/- A tractable subclass of the allocation-only frontier: all agents have the same utility row.
   For positive n, a uniform fractional assignment is exactly envy-free; exact feasibility fixes
   aggregate welfare, so no alternative can give the gain εn required by the open question. -/
open Matrix
example {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let x : Fin n → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹
    (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i k, u ⬝ᵥ x k ≤ u ⬝ᵥ x i + ε) ∧
      (∀ y : Fin n → Fin n → ℝ, (∀ j, ∑ i, y i j = 1) →
        ¬ (∑ i, u ⬝ᵥ x i) + ε * n ≤ ∑ i, u ⬝ᵥ y i) := by
  dsimp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn'.ne']
  refine ⟨fun _ _ => (inv_pos.mpr hn').le, fun _ => hsum, fun _ => hsum,
    fun _ _ => le_add_of_nonneg_right hε.le, ?_⟩
  intro y hy
  have total (z : Fin n → Fin n → ℝ) (hz : ∀ j, ∑ i, z i j = 1) :
      ∑ i, u ⬝ᵥ z i = ∑ j, u j := by
    unfold dotProduct
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hz j, mul_one]
  rw [total y hy, total (fun _ _ => (n : ℝ)⁻¹) (fun _ => hsum)]
  exact not_le_of_gt (lt_add_of_pos_right _ (mul_pos hε hn'))
```

For contrast, the historical question of a strongly polynomial algorithm for **linear Arrow–Debreu exchange** is resolved: [Garg & Végh, *A Strongly Polynomial Algorithm for Linear Exchange Markets*](https://doi.org/10.1287/opre.2021.2258). That is not the assignment problem above.

[Course home](README.md)
