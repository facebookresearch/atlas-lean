/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Iterate
import Mathlib.Topology.Order.Compact

/-!
# Decomposition of a self-similar compact set into layers

Let $K$ be a nonempty compact subset of $[0, \infty)$, well ordered by the reverse order, with
self-similarity equation $\rho K^{(\mu)} = K$ for $\rho > 1$ and $\mu \in \mathbb{N}$.
Then $K$ is the union of $\{0\}$ and the copies of its first $\mu$ layers scaled by $\rho^{-n}$
for $n \ge 0$. The proof works also for $\mu = 0$, when there are no such layers and $K = \{0\}$.

## References

* J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24 (2024), Article A21,
  pp. 1–22, Propositions 1 and 2, especially equation (2). https://doi.org/10.5281/zenodo.10680405
-/

namespace MetaMathlibExt

open Set
open scoped Pointwise

/-- **Decomposition of a self-similar compact set into layers.** Let $K$ be a self-similar
compact set of module $\mu$ and ratio $\rho$, and for $u \ge 0$ let
$T_u = K^{(u)} \setminus K^{(u+1)}$, where $K^{(u)}$ is the $u$-th derived set of $K$. Then

$$K = \{0\} \cup \bigcup_{n \ge 0} \bigcup_{0 \le u < \mu} \rho^{-n} T_u,$$

where $\rho^{-n} T_u = \{\rho^{-n} x : x \in T_u\}$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 2, equation (2). -/
public theorem isSelfSimilarCompactSet_eq_union_layers {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) :
    K = {0} ∪ ⋃ n : ℕ, ⋃ u ∈ Finset.range μ, (ρ ^ n)⁻¹ • selfSimilarLayer K u := by
  have hself := hK.smul_derivedSet_iterate
  obtain ⟨hρ, hne, hcompact, hnonneg, -, -⟩ := hK
  have hρ₀ : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hmono : Monotone (derivedSet : Set ℝ → Set ℝ) := fun _ _ => derivedSet_mono _ _
  have hanti := hmono.antitone_iterate_of_map_le
    ((isClosed_iff_derivedSet_subset K).mp hcompact.isClosed)
  have hiterate (n : ℕ) : derivedSet^[n] K ⊆ K := hanti (Nat.zero_le n)
  have hscale : ρ⁻¹ • K = derivedSet^[μ] K := by
    calc
      ρ⁻¹ • K = ρ⁻¹ • (ρ • derivedSet^[μ] K) := congrArg (ρ⁻¹ • ·) hself.symm
      _ = derivedSet^[μ] K := by rw [smul_smul, inv_mul_cancel₀ hρ₀, one_smul]
  have hshrink : ρ⁻¹ • K ⊆ K := by
    rw [hscale]
    exact hiterate μ
  have hshrinkPow (n : ℕ) : (ρ ^ n)⁻¹ • K ⊆ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_inv_rev, ← smul_smul]
      exact (smul_set_mono ih).trans hshrink
  -- A positive least point would shrink to a smaller point of K.
  have hzero : 0 ∈ K := by
    obtain ⟨a, ha, hleast⟩ := hcompact.exists_isLeast hne
    by_cases ha₀ : a = 0
    · simpa only [ha₀] using ha
    have hpos : 0 < a := lt_of_le_of_ne (hnonneg ha) (Ne.symm ha₀)
    have hlt : ρ⁻¹ * a < a := mul_lt_of_lt_one_left hpos (inv_lt_one_of_one_lt₀ hρ)
    exact (hlt.not_ge (hleast (hshrink (smul_mem_smul_set ha)))).elim
  -- Through any finite number of derivations, a point either leaves in a layer or survives.
  have hblock {x : ℝ} (hx : x ∈ K) (n : ℕ) :
      (∃ u < n, x ∈ selfSimilarLayer K u) ∨ x ∈ derivedSet^[n] K := by
    induction n with
    | zero => exact Or.inr hx
    | succ n ih =>
      rcases ih with ⟨u, hu, hxu⟩ | hxn
      · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, hxu⟩
      · by_cases hnext : x ∈ derivedSet^[n + 1] K
        · exact Or.inr hnext
        · exact Or.inl ⟨n, Nat.lt_succ_self n, hxn, hnext⟩
  apply Subset.antisymm
  · intro x hx
    by_contra hout
    have hx₀ : x ≠ 0 := fun he => hout (Or.inl (mem_singleton_iff.mpr he))
    have hpos : 0 < x := lt_of_le_of_ne (hnonneg hx) hx₀.symm
    -- If no rescaling meets a layer, multiplying by ρ keeps the orbit in K.
    have horbit (n : ℕ) : ρ ^ n * x ∈ K := by
      induction n with
      | zero => simpa only [pow_zero, one_mul] using hx
      | succ n ih =>
        rcases hblock ih μ with ⟨u, hu, hxu⟩ | hrest
        · have hmem : x ∈ (ρ ^ n)⁻¹ • selfSimilarLayer K u :=
            (mem_inv_smul_set_iff₀ (pow_ne_zero n hρ₀) _ _).mpr hxu
          exfalso
          exact hout (Or.inr (mem_iUnion.mpr
            ⟨n, mem_iUnion₂.mpr ⟨u, Finset.mem_range.mpr hu, hmem⟩⟩))
        · rw [← hscale, mem_inv_smul_set_iff₀ hρ₀] at hrest
          simpa only [pow_succ', mul_assoc, smul_eq_mul] using hrest
    obtain ⟨M, hM⟩ := hcompact.bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / x) hρ
    exact ((div_lt_iff₀ hpos).mp hn).not_ge (hM (horbit n))
  · rintro x (hx | hx)
    · rwa [mem_singleton_iff.mp hx]
    · obtain ⟨n, hx⟩ := mem_iUnion.mp hx
      obtain ⟨u, -, hx⟩ := mem_iUnion₂.mp hx
      have hsub : selfSimilarLayer K u ⊆ K := fun _ hy => hiterate u hy.1
      exact hshrinkPow n (smul_set_mono hsub hx)

end MetaMathlibExt
