/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian

/-!
# Excedance generating function of circular permutations

This module proves the generating function for circular permutations of `r ≥ 2` objects
over a commutative `ℚ`-algebra by evaluating the circular-Eulerian polynomial identity.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 8 (`jis-2025-25.5.7-thm-8`).
-/

namespace MetaMathlibExt

private theorem sum_excedance_fibers {R : Type*} [CommRing R] (x : R) (n : ℕ)
    (s : Finset (Equiv.Perm (Fin n))) :
    (∑ σ ∈ s, x ^ excedanceCount n σ) =
      ∑ m ∈ Finset.range (n + 1),
        ((s.filter (fun σ => excedanceCount n σ = m)).card : R) * x ^ m := by
  classical
  have hbound (σ : Equiv.Perm (Fin n)) : excedanceCount n σ < n + 1 := by
    exact Nat.lt_succ_of_le (by simpa [excedanceCount] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => i < σ i)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := excedanceCount n)
    (t := Finset.range (n + 1)) (fun σ _ => Finset.mem_range.mpr (hbound σ))
    (fun σ => x ^ excedanceCount n σ)]
  apply Finset.sum_congr rfl
  intro m _
  calc
    (∑ σ ∈ s.filter (fun σ => excedanceCount n σ = m), x ^ excedanceCount n σ) =
        ∑ σ ∈ s.filter (fun σ => excedanceCount n σ = m), x ^ m := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The circular permutations of `r ≥ 2` points have total excedance weight `x A_{r-1}(x)` in
every commutative ring: evaluate the circular-Eulerian polynomial identity at `x`. -/
private theorem sum_circular_excedance_eq {R : Type*} [CommRing R] (x : R) {r : ℕ}
    (hr : 2 ≤ r) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) =>
        0 < r ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount r σ) =
      x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ := by
  classical
  have hpoly := circularEulerian_eq_eulerian.2.2 r hr
  have hpositive (n : ℕ) (σ : Equiv.Perm (Fin n)) : IsRAssociatedCyclePerm 0 n σ := by
    refine ⟨by simp, ?_⟩
    intro m hm
    exact lt_of_lt_of_le (by decide : 0 < 2)
      (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hm))
  have heuler (m : ℕ) :
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (r - 1)) =>
        excedanceCount (r - 1) σ = m)).card : R) =
        (rAssociatedStirlingEulerian 0 (r - 1) m : R) := by
    simp [rAssociatedStirlingEulerian, hpositive]
  rw [sum_excedance_fibers, sum_excedance_fibers]
  have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) x) hpoly
  simp only [map_sum, map_mul, map_pow, map_natCast,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at heval
  simpa only [circularEulerian, Finset.filter_filter, Nat.sub_add_cancel (by omega : 1 ≤ r),
    heuler] using heval

/-- **Excedance generating function of circular permutations of $r$ objects.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$. For a permutation $\sigma$ let
$e(\sigma)$ be its number of excedances (indices $i$ with $\sigma(i) > i$), and for $j \ge 0$ let
$A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of $j$ objects. Then
the power series $\sum_{\sigma} x^{e(\sigma)} u^r/r!$ in $R[[u]]$, summed over the circular
permutations $\sigma$ of $r$ objects (those with a single cycle through all $r$ points), equals
$x\,A_{r-1}(x)\,u^r/r!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 8 (`jis-2025-25.5.7-thm-8`). -/
public theorem circularRCyclePermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r) x 1 =
      PowerSeries.C (((r.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
        PowerSeries.X ^ r := by
  classical
  have hweights := sum_circular_excedance_eq x hr
  ext n
  rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n = r
  · subst n
    simpa [Nat.lt_of_lt_of_le (by decide : 0 < 2) hr, hweights] using
      congrArg (fun a : R => ((r.factorial : ℚ)⁻¹) • a) hweights
  · simp [hn]

end MetaMathlibExt
