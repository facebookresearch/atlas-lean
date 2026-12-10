/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import MathlibExt.NumberTheory.MaynardSieve.Assembly.Analytic
import MathlibExt.NumberTheory.MaynardSieve.Assembly.S1
import MathlibExt.NumberTheory.MaynardSieve.Assembly.S2
import MathlibExt.NumberTheory.MaynardSieve.KZero
import Mathlib.Tactic

/-!
# Maynard's Proposition 4.1

If primes have level of distribution `θ'` in the sense of the Elliott–Halberstam estimate for
every `θ' < θ`, with `0 < θ ≤ 1`, then Maynard's sieve asymptotics hold at level `θ`
(`MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ`).

For `k ≥ 1` shifts `h₀ < ⋯ < h_{k-1}` (the elements of `H` in increasing order) the weights are
`w_N(n) = 1[n ≡ v₀ (W)] (∑_{dᵢ ∣ n + hᵢ} λ_d)²` with `W = D#`, `D = sieveD (max H) N`, Maynard's
`λ_d` at level `R = (N + 3)^{θ/2 - δ}`, and `v₀` chosen by the Chinese remainder theorem so that
every `v₀ + hᵢ` is coprime to `W`. The case `k = 0` is `maynardAsymptotics_zero`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), Proposition 4.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

/-- **Maynard's sieve asymptotics (Proposition 4.1).** Let `0 < θ ≤ 1` and suppose that the
Elliott–Halberstam estimate holds at every level `θ'` with `0 < θ' < θ`. Then Maynard's sieve
asymptotics hold at level `θ`: for every admissible set `H` of `k` non-negative integers, every
smooth Maynard profile `F` and every `0 < δ < θ/2` there are weights `w_N(n) ≥ 0` and normalisations
`B(N) > 0` with `(1/B) ∑_{N ≤ n < 2N} w_N(n) → I_k(F)` and
`(1/B) ∑_{N ≤ n < 2N} (∑_{h ∈ H} 1_ℙ(n + h)) w_N(n) → (θ/2 - δ) ∑_m J_k^{(m)}(F)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Proposition 4.1. -/
theorem maynardAsymptotics_of_level (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlevel : ∀ θ' : ℝ, 0 < θ' → θ' < θ →
      WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ') :
    MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ := by
  intro k H hHk hadm F hF δ hδ hδθ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact maynardAsymptotics_zero θ δ H hHk F hF
  have hmem : ∀ i, H.orderEmbOfFin hHk i ∈ H := fun i => H.orderEmbOfFin_mem hHk i
  have hinj : Function.Injective fun i => H.orderEmbOfFin hHk i :=
    (H.orderEmbOfFin hHk).injective
  have hh : ∀ i, H.orderEmbOfFin hHk i ≤ H.sup id := fun i => Finset.le_sup (f := id) (hmem i)
  have hadm' : ∀ p : ℕ, p.Prime →
      ∃ r : ZMod p, ∀ i, ((H.orderEmbOfFin hHk i : ℕ) : ZMod p) ≠ r := by
    intro p hp
    obtain ⟨r, hr⟩ := hadm p hp
    refine ⟨r, fun i => ?_⟩
    have := hr (H.orderEmbOfFin hHk i : ℤ) (Finset.mem_image_of_mem _ (hmem i))
    simpa using this
  choose v₀ hv₀ using fun N =>
    exists_forall_coprime_add_primorial (fun i => H.orderEmbOfFin hHk i) hadm' (sieveD (H.sup id) N)
  have hEH : ElliottHalberstamAt (θ - δ) :=
    hlevel (θ - δ) (sub_pos.mpr (hδθ.trans (half_lt_self hθ))) (by linarith)
  refine ⟨fun N n => sieveWeight (sieveLevel θ δ N) (primorial (sieveD (H.sup id) N)) (v₀ N)
      (fun i => H.orderEmbOfFin hHk i) (sieveCoeff k F θ δ (H.sup id) N) n,
    sieveNorm k θ δ (H.sup id), fun N n => sieveWeight_nonneg _ _ _ _ _ _, ?_,
    tendsto_sum_sieveWeight_div_sieveNorm hF (by linarith) (by linarith) hinj hh v₀, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k (by linarith) _ hN
  · have hcount : ∀ n, (primeShiftCount H n : ℝ) =
        ∑ i, if (n + H.orderEmbOfFin hHk i).Prime then (1 : ℝ) else 0 := by
      intro n
      unfold primeShiftCount
      rw [Finset.card_filter]
      push_cast
      conv_lhs => rw [← H.map_orderEmbOfFin_univ hHk]
      rw [Finset.sum_map]
      rfl
    have := tendsto_finsetSum Finset.univ fun m _ =>
      tendsto_sum_indicator_prime_mul_sieveWeight_div hF hδ hδθ hθ1 hEH hinj hh hv₀ m
    rw [← Finset.mul_sum] at this
    refine this.congr' (Eventually.of_forall fun N => ?_)
    simp only
    rw [← Finset.sum_div]
    congr 1
    simp only [hcount, Finset.sum_mul]
    exact Finset.sum_comm

end MathlibExt.NumberTheory.MaynardSieve
