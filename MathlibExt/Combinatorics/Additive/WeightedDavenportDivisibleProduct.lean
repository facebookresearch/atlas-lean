/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.WeightedDavenportZModProdSelf
import all MathlibExt.Combinatorics.Additive.WeightedDavenportZModProdSelf

/-! # Prescribed weights on products of divisible cyclic groups -/

namespace MetaMathlibExt

/-- **Weight sets with prescribed weighted Davenport constant on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/kn\mathbb{Z}$, divisible case.** Let $k \ge 1$ be a natural
number and let $m \ge 2$ be a divisor of the natural number $n$. Let
$\alpha = \lceil n/(m-1) \rceil - 1$ and suppose that $\alpha$ divides $n$. Then for every finite
set $A$ of natural numbers with $n/m \in A \subseteq \{1, \dots, \alpha\}$, the $A$-weighted
Davenport constant is
$D_A(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/kn\mathbb{Z}) = m + \lceil kn/\alpha \rceil - 1$.
The assumptions on $A$ give $1 \le n/m$, so $n \ge m \ge 2$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 6(i) (`integers-2026-A89-thm-6`). -/
public theorem weightedDavenport_zmod_prod_of_dvd (m n k : ℕ) (hm : 2 ≤ m)
    (hdvd : m ∣ n) (A : Finset ℕ) (hmem : n / m ∈ A)
    (hsub : A ⊆ Finset.Icc 1 (n ⌈/⌉ (m - 1) - 1)) (hα : n ⌈/⌉ (m - 1) - 1 ∣ n)
    (hk : 1 ≤ k) :
    weightedDavenport A (ZMod n × ZMod (k * n)) =
      ((m + (k * n) ⌈/⌉ (n ⌈/⌉ (m - 1) - 1) - 1 : ℕ) : ℕ∞) := by
  have hn : 2 ≤ n := by
    have hquot := (Finset.mem_Icc.mp (hsub hmem)).1
    have hm₀ : 0 < m := by omega
    exact hm.trans (by simpa only [one_mul] using (Nat.le_div_iff_mul_le hm₀).mp hquot)
  let d := n ⌈/⌉ (m - 1) - 1
  have hdn : d ∣ n := hα
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  obtain ⟨u, hu⟩ := hdn
  have div_exact (t : ℕ) : (d * t) ⌈/⌉ d = t := by
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).mpr le_rfl
    · exact Nat.le_of_mul_le_mul_left ((ceilDiv_le_iff_le_mul hd).mp le_rfl) hd
  have hum : u = m := by
    have h : n ⌈/⌉ d = m := ceilDiv_ceilDiv_sub_one_sub_one_of_dvd m n hm hn hdvd
    rwa [hu, div_exact] at h
  have hnm : n = d * m := hu.trans (congrArg (d * ·) hum)
  have hkm : (k * n) ⌈/⌉ d = k * m := by
    rw [show k * n = d * (k * m) by rw [hnm]; ac_rfl, div_exact]
  change weightedDavenport A (ZMod n × ZMod (k * n)) = ↑(m + (k * n) ⌈/⌉ d - 1)
  apply le_antisymm
  · rw [hkm]
    apply weightedDavenport_le
    intro s hs hfree
    have : NeZero n := ⟨by omega⟩
    have : NeZero (k * n) := ⟨by positivity⟩
    let φ : ℤ × ℤ →+ ZMod n × ZMod (k * n) :=
      (Int.castAddHom (ZMod n)).prodMap (Int.castAddHom (ZMod (k * n)))
    let v (i : Fin s.length) : ℤ × ℤ := ((s.get i).1.val, (s.get i).2.val)
    have hv (i : Fin s.length) : φ (v i) = s.get i := by simp [φ, v]
    obtain ⟨T, _, hT, a, b, hab⟩ := weightedDavenport_zmod_prod_self_of_dvd.exists_sum_eq_mul_mul
      m (by omega) (by positivity : 0 < k * m) (dvd_mul_left m k) Finset.univ v (by simp [hs])
    apply hfree T hT (fun _ => n / m) (fun _ _ => hmem)
    have hscale : (n / m) * m = n := Nat.div_mul_cancel hdvd
    have hscale₂ : (n / m) * (k * m) = k * n := by calc
      _ = k * ((n / m) * m) := by ac_rfl
      _ = _ := by rw [hscale]
    calc
      _ = φ ((n / m) • ∑ i ∈ T, v i) := by simp only [map_nsmul, map_sum, hv, Finset.smul_sum]
      _ = 0 := by
        rw [hab]
        apply Prod.ext
        · change (((n / m) • ((m : ℤ) * a) : ℤ) : ZMod n) = 0
          rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, hscale]
          simp
        · change (((n / m) • (((k * m : ℕ) : ℤ) * b) : ℤ) : ZMod (k * n)) = 0
          rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, hscale₂]
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · obtain ⟨s, hs, hfree⟩ := exists_weightedZeroSumFree_zmod_prod m n k hm hn hdvd hk
    have hA : IsWeightedZeroSumFree A s :=
      fun I hI a ha => hfree I hI a fun i hi => hsub (ha i hi)
    change s.length = m + (k * n) ⌈/⌉ d - 2 at hs
    rw [show m + (k * n) ⌈/⌉ d - 1 = s.length + 1 by omega, Nat.cast_add_one]
    exact Order.add_one_le_of_lt (lt_weightedDavenport hA)

end MetaMathlibExt
