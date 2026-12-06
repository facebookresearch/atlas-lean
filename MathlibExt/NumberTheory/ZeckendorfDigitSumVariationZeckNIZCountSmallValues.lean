/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import Mathlib.Probability.Independence.Basic

/-!
# Exactly `2r` new-information cylinders carry each small value

For a shift `r ≥ 1`, `zeckNIZ_count_small_values` shows that there is an integer `D` such that
every integer `d ≤ D` is the value of the variation `Δ^{(r)}(i(v))` for exactly `2r` pairs
`(k, v)` with `v < F_{k+2}` and `i(v) ∈ NIZ_k`.

Let `s(n)` be the number of terms of the Zeckendorf representation of `n`. On the digit
sequence `i(v)` of a natural number the odometer adds `r`, so `Δ^{(r)}(i(v)) = s(v + r) - s(v)`;
in particular `Δ^{(r)}(i(v)) ≥ -v`. Let `K = r + 3`, so that `r < F_{k-1}` for every `k ≥ K`.
By `zeckNIZ_levels`, for `k ≥ K` the pairs of order `k` are the `(k, F_k - j)` with
`1 ≤ j ≤ r`. Since `F_{k+2} - j = F_{k+1} + (F_k - j)` and `F_k - j < F_k`, the Zeckendorf
representation of `F_{k+2} - j` is that of `F_k - j` with the index `k + 1` put in front, while
`s(F_{k+2} + (r - j)) = s(F_k + (r - j)) = s(r - j) + 1`. Hence the value at `(k + 2, F_{k+2} - j)`
is the value at `(k, F_k - j)` minus one. For `D = -F_{K+2}`, the pairs of order `k < K` have
values `≥ -v > D`, and for each `e ∈ {0, 1}` and `1 ≤ j ≤ r` exactly one `t ∈ ℕ` gives the value
`d` at the pair `(K + e + 2t, F_{K+e+2t} - j)`.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Proposition 37.
-/

namespace MetaMathlibExt

namespace zeckNIZ_count_small_values

open Nat (fib zeckendorf)

/-- The Zeckendorf representation of $n$ has no repeated index, and every index $i$ in it
satisfies $2 \le i$ while $i + 1$ is not in it. -/
private theorem zeckendorf_nodup_gap (n : ℕ) :
    (zeckendorf n).Nodup ∧ ∀ i ∈ zeckendorf n, 2 ≤ i ∧ i + 1 ∉ zeckendorf n := by
  have : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
      (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h₁ h₂ => by omega⟩
  obtain ⟨hl, -, h0⟩ := List.pairwise_append.1
    (List.IsChain.pairwise (R := fun a b : ℕ => b + 2 ≤ a) (Nat.isZeckendorfRep_zeckendorf n))
  have : Std.Symm (fun a b : ℕ => b + 2 ≤ a ∨ a + 2 ≤ b) := ⟨fun _ _ h => h.symm⟩
  have hs : (zeckendorf n).Pairwise (fun a b => b + 2 ≤ a ∨ a + 2 ≤ b) := hl.imp Or.inl
  refine ⟨hl.imp fun h => by omega, fun i hi => ⟨?_, fun hi' => ?_⟩⟩
  · simpa using h0 i hi 0 (List.mem_singleton_self 0)
  · have := hs.forall hi hi' (by omega)
    omega

/-- For $n < F_{m+1}$, summing $g(i)$ over the indices $2 \le i \le m$ that occur in the
Zeckendorf representation of $n$ sums $g$ over that representation. -/
private theorem sum_Icc_ite_mem_zeckendorf {M : Type*} [AddCommMonoid M] (g : ℕ → M) {n m : ℕ}
    (hn : n < fib (m + 1)) :
    ∑ i ∈ Finset.Icc 2 m, (if i ∈ zeckendorf n then g i else 0) = ((zeckendorf n).map g).sum := by
  obtain ⟨hnd, hgap⟩ := zeckendorf_nodup_gap n
  have hsub : (zeckendorf n).toFinset ⊆ Finset.Icc 2 m := fun i hi => by
    rw [List.mem_toFinset] at hi
    refine Finset.mem_Icc.2 ⟨(hgap i hi).1, Nat.le_of_lt_succ (lt_of_not_ge fun h => ?_)⟩
    have hle : fib i ≤ n := by
      simpa [Nat.sum_zeckendorf_fib] using List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hi)
    exact absurd (hn.trans_le ((Nat.fib_mono h).trans hle)) (lt_irrefl _)
  have hfilter : (Finset.Icc 2 m).filter (· ∈ zeckendorf n) = (zeckendorf n).toFinset :=
    Finset.ext fun i => ⟨fun h => List.mem_toFinset.2 (Finset.mem_filter.1 h).2,
      fun h => Finset.mem_filter.2 ⟨hsub h, List.mem_toFinset.1 h⟩⟩
  rw [← Finset.sum_filter, hfilter, List.sum_toFinset g hnd]

/-- The Zeckendorf representation of $n$ has at most $n$ terms. -/
private theorem length_zeckendorf_le (n : ℕ) : (zeckendorf n).length ≤ n := by
  have h := List.length_le_sum_of_one_le ((zeckendorf n).map fib) fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact Nat.fib_pos.2 (by have := ((zeckendorf_nodup_gap n).2 j hj).1; omega)
  rwa [List.length_map, Nat.sum_zeckendorf_fib] at h

/-- For $w + F_{k+1} < F_{k+2}$, the Zeckendorf representation of $w + F_{k+1}$ has one more
term than that of $w$. -/
private theorem length_zeckendorf_add_fib {k w : ℕ} (hw : w + fib (k + 1) < fib (k + 2)) :
    (zeckendorf (w + fib (k + 1))).length = (zeckendorf w).length + 1 := by
  have hpos : 0 < w + fib (k + 1) := by
    have : 0 < fib (k + 1) := Nat.fib_pos.2 (by omega)
    omega
  have hg : Nat.greatestFib (w + fib (k + 1)) = k + 1 :=
    le_antisymm (Nat.lt_add_one_iff.1 (Nat.greatestFib_lt.2 hw))
      (Nat.le_greatestFib.2 (by omega))
  rw [Nat.zeckendorf_of_pos hpos, hg, Nat.add_sub_cancel, List.length_cons]

end zeckNIZ_count_small_values

open zeckNIZ_count_small_values in
/-- **Exactly $2r$ new-information cylinders carry each small value.** Let $r \ge 1$, and let
$F_n$ denote the $n$-th Fibonacci number ($F_1 = F_2 = 1$). There is an integer $D$ such that for
every integer $d \le D$ there are exactly $2r$ pairs $(k, v)$ of natural numbers with
$v < F_{k+2}$ such that the Zeckendorf digit sequence $i(v)$ of $v$ lies in the new-information
zone $\mathrm{NIZ}_k$ (for the shift $r$) and the variation $\Delta^{(r)}$ satisfies
$\Delta^{(r)}(i(v)) = d$.

A pair $(k, v)$ stands for the cylinder of order $k$ whose name is the Zeckendorf expansion of
$v$, so the $2r$ cylinders may have equal orders.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 37 (`jis-2024-24.3.2-prop-37`). -/
public theorem zeckNIZ_count_small_values {r : ℕ} (hr : 1 ≤ r) :
    ∃ D : ℤ, ∀ d ≤ D,
      {p : ℕ × ℕ | p.2 < Nat.fib (p.1 + 2) ∧ zeckAdicOfNat p.2 ∈ zeckNIZ r p.1 ∧
        zeckAdicVariation r (zeckAdicOfNat p.2) = d}.encard = 2 * r := by
  -- The order `ℓ` with `F_ℓ ≤ r < F_{ℓ+1}` and the threshold `K` past which `r < F_{k-1}`.
  set ℓ := Nat.greatestFib r
  have hℓ2 : 2 ≤ ℓ := Nat.le_greatestFib.2 (by simpa using hr)
  have hℓr : Nat.fib ℓ ≤ r := Nat.fib_greatestFib_le r
  have hrℓ : r < Nat.fib (ℓ + 1) := Nat.lt_fib_greatestFib_add_one r
  set K := r + 3
  have hfibK : r + 1 ≤ Nat.fib (r + 2) := by have := Nat.le_fib_add_one (r + 2); omega
  have hℓK : ℓ + 1 < K := by
    by_contra h
    have : Nat.fib (r + 2) ≤ Nat.fib ℓ := Nat.fib_mono (by omega)
    omega
  have hrk (m : ℕ) (hm : K ≤ m + 1) : r < Nat.fib m :=
    Nat.lt_of_lt_of_le (by omega) (hfibK.trans (Nat.fib_mono (by omega)))
  -- Digit sequences of natural numbers are Zeckendorf-adic integers.
  have hadm (v : ℕ) : zeckAdicOfNat v ∈ zeckAdic := by
    have hgap := (zeckendorf_nodup_gap v).2
    refine mem_zeckAdic_iff.2 ⟨decide_eq_false fun h => ?_, decide_eq_false fun h => ?_,
      fun i _ hi => decide_eq_false (hgap i (of_decide_eq_true hi)).2⟩
    · have := (hgap 0 h).1
      omega
    · have := (hgap 1 h).1
      omega
  -- The prefix value of order `k` of the digit sequence of `v < F_{k+2}` is `v`.
  have hpre (k v : ℕ) (hv : v < Nat.fib (k + 2)) : zeckAdicPrefixValue k (zeckAdicOfNat v) = v := by
    have := sum_Icc_ite_mem_zeckendorf Nat.fib (m := k + 1) hv
    rw [Nat.sum_zeckendorf_fib] at this
    simpa [zeckAdicPrefixValue, zeckAdicOfNat] using this
  -- Past `K`, the pairs of order `k` are the `(k, v)` with `F_k - r ≤ v < F_k`.
  have hmem (k v : ℕ) (hk : K ≤ k) (hv : v < Nat.fib (k + 2)) :
      zeckAdicOfNat v ∈ zeckNIZ r k ↔ Nat.fib k ≤ v + r ∧ v < Nat.fib k := by
    rw [(zeckNIZ_levels hℓ2 hℓr hrℓ (hadm v)).2.2.2 k (by omega), hpre k v hv]
  -- Among the indices `2, …, k`, the digit sequence of `n < F_{k+1}` has `s(n)` digits `1`.
  have hcount (n k : ℕ) (hn : n < Nat.fib (k + 1)) :
      ∑ i ∈ Finset.Icc 2 k, ((zeckAdicOfNat n i).toNat : ℤ) = (Nat.zeckendorf n).length := by
    have := sum_Icc_ite_mem_zeckendorf (fun _ => (1 : ℤ)) hn
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ Nat.zeckendorf n <;> simp [zeckAdicOfNat, h]
  -- The variation on digit sequences of natural numbers.
  set Δ : ℕ → ℤ := fun v => ((Nat.zeckendorf (v + r)).length : ℤ) - (Nat.zeckendorf v).length
    with hΔdef
  have hΔ (v : ℕ) : zeckAdicVariation r (zeckAdicOfNat v) = Δ v := by
    refine zeckAdicVariation_eq_of_eventually
      (Filter.eventually_atTop.2 ⟨v + r + 1, fun k hk => ?_⟩)
    have hf : k ≤ Nat.fib (k + 1) := by
      have := Nat.le_fib_add_one (k + 1)
      omega
    rw [zeckAdicTruncVariation, zeckOdometer_iterate_zeckAdicOfNat, hcount (v + r) k (by omega),
      hcount v k (by omega)]
  have hΔlow (v : ℕ) : -(v : ℤ) ≤ Δ v := by
    have := length_zeckendorf_le v
    simp only [hΔdef]
    omega
  -- Going up two orders lowers the value by one.
  have hΔstep (k j : ℕ) (hk : K ≤ k) (hj : 1 ≤ j) (hjr : j ≤ r) :
      Δ (Nat.fib (k + 2) - j) = Δ (Nat.fib k - j) - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm := hrk m (by omega)
    have hm1 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
    have hm2 : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
    have f2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have f3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have f4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have a1 : Nat.fib (m + 1 + 2) = Nat.fib (m + 3) := rfl
    have a2 : Nat.fib (m + 2 + 1) = Nat.fib (m + 3) := rfl
    have a3 : Nat.fib (m + 1 + 1) = Nat.fib (m + 2) := rfl
    have e1 : (Nat.zeckendorf (Nat.fib (m + 1 + 2) - j + r)).length =
        (Nat.zeckendorf (r - j)).length + 1 := by
      rw [show Nat.fib (m + 1 + 2) - j + r = (r - j) + Nat.fib (m + 2 + 1) by omega]
      exact length_zeckendorf_add_fib (by change r - j + Nat.fib (m + 3) < Nat.fib (m + 4); omega)
    have e2 : (Nat.zeckendorf (Nat.fib (m + 1) - j + r)).length =
        (Nat.zeckendorf (r - j)).length + 1 := by
      rw [show Nat.fib (m + 1) - j + r = (r - j) + Nat.fib (m + 1) by omega]
      exact length_zeckendorf_add_fib (by omega)
    have e3 : (Nat.zeckendorf (Nat.fib (m + 1 + 2) - j)).length =
        (Nat.zeckendorf (Nat.fib (m + 1) - j)).length + 1 := by
      rw [show Nat.fib (m + 1 + 2) - j = (Nat.fib (m + 1) - j) + Nat.fib (m + 1 + 1) by omega]
      exact length_zeckendorf_add_fib (by omega)
    simp only [hΔdef, e1, e2, e3]
    push_cast
    ring
  have hΔiter (k j t : ℕ) (hk : K ≤ k) (hj : 1 ≤ j) (hjr : j ≤ r) :
      Δ (Nat.fib (k + 2 * t) - j) = Δ (Nat.fib k - j) - t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show k + 2 * (t + 1) = k + 2 * t + 2 by ring, hΔstep _ j (by omega) hj hjr, ih]
      push_cast
      ring
  refine ⟨-(Nat.fib (K + 2) : ℤ), fun d hd => ?_⟩
  -- The pair carrying `d` above the base pair `(K + e, F_{K+e} - j)`.
  set T : ℕ × ℕ → ℕ := fun q => (Δ (Nat.fib (K + q.1) - q.2) - d).toNat with hTdef
  set f : ℕ × ℕ → ℕ × ℕ := fun q =>
    (K + q.1 + 2 * T q, Nat.fib (K + q.1 + 2 * T q) - q.2) with hfdef
  have hT (e j : ℕ) (he : e < 2) :
      (T (e, j) : ℤ) = Δ (Nat.fib (K + e) - j) - d := by
    have h1 := hΔlow (Nat.fib (K + e) - j)
    have h2 : Nat.fib (K + e) - j ≤ Nat.fib (K + 2) :=
      (Nat.sub_le _ _).trans (Nat.fib_mono (by omega))
    simp only [hTdef]
    rw [Int.toNat_of_nonneg (by omega)]
  have hset : {p : ℕ × ℕ | p.2 < Nat.fib (p.1 + 2) ∧ zeckAdicOfNat p.2 ∈ zeckNIZ r p.1 ∧
      zeckAdicVariation r (zeckAdicOfNat p.2) = d} =
      ↑((Finset.range 2 ×ˢ Finset.Icc 1 r).image f) := by
    ext ⟨k, v⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Prod.exists, hΔ]
    constructor
    · rintro ⟨hv, hniz, hd'⟩
      have hkK : K ≤ k := by
        by_contra hk
        have hle : Nat.fib (k + 2) ≤ Nat.fib (K + 2) := Nat.fib_mono (by omega)
        have := hΔlow v
        omega
      obtain ⟨h1, h2⟩ := (hmem k v hkK hv).1 hniz
      obtain ⟨t, e, he, rfl⟩ : ∃ t e, e < 2 ∧ k = K + e + 2 * t :=
        ⟨(k - K) / 2, (k - K) % 2, Nat.mod_lt _ (by omega), by omega⟩
      have hj : Nat.fib (K + e + 2 * t) - (Nat.fib (K + e + 2 * t) - v) = v := by omega
      have hiter := hΔiter (K + e) (Nat.fib (K + e + 2 * t) - v) t (by omega) (by omega)
        (by omega)
      rw [hj, hd'] at hiter
      have hTt : T (e, Nat.fib (K + e + 2 * t) - v) = t := by
        have := hT e (Nat.fib (K + e + 2 * t) - v) he
        omega
      refine ⟨e, Nat.fib (K + e + 2 * t) - v, ⟨he, by omega, by omega⟩, ?_⟩
      simp only [hfdef, hTt, hj]
    · rintro ⟨e, j, ⟨he, hj1, hjr⟩, hfej⟩
      simp only [hfdef, Prod.mk.injEq] at hfej
      obtain ⟨rfl, rfl⟩ := hfej
      set t := T (e, j) with ht
      have hr' := hrk (K + e + 2 * t) (by omega)
      have hmono : Nat.fib (K + e + 2 * t) ≤ Nat.fib (K + e + 2 * t + 2) :=
        Nat.fib_mono (by omega)
      have hv : Nat.fib (K + e + 2 * t) - j < Nat.fib (K + e + 2 * t + 2) := by omega
      refine ⟨hv, (hmem _ _ (by omega) hv).2 ⟨by omega, by omega⟩, ?_⟩
      rw [hΔiter (K + e) j t (by omega) hj1 hjr, ht, hT e j he]
      ring
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_range, Nat.card_Icc]
  · push_cast
    ring
  · rintro ⟨e, j⟩ hej ⟨e', j'⟩ hej' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio, Finset.coe_Icc,
      Set.mem_Icc] at hej hej'
    simp only [hfdef, Prod.mk.injEq] at heq
    obtain ⟨hk, hv⟩ := heq
    have hee : e = e' := by omega
    subst hee
    have htt : T (e, j) = T (e, j') := by omega
    rw [htt] at hv
    have := hrk (K + e + 2 * T (e, j')) (by omega)
    simp only [Prod.mk.injEq, true_and]
    omega

end MetaMathlibExt
