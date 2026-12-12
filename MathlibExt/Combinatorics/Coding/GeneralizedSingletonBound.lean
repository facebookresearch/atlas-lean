/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Generalized Singleton bound for list decoding

`InformationTheory.generalizedSingletonBound` bounds the size of a code that is list decodable
from `e` errors with list size `L`: with `a = ⌊(L + 1)e/L⌋ ≤ n`, the code has at most
`L * q^(n - a)` words; a linear code over a field with more than `L` elements has dimension at
most `n - a`; and for `e = ⌊ρn⌋` the rate obeys an explicit finite-length bound.

The size bound follows Shangguan and Tamo: if more than `L * q^(n - a)` codewords existed, some
`L + 1` of them would agree on the first `n - a` coordinates. Distributing the last `a`
coordinates among these `L + 1` codewords in turn gives a word within distance
`a - ⌊a/(L + 1)⌋ ≤ e` of each of them, which contradicts list decodability.

## References

* C. Shangguan and I. Tamo, "Combinatorial list-decoding of Reed-Solomon codes beyond the
  Johnson radius", STOC 2020, arXiv:1911.01502, Theorem 1.2.
-/

@[expose] public section

namespace InformationTheory

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

/-- With `a = ⌊(L + 1)e/L⌋`, removing `⌊a/(L + 1)⌋` from `a` leaves at most `e`. -/
private theorem sub_div_succ_le {L e a : ℕ} (ha : a = (L + 1) * e / L) :
    a - a / (L + 1) ≤ e := by
  have h1 : a * L ≤ (L + 1) * e := ha ▸ Nat.div_mul_le_self _ _
  have h2 := Nat.div_add_mod a (L + 1)
  have h3 := Nat.mod_lt a (Nat.succ_pos L)
  set q := a / (L + 1)
  set s := a % (L + 1)
  by_contra h
  have h4 : e + 1 ≤ L * q + s := by
    have : a - q = L * q + s := by rw [← h2]; ring_nf; omega
    omega
  rw [← h2] at h1
  nlinarith [Nat.mul_le_mul_left (L + 1) h4]

/-- At least `⌊a/m⌋` of the numbers below `a` are congruent to a given residue `t < m`. -/
private theorem div_le_card_filter_mod_eq {a m : ℕ} (hm : 0 < m) (t : Fin m) :
    a / m ≤ ((range a).filter fun i => i % m = t).card := by
  have h := card_le_card_of_injOn (s := range (a / m))
    (t := (range a).filter fun i => i % m = t) (fun i => i * m + t)
    (fun i hi => by
      have hi : i + 1 ≤ a / m := mem_range.1 hi
      refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
      · calc i * m + t < (i + 1) * m := by nlinarith [t.isLt]
          _ ≤ a / m * m := Nat.mul_le_mul_right _ hi
          _ ≤ a := Nat.div_mul_le_self _ _
      · simp [Nat.add_mod, Nat.mod_eq_of_lt t.isLt])
    (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel hij))
  simpa using h

/-- **Fibres of the projection to the first `n - a` coordinates.** At most `L` codewords of a
code list decodable from `e` errors with list size `L` agree on the first `n - a` coordinates,
where `a = ⌊(L + 1)e/L⌋ ≤ n`. -/
private theorem card_fiber_le {α : Type*} [DecidableEq α] {n e L a : ℕ}
    (C : Finset (Fin n → α)) (ha : a = (L + 1) * e / L) (han : a ≤ n)
    (hdec : IsListDecodable C e L) (z : Fin (n - a) → α) :
    (C.filter fun c => (fun i : Fin (n - a) => c (Fin.castLE (Nat.sub_le n a) i)) = z).card ≤
      L := by
  set S := C.filter fun c => (fun i : Fin (n - a) => c (Fin.castLE (Nat.sub_le n a) i)) = z
  by_contra hcard
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (show L + 1 ≤ S.card by omega)
  have hm : 0 < L + 1 := Nat.succ_pos L
  -- Enumerate the `L + 1` chosen codewords.
  let f : Fin (L + 1) ≃ T := (T.equivFin.trans (finCongr hTcard)).symm
  -- The common prefix, then the last `a` coordinates handed to the codewords in turn.
  let y : Fin n → α := fun j =>
    if h : j.val < n - a then z ⟨j.val, h⟩
    else (f ⟨(j.val - (n - a)) % (L + 1), Nat.mod_lt _ hm⟩).1 j
  have hprefix : ∀ c ∈ S, ∀ j : Fin n, ∀ h : j.val < n - a, c j = z ⟨j.val, h⟩ := by
    intro c hc j h
    have hc := congrFun (mem_filter.1 hc).2 ⟨j.val, h⟩
    simpa using hc
  have hdist : ∀ t : Fin (L + 1), hammingDist y (f t).1 ≤ e := by
    intro t
    set c : Fin n → α := (f t).1
    have hcS : c ∈ S := hTS (f t).2
    have hle : hammingDist y c ≤ ((range a).filter fun i => ¬ i % (L + 1) = t).card := by
      refine card_le_card_of_injOn (fun j : Fin n => j.val - (n - a)) (fun j hj => ?_)
        (fun j hj k hk hjk => ?_)
      · have hj : y j ≠ c j := (mem_filter.1 hj).2
        have hge : ¬ j.val < n - a := fun h => hj (by simp [y, h, hprefix c hcS j h])
        refine mem_filter.2 ⟨mem_range.2 (show j.val - (n - a) < a by have := j.isLt; omega),
          fun hmod => hj ?_⟩
        have : (⟨(j.val - (n - a)) % (L + 1), Nat.mod_lt _ hm⟩ : Fin (L + 1)) = t :=
          Fin.ext hmod
        simp [y, hge, this, c]
      · have hj : y j ≠ c j := (mem_filter.1 (mem_coe.1 hj)).2
        have hk : y k ≠ c k := (mem_filter.1 (mem_coe.1 hk)).2
        have hj' : ¬ j.val < n - a := fun h => hj (by simp [y, h, hprefix c hcS j h])
        have hk' : ¬ k.val < n - a := fun h => hk (by simp [y, h, hprefix c hcS k h])
        have hjk' : j.val - (n - a) = k.val - (n - a) := hjk
        exact Fin.ext (by omega)
    have hsplit := card_filter_add_card_filter_not (s := range a)
      (fun i => i % (L + 1) = t)
    rw [card_range] at hsplit
    have hgood := div_le_card_filter_mod_eq (a := a) hm t
    have := sub_div_succ_le ha
    omega
  have hsub : T ⊆ C.filter fun c => hammingDist y c ≤ e := by
    intro c hc
    refine mem_filter.2 ⟨(mem_filter.1 (hTS hc)).1, ?_⟩
    simpa using hdist (f.symm ⟨c, hc⟩)
  have := card_le_card hsub
  have := hdec y
  omega

/-- **Generalized Singleton bound for list decoding.** A finite code $C$ of length $n$ over a
nonempty alphabet of size $q$, list decodable from $e$ errors with list size $L \ge 1$,
satisfies $|C| \le L q^{n - a}$ for $a = \lfloor (L + 1)e/L \rfloor \le n$. For a linear code
over a field of size $q > L$, its dimension is at most $n - a$.

For $e = \lfloor \rho n \rfloor$ with $\rho \ge 0$, positive length $n$, nonempty $C$ and
$q \ge 2$, the rate $R = \log_q |C| / n$ satisfies the explicit finite-length bound
$$\rho \le \frac{L}{L + 1}(1 - R) + \frac{\frac{L}{L + 1}(\log_q L + 1) + 1}{n}.$$
For fixed $q$ and $L$, the final term tends to zero, giving the asymptotic bound.
The case $L = 1$ recovers the Singleton bound. The assumptions that the alphabet is nonempty
and that $\rho \ge 0$ are kept from the source's setting; the bounds hold without them.

Source: Chong Shangguan and Itzhak Tamo, "Combinatorial list-decoding of Reed-Solomon codes
beyond the Johnson radius", STOC 2020, arXiv:1911.01502, Theorem 1.2, equations (1) and (2),
for the size and dimension bounds. The source does not prove the finite-length rate bound. -/
theorem generalizedSingletonBound
    {α : Type*} [Fintype α] [DecidableEq α] [_hα : Nonempty α]
    {n q e L a : ℕ} (C : Finset (Fin n → α))
    (hq : Fintype.card α = q) (hL : 1 ≤ L)
    (ha : a = (L + 1) * e / L) (han : a ≤ n)
    (hdec : IsListDecodable C e L) :
    C.card ≤ L * q ^ (n - a) ∧
      (∀ (inst : Field α),
        letI := inst
        ∀ D : Submodule α (Fin n → α),
          (∀ c, c ∈ C ↔ c ∈ D) → L < q →
          Module.finrank α D ≤ n - a) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → e = ⌊ρ * (n : ℝ)⌋₊ →
          0 < n → C.Nonempty → 2 ≤ q →
        let R := Real.logb (q : ℝ) (C.card : ℝ) / (n : ℝ)
        ρ ≤ (L : ℝ) / ((L : ℝ) + 1) * (1 - R) +
          ((L : ℝ) / ((L : ℝ) + 1) * (Real.logb (q : ℝ) (L : ℝ) + 1) + 1) /
            (n : ℝ)) := by
  -- The size bound: count codewords by their first `n - a` coordinates.
  have hcard : C.card ≤ L * q ^ (n - a) := by
    have h := card_le_mul_card_image_of_maps_to (s := C)
      (t := (univ : Finset (Fin (n - a) → α)))
      (f := fun c i => c (Fin.castLE (Nat.sub_le n a) i)) (fun _ _ => mem_univ _) L
      (fun z _ => card_fiber_le C ha han hdec z)
    simpa [card_univ, Fintype.card_fun, hq] using h
  refine ⟨hcard, ?_, ?_⟩
  · -- The dimension bound: `q ^ k ≤ L * q ^ (n - a) < q ^ (n - a + 1)`.
    intro inst D hlinear hqL
    have hD : Nat.card D = C.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun c => (hlinear c).symm)
    have hpow : q ^ Module.finrank α D ≤ L * q ^ (n - a) := by
      have h := Module.natCard_eq_pow_finrank (K := α) (V := D)
      rw [hD, Nat.card_eq_fintype_card, hq] at h
      rw [← h]
      exact hcard
    have hq1 : 1 < q := by omega
    have hlt : q ^ Module.finrank α D < q ^ (n - a + 1) :=
      hpow.trans_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hqL (by positivity))
    have := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
    omega
  · -- The rate bound: take `log_q` of the size bound.
    intro ρ _ he hn hC hq₂ R
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq₂
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : Real.logb q C.card ≤ Real.logb q L + ((n - a : ℕ) : ℝ) := by
      have h1 : (C.card : ℝ) ≤ L * (q : ℝ) ^ (n - a) := by exact_mod_cast hcard
      calc Real.logb q C.card ≤ Real.logb q (L * (q : ℝ) ^ (n - a)) :=
            Real.logb_le_logb_of_le hq1 hCpos h1
        _ = Real.logb q L + ((n - a : ℕ) : ℝ) := by
            rw [Real.logb_mul hLpos.ne' (by positivity), Real.logb_pow,
              Real.logb_self_eq_one hq1, mul_one]
    have hRn : R * n = Real.logb q C.card := div_mul_cancel₀ _ hnpos.ne'
    have hsub : ((n - a : ℕ) : ℝ) = n - a := by push_cast [han]; ring
    have hfl : ρ * n < e + 1 := by rw [he]; exact Nat.lt_floor_add_one _
    have hdiv : ((L : ℝ) + 1) * e < L * (a + 1) := by
      have : (L + 1) * e < L * (a + 1) := by
        rw [ha]; exact Nat.lt_mul_div_succ _ (by omega)
      exact_mod_cast this
    have ha' : (a : ℝ) ≤ n - R * n + Real.logb q L := by linarith
    have key : ((L : ℝ) + 1) * (ρ * n) <
        L * (n - R * n) + L * (Real.logb q L + 1) + (L + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left ha' hLpos.le,
        mul_lt_mul_of_pos_left hfl (by positivity : (0 : ℝ) < L + 1)]
    have hexp : ((L : ℝ) / ((L : ℝ) + 1) * (1 - R) +
        ((L : ℝ) / ((L : ℝ) + 1) * (Real.logb (q : ℝ) (L : ℝ) + 1) + 1) / (n : ℝ)) *
          (((L : ℝ) + 1) * n) = L * (n - R * n) + L * (Real.logb q L + 1) + (L + 1) := by
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < ((L : ℝ) + 1) * n)
    rw [hexp]
    nlinarith

end InformationTheory
