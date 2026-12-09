/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
import MathlibExt.Analysis.SpecialFunctions.Elliptic.AbelTheorem

/-!
# Weierstrass addition theorem

For a period pair `L` and complex numbers `z`, `w` off its lattice, with `z + w` and `z - w`
also off the lattice, the addition formula expresses `℘[L] (z + w)` in terms of the values
and derivatives at `z` and `w`. The proof uses the divisors of the chord function and the
fibers of `℘`, together with the degree and sum conclusions of Abel's theorem.

## Main results

* `MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem`:
  the addition theorem for the Weierstrass function.

## References

* NIST Digital Library of Mathematical Functions, §23.10(i), equation 23.10.1
  (https://dlmf.nist.gov/23.10).
-/

@[expose] public section

namespace MathlibExt.Analysis.WeierstrassAdditionTheoremWanted

open Filter Set
open scoped Topology PeriodPair

private theorem order_periodic (L : PeriodPair) (f : ℂ → ℂ)
    (hp : L.IsLatticePeriodic f) (z w : ℂ) (h : z - w ∈ L.lattice) :
    meromorphicOrderAt f z = meromorphicOrderAt f w := by
  have h' := (hp ⟨z - w, h⟩).meromorphicOrderAt_add w
  simpa using h'

private theorem order_out (L : PeriodPair) (f : ℂ → ℂ)
    (hp : L.IsLatticePeriodic f) (z : ℂ) :
    meromorphicOrderAt f (Quotient.out (Submodule.Quotient.mk z : ℂ ⧸ L.lattice)) =
      meromorphicOrderAt f z := by
  apply order_periodic L f hp
  exact (Submodule.Quotient.eq L.lattice).mp (Quotient.out_eq _)

private theorem order_nonzero_of_zero (f : ℂ → ℂ) (z : ℂ)
    (ha : AnalyticAt ℂ f z) (hz : f z = 0) : meromorphicOrderAt f z ≠ 0 := by
  rw [ha.meromorphicOrderAt_eq]
  simpa using (not_congr ha.analyticOrderAt_eq_zero).mpr (by simpa using hz)

private theorem zero_of_order_nonzero (f : ℂ → ℂ) (z : ℂ)
    (ha : AnalyticAt ℂ f z) (h : meromorphicOrderAt f z ≠ 0) : f z = 0 := by
  by_contra hn
  apply h
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
  simp

private theorem finite_divisor (L : PeriodPair) (f : ℂ → ℂ)
    (hp : L.IsLatticePeriodic f) (hnt : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (s : Finset (ℂ ⧸ L.lattice))
    (hs : ∀ z, meromorphicOrderAt f z ≠ 0 → (Submodule.Quotient.mk z : ℂ ⧸ L.lattice) ∈ s) :
    ∃ D : (ℂ ⧸ L.lattice) →₀ ℤ,
      ∀ z, meromorphicOrderAt f z = (D (Submodule.Quotient.mk z) : WithTop ℤ) := by
  classical
  let v (q : ℂ ⧸ L.lattice) := (meromorphicOrderAt f q.out).untop (hnt q.out)
  let D := Finsupp.onFinset s v (by
    intro q hq
    have h : meromorphicOrderAt f q.out ≠ 0 := by
      intro h
      apply hq
      simp [v, h]
    simpa using hs q.out h)
  refine ⟨D, fun z ↦ ?_⟩
  change meromorphicOrderAt f z = (v (Submodule.Quotient.mk z) : WithTop ℤ)
  rw [WithTop.coe_untop, order_out L f hp]

private theorem degree_two_fiber (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    ∃ D : (ℂ ⧸ L.lattice) →₀ ℤ,
      (∀ t, meromorphicOrderAt (fun t ↦ ℘[L] t - ℘[L] z) t =
        (D (Submodule.Quotient.mk t) : WithTop ℤ)) ∧
      D = Finsupp.single (Submodule.Quotient.mk z) 1 +
        Finsupp.single (Submodule.Quotient.mk (-z)) 1 - Finsupp.single 0 2 := by
  classical
  let f (t : ℂ) := ℘[L] t - ℘[L] z
  let Z : ℂ ⧸ L.lattice := Submodule.Quotient.mk z
  have hf := L.isEllipticFunction_weierstrassP_sub (℘[L] z)
  obtain ⟨D, hD⟩ := finite_divisor L f hf.periodic
    (L.meromorphicOrderAt_weierstrassP_sub_ne_top (℘[L] z)) {0, Z, -Z} (by
      intro t ht
      by_cases htL : t ∈ L.lattice
      · simp [(Submodule.Quotient.mk_eq_zero L.lattice).mpr htL]
      · have he := zero_of_order_nonzero f t (L.analyticAt_weierstrassP_sub (℘[L] z) htL) ht
        have he' : ℘[L] z = ℘[L] t := (sub_eq_zero.mp he).symm
        rcases (L.weierstrassP_eq_weierstrassP_iff hz htL).mp he' with h | h
        · have := (Submodule.Quotient.eq L.lattice).mpr h
          simp [Z, this]
        · have := (Submodule.Quotient.eq L.lattice (x := t) (y := -z)).mpr (by simpa using h)
          simp [Z, this, Submodule.Quotient.mk_neg])
  refine ⟨D, hD, ?_⟩
  have hZ : Z ≠ 0 := by simpa [Z, Submodule.Quotient.mk_eq_zero] using hz
  have h0 : D 0 = -2 := by
    have := hD 0
    rw [L.meromorphicOrderAt_weierstrassP_sub_of_mem _ L.lattice.zero_mem] at this
    simpa using (WithTop.coe_inj.mp this.symm)
  have hdeg : D.sum (fun _ n ↦ n) = 0 := hf.sum_eq_zero_of_meromorphicOrderAt_eq hD
  have heven : D (-Z) = D Z := by
    have he : f ∘ Neg.neg = f := by funext t; simp [f]
    have ho : meromorphicOrderAt f (-z) = meromorphicOrderAt f z := by
      have hc := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (x := z)
        (g := Neg.neg) analyticAt_id.neg (by rw [(hasDerivAt_neg z).deriv]; norm_num)
      rw [he] at hc
      exact hc.symm
    have := (hD (-z)).symm.trans (ho.trans (hD z))
    exact_mod_cast this
  have hsupp : D.support ⊆ {0, Z, -Z} := by
    intro q hq
    have ht : meromorphicOrderAt f q.out ≠ 0 := by
      rw [hD]
      simpa using (Finsupp.mem_support_iff.mp hq)
    by_cases hq0 : q = 0
    · simp [hq0]
    · have htL : q.out ∉ L.lattice := by
        intro h
        apply hq0
        simpa using ((Submodule.Quotient.mk_eq_zero L.lattice).mpr h :
          (Submodule.Quotient.mk q.out : ℂ ⧸ L.lattice) = 0)
      have he := zero_of_order_nonzero f q.out (L.analyticAt_weierstrassP_sub (℘[L] z) htL) ht
      rcases (L.weierstrassP_eq_weierstrassP_iff hz htL).mp (sub_eq_zero.mp he).symm with h | h
      · have := (Submodule.Quotient.eq L.lattice).mpr h
        simp_all [Z]
      · have := (Submodule.Quotient.eq L.lattice (x := q.out) (y := -z)).mpr (by simpa using h)
        simp_all [Z, Submodule.Quotient.mk_neg]
  have hsum : (∑ q ∈ ({0, Z, -Z} : Finset (ℂ ⧸ L.lattice)), D q) = 0 := by
    rw [Finsupp.sum_of_support_subset D hsupp (fun _ n ↦ n) (by simp)] at hdeg
    exact hdeg
  have hnZ : -Z ≠ 0 := neg_ne_zero.mpr hZ
  by_cases heq : Z = -Z
  · have hset : ({0, Z, -Z} : Finset (ℂ ⧸ L.lattice)) = {0, Z} := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr (h.trans heq.symm)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hDZ : D Z = 2 := by
      rw [hset, Finset.sum_pair hZ.symm, h0] at hsum
      omega
    ext q
    change D q = (Finsupp.single Z 1 + Finsupp.single (-Z) 1 -
      Finsupp.single 0 2 : (ℂ ⧸ L.lattice) →₀ ℤ) q
    by_cases hq : q = 0
    · subst q
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
        ite_eq_right hZ, ite_eq_right hnZ, h0]
      norm_num
    · by_cases hqZ : q = Z
      · subst q
        simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
          ite_eq_left heq.symm, ite_eq_right hZ.symm, hDZ]
        norm_num
      · have hqnZ : q ≠ -Z := fun h ↦ hqZ (h.trans heq.symm)
        have hDq : D q = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ by
          have := hsupp h
          simp [hq, hqZ, hqnZ] at this)
        simp [hDq, Ne.symm hq, Ne.symm hqZ, Ne.symm hqnZ]
  · have hDZ : D Z = 1 := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hZ.symm, hnZ.symm, heq, false_or, not_false_eq_true,
        Finset.sum_singleton, h0, heven] at hsum
      omega
    ext q
    change D q = (Finsupp.single Z 1 + Finsupp.single (-Z) 1 -
      Finsupp.single 0 2 : (ℂ ⧸ L.lattice) →₀ ℤ) q
    by_cases hq : q = 0
    · subst q; simp [h0, hZ]
    · by_cases hqZ : q = Z
      · subst q; simp [hDZ, hZ.symm, Ne.symm heq]
      · by_cases hqnZ : q = -Z
        · subst q; simp [heven, hDZ, hnZ.symm, heq]
        · have hDq : D q = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ by
            have := hsupp h
            simp [hq, hqZ, hqnZ] at this)
          simp [hDq, Ne.symm hq, Ne.symm hqZ, Ne.symm hqnZ]

private theorem sum_one_single {A : Type*} (E : A →₀ ℤ)
    (hn : ∀ q, 0 ≤ E q) (hs : E.sum (fun _ n ↦ n) = 1) :
    ∃ q, E = Finsupp.single q 1 := by
  classical
  let N := E.mapRange Int.toNat (by simp)
  have hc : N.sum (fun _ n ↦ (n : ℤ)) = E.sum (fun _ n ↦ n) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    apply Finset.sum_congr rfl
    intro q hq
    exact Int.toNat_of_nonneg (hn q)
  have hsN : N.sum (fun _ n ↦ n) = 1 := by
    have hcast : (N.sum (fun _ n ↦ n) : ℤ) = N.sum (fun _ n ↦ (n : ℤ)) := by
      simp [Finsupp.sum]
    exact_mod_cast hcast.trans (hc.trans hs)
  obtain ⟨q, hq⟩ := (Finsupp.sum_eq_one_iff N).mp hsN
  refine ⟨q, ?_⟩
  ext t
  have ht := congrArg (fun d : A →₀ ℕ ↦ (d t : ℤ)) hq
  simp only [N, Finsupp.mapRange_apply, Int.toNat_of_nonneg (hn t)] at ht
  simpa only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using ht

private theorem order_chord_zero (L : PeriodPair) (a b : ℂ) :
    meromorphicOrderAt (fun t ↦ ℘'[L] t - a * ℘[L] t - b) 0 = -3 := by
  have hy : meromorphicOrderAt ℘'[L] 0 = (-3 : ℤ) := by
    rw [← L.deriv_weierstrassP]
    simpa using meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num)
      (L.order_weierstrassP 0 L.lattice.zero_mem)
  have hx : meromorphicOrderAt ℘[L] 0 = (-2 : ℤ) := L.order_weierstrassP 0 L.lattice.zero_mem
  have hm (c : ℂ) : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun t ↦ c * ℘[L] t) 0 := by
    rw [fun_meromorphicOrderAt_mul (by fun_prop) (by fun_prop), hx]
    have := (analyticAt_const (v := c) : AnalyticAt ℂ (fun _ : ℂ ↦ c) 0).meromorphicOrderAt_nonneg
    simpa [add_comm] using add_le_add_right this (-2 : WithTop ℤ)
  have hn : (-2 : WithTop ℤ) ≤ meromorphicOrderAt (fun t ↦ -a * ℘[L] t - b) 0 := by
    have hadd := meromorphicOrderAt_add (f₁ := fun t ↦ -a * ℘[L] t)
      (f₂ := fun _ ↦ -b) (x := 0) (by fun_prop) (by fun_prop)
    exact (le_min (hm (-a)) (le_trans (by decide)
      analyticAt_const.meromorphicOrderAt_nonneg)).trans hadd
  have he : (fun t ↦ ℘'[L] t - a * ℘[L] t - b) =
      ℘'[L] + (fun t ↦ -a * ℘[L] t - b) := by funext t; simp; ring
  rw [he, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop)
    (by rw [hy]; exact lt_of_lt_of_le (by decide) hn), hy]
  norm_cast

private theorem single_neg (L : PeriodPair) (q r : ℂ ⧸ L.lattice) (n : ℤ) :
    (Finsupp.single q n) (-r) = (Finsupp.single (-q) n) r := by
  classical
  simp only [Finsupp.single_apply, neg_eq_iff_eq_neg]

private theorem extract_third (L : PeriodPair) (D : (ℂ ⧸ L.lattice) →₀ ℤ)
    (Z W : ℂ ⧸ L.lattice) (hZ : Z ≠ 0) (hW : W ≠ 0) (hZW : Z ≠ W)
    (h0 : D 0 = -3) (hpos : ∀ q, q ≠ 0 → 0 ≤ D q)
    (hDZ : 1 ≤ D Z) (hDW : 1 ≤ D W) (hdeg : D.sum (fun _ n ↦ n) = 0)
    (hsum : D.sum (fun q n ↦ n • q) = 0) :
    D = Finsupp.single Z 1 + Finsupp.single W 1 +
      Finsupp.single (-(Z + W)) 1 - Finsupp.single 0 3 := by
  classical
  let E := D + Finsupp.single 0 3 - Finsupp.single Z 1 - Finsupp.single W 1
  have hn : ∀ q, 0 ≤ E q := by
    intro q
    by_cases hq0 : q = 0
    · subst q; simp [E, h0, hZ, hW]
    · by_cases hqZ : q = Z
      · subst q; simp [E, hZ.symm, hZW.symm]; omega
      · by_cases hqW : q = W
        · subst q; simp [E, hW.symm, hZW]; omega
        · simpa [E, Ne.symm hq0, Ne.symm hqZ, Ne.symm hqW] using hpos q hq0
  have hedeg : E.sum (fun _ n ↦ n) = 1 := by
    simp only [E, Finsupp.sum_sub_index
      (h := fun (_ : ℂ ⧸ L.lattice) (n : ℤ) ↦ n) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (h := fun (_ : ℂ ⧸ L.lattice) (n : ℤ) ↦ n)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index (h := fun (_ : ℂ ⧸ L.lattice) (n : ℤ) ↦ n) (by rfl), hdeg]
    norm_num
  obtain ⟨T, hT⟩ := sum_one_single E hn hedeg
  have hdec : D = Finsupp.single Z 1 + Finsupp.single W 1 +
      Finsupp.single T 1 - Finsupp.single 0 3 := by
    change D + Finsupp.single 0 3 - Finsupp.single Z 1 - Finsupp.single W 1 =
      Finsupp.single T 1 at hT
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hT
    apply eq_sub_iff_add_eq.mpr
    exact hT.trans (by abel)
  rw [hdec] at hsum
  simp only [Finsupp.sum_sub_index
    (h := fun (q : ℂ ⧸ L.lattice) (n : ℤ) ↦ n • q) (fun _ _ _ ↦ sub_smul _ _ _),
    Finsupp.sum_add_index' (h := fun (q : ℂ ⧸ L.lattice) (n : ℤ) ↦ n • q)
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _),
    Finsupp.sum_single_index (h := fun (q : ℂ ⧸ L.lattice) (n : ℤ) ↦ n • q) (by simp),
    one_smul, smul_zero, sub_zero] at hsum
  have hTeq : T = -(Z + W) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm, add_left_comm, add_assoc] using hsum
  simpa only [hTeq] using hdec

private theorem chord_factorization (y a b g₂ g₃ X Z W Y V : ℂ)
    (hd : Z - W ≠ 0) (hZ : Y ^ 2 = 4 * Z ^ 3 - g₂ * Z - g₃)
    (hW : V ^ 2 = 4 * W ^ 3 - g₂ * W - g₃)
    (hX : y ^ 2 = 4 * X ^ 3 - g₂ * X - g₃)
    (ha : a * (Z - W) = Y - V) (hb : b = Y - a * Z) :
    (y - (a * X + b)) * (y + (a * X + b)) =
      4 * (X - Z) * (X - W) * (X - (a ^ 2 / 4 - Z - W)) := by
  have hlineZ : Y = a * Z + b := by linear_combination -hb
  have hlineW : V = a * W + b := by linear_combination -hb + ha
  have h₂ : (Z - W) * (g₂ - (4 * (Z ^ 2 + Z * W + W ^ 2) -
      a ^ 2 * (Z + W) - 2 * a * b)) = 0 := by
    rw [hlineZ] at hZ
    rw [hlineW] at hW
    linear_combination hZ - hW
  have hg₂ := (mul_eq_zero.mp h₂).resolve_left hd
  have h₃ : g₃ = 4 * Z ^ 3 - g₂ * Z - (a * Z + b) ^ 2 := by
    rw [hlineZ] at hZ
    linear_combination hZ
  rw [h₃, sub_eq_zero.mp hg₂] at hX
  linear_combination hX

private theorem value_classes (L : PeriodPair) (z t : ℂ)
    (hz : z ∉ L.lattice) (ht : t ∉ L.lattice) (he : ℘[L] t = ℘[L] z) :
    (Submodule.Quotient.mk t : ℂ ⧸ L.lattice) = Submodule.Quotient.mk z ∨
    (Submodule.Quotient.mk t : ℂ ⧸ L.lattice) = -Submodule.Quotient.mk z := by
  rcases (L.weierstrassP_eq_weierstrassP_iff hz ht).mp he.symm with h | h
  · exact Or.inl ((Submodule.Quotient.eq L.lattice).mpr h)
  · exact Or.inr (by
      rw [← Submodule.Quotient.mk_neg]
      exact (Submodule.Quotient.eq L.lattice).mpr (by simpa using h))

/-- **The addition theorem for the Weierstrass function.** Let `L` be a period pair with
lattice `Λ = ℤ ω₁ + ℤ ω₂`, Weierstrass function `℘` and derivative `℘'`. For `w ∉ Λ` and
`z ∉ Λ` with `z + w ∉ Λ` and `z - w ∉ Λ`,

`℘(z + w) = 1 / 4 * ((℘'(z) - ℘'(w)) / (℘(z) - ℘(w))) ^ 2 - ℘(z) - ℘(w)`.

Source: NIST Digital Library of Mathematical Functions, §23.10(i), equation 23.10.1
(https://dlmf.nist.gov/23.10). -/
public theorem weierstrass_addition_theorem
    (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    ℘[L] (z + w) = 1 / 4 * ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) ^ 2
      - ℘[L] z - ℘[L] w := by
  classical
  have hd : ℘[L] z - ℘[L] w ≠ 0 := by
    intro he
    rcases (L.weierstrassP_eq_weierstrassP_iff hz hw).mp (sub_eq_zero.mp he) with h | h
    · exact hsub (by simpa using L.lattice.neg_mem h)
    · exact hadd (by simpa [add_comm] using h)
  let a := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)
  let b := ℘'[L] z - a * ℘[L] z
  let c := a ^ 2 / 4 - ℘[L] z - ℘[L] w
  let f (t : ℂ) := ℘'[L] t - a * ℘[L] t - b
  let Z : ℂ ⧸ L.lattice := Submodule.Quotient.mk z
  let W : ℂ ⧸ L.lattice := Submodule.Quotient.mk w
  have ha : a * (℘[L] z - ℘[L] w) = ℘'[L] z - ℘'[L] w := div_mul_cancel₀ _ hd
  have hf : L.IsEllipticFunction f :=
    ⟨by fun_prop, fun l t ↦ by simp [f, L.derivWeierstrassP_add_coe, L.weierstrassP_add_coe]⟩
  have hfa (t : ℂ) (ht : t ∉ L.lattice) : AnalyticAt ℂ f t :=
    ((L.analyticOnNhd_derivWeierstrassP t ht).sub
      (analyticAt_const.mul (L.analyticOnNhd_weierstrassP t ht))).sub analyticAt_const
  have h0 := order_chord_zero L a b
  have hnt : ∀ t, meromorphicOrderAt f t ≠ ⊤ := fun t ↦
    hf.meromorphic.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (x := 0) isPreconnected_univ (mem_univ _) (mem_univ _) (by
        rw [h0]
        simp)
  have hrel (t : ℂ) (ht : t ∉ L.lattice) :
      f t * f (-t) = -4 * (℘[L] t - ℘[L] z) * (℘[L] t - ℘[L] w) * (℘[L] t - c) := by
    have he := chord_factorization (℘'[L] t) a b L.g₂ L.g₃
      (℘[L] t) (℘[L] z) (℘[L] w) (℘'[L] z) (℘'[L] w) hd
      (L.derivWeierstrassP_sq z hz) (L.derivWeierstrassP_sq w hw)
      (L.derivWeierstrassP_sq t ht) ha rfl
    simp only [f, L.derivWeierstrassP_neg, L.weierstrassP_neg, c]
    linear_combination -he
  obtain ⟨u, hu, huc⟩ := L.exists_weierstrassP_eq c
  let U : ℂ ⧸ L.lattice := Submodule.Quotient.mk u
  obtain ⟨D, hD⟩ := finite_divisor L f hf.periodic hnt {0, Z, -Z, W, -W, U, -U} (by
    intro t ht
    by_cases htL : t ∈ L.lattice
    · simp [(Submodule.Quotient.mk_eq_zero L.lattice).mpr htL]
    · have hft := zero_of_order_nonzero f t (hfa t htL) ht
      have hp := hrel t htL
      rw [hft, zero_mul] at hp
      have hr : (℘[L] t - ℘[L] z) * (℘[L] t - ℘[L] w) * (℘[L] t - c) = 0 := by
        have he : (-4 : ℂ) * ((℘[L] t - ℘[L] z) * (℘[L] t - ℘[L] w) * (℘[L] t - c)) = 0 := by
          simpa only [mul_assoc] using hp.symm
        exact (mul_eq_zero.mp he).resolve_left (by norm_num)
      simp only [mul_eq_zero, sub_eq_zero] at hr
      rcases hr with (h | h) | h
      · rcases value_classes L z t hz htL h with h | h <;> simp [Z, h]
      · rcases value_classes L w t hw htL h with h | h <;> simp [W, h]
      · rcases value_classes L u t hu htL (h.trans huc.symm) with h | h <;> simp [U, h])
  have hZ : Z ≠ 0 := by simpa [Z, Submodule.Quotient.mk_eq_zero] using hz
  have hW : W ≠ 0 := by simpa [W, Submodule.Quotient.mk_eq_zero] using hw
  have hZW : Z ≠ W := fun h ↦ hsub ((Submodule.Quotient.eq L.lattice).mp h)
  have hD0 : D 0 = -3 := by
    have he := hD 0
    rw [h0] at he
    simpa using WithTop.coe_inj.mp he.symm
  have hpos : ∀ q, q ≠ 0 → 0 ≤ D q := by
    intro q hq
    have ht : q.out ∉ L.lattice := by
      intro h
      apply hq
      simpa using ((Submodule.Quotient.mk_eq_zero L.lattice).mpr h :
        (Submodule.Quotient.mk q.out : ℂ ⧸ L.lattice) = 0)
    have he := (hfa q.out ht).meromorphicOrderAt_nonneg
    rw [hD] at he
    simpa using he
  have hdz : 1 ≤ D Z := by
    have he : f z = 0 := by dsimp [f, b]; ring
    have hn := order_nonzero_of_zero f z (hfa z hz) he
    rw [hD] at hn
    have hn' : D Z ≠ 0 := by exact_mod_cast hn
    have hp := hpos Z hZ
    omega
  have hdw : 1 ≤ D W := by
    have he : f w = 0 := by dsimp [f, b]; linear_combination ha
    have hn := order_nonzero_of_zero f w (hfa w hw) he
    rw [hD] at hn
    have hn' : D W ≠ 0 := by exact_mod_cast hn
    have hp := hpos W hW
    omega
  have hdec := extract_third L D Z W hZ hW hZW hD0 hpos hdz hdw
    (hf.sum_eq_zero_of_meromorphicOrderAt_eq hD)
    (hf.sum_smul_eq_zero_of_meromorphicOrderAt_eq hD)
  obtain ⟨Dz, hDz, hDzdec⟩ := degree_two_fiber L z hz
  obtain ⟨Dw, hDw, hDwdec⟩ := degree_two_fiber L w hw
  obtain ⟨Du, hDu, _⟩ := degree_two_fiber L u hu
  have hprod (t : ℂ) : D (Submodule.Quotient.mk t) + D (Submodule.Quotient.mk (-t)) =
      Dz (Submodule.Quotient.mk t) + Dw (Submodule.Quotient.mk t) +
        Du (Submodule.Quotient.mk t) := by
    have hev : (fun s ↦ f s * f (-s)) =ᶠ[𝓝[≠] t]
        (fun s ↦ -4 * (℘[L] s - ℘[L] z) * (℘[L] s - ℘[L] w) * (℘[L] s - ℘[L] u)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds t),
        self_mem_nhdsWithin] with s hs hst
      have hsL : s ∉ L.lattice := by
        intro hsL
        exact hs ⟨hsL, hst⟩
      simpa only [huc] using hrel s hsL
    have ho := meromorphicOrderAt_congr hev
    have hc : meromorphicOrderAt (fun s ↦ f (-s)) t = meromorphicOrderAt f (-t) :=
      meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := Neg.neg) analyticAt_id.neg
        (by rw [(hasDerivAt_neg t).deriv]; norm_num)
    rw [fun_meromorphicOrderAt_mul (by fun_prop) (by fun_prop), hc,
      fun_meromorphicOrderAt_mul (by fun_prop) (by fun_prop),
      fun_meromorphicOrderAt_mul (by fun_prop) (by fun_prop),
      fun_meromorphicOrderAt_mul (by fun_prop) (by fun_prop),
      meromorphicOrderAt_const, hD t, hD (-t), hDz t, hDw t, hDu t] at ho
    norm_num at ho
    exact_mod_cast ho
  have hUdiv : Du = Finsupp.single (-(Z + W)) 1 + Finsupp.single (Z + W) 1 -
      Finsupp.single 0 2 := by
    ext q
    have he := hprod q.out
    have hqout : (Submodule.Quotient.mk q.out : ℂ ⧸ L.lattice) = q := Quotient.out_eq q
    simp only [Submodule.Quotient.mk_neg, hqout] at he
    rw [hdec, hDzdec, hDwdec] at he
    simp only [Submodule.Quotient.mk_neg] at he
    change (Finsupp.single Z 1 + Finsupp.single W 1 + Finsupp.single (-(Z + W)) 1 -
      Finsupp.single 0 3 : (ℂ ⧸ L.lattice) →₀ ℤ) q +
      (Finsupp.single Z 1 + Finsupp.single W 1 + Finsupp.single (-(Z + W)) 1 -
        Finsupp.single 0 3 : (ℂ ⧸ L.lattice) →₀ ℤ) (-q) =
      (Finsupp.single Z 1 + Finsupp.single (-Z) 1 - Finsupp.single 0 2 : (ℂ ⧸ L.lattice) →₀ ℤ) q +
      (Finsupp.single W 1 + Finsupp.single (-W) 1 -
        Finsupp.single 0 2 : (ℂ ⧸ L.lattice) →₀ ℤ) q + Du q at he
    simp only [Finsupp.add_apply, Finsupp.sub_apply, single_neg, neg_neg, neg_zero] at he ⊢
    by_cases hq : q = 0
    · subst q
      simp at he ⊢
      omega
    · simp [Finsupp.single_apply, Ne.symm hq] at he ⊢
      omega
  let t := -(z + w)
  have ht : t ∉ L.lattice := fun h ↦ hadd (by simpa [t] using L.lattice.neg_mem h)
  have hT0 : (-(Z + W) : ℂ ⧸ L.lattice) ≠ 0 := by
    intro h
    apply hadd
    apply (Submodule.Quotient.mk_eq_zero L.lattice).mp
    change Z + W = 0
    exact neg_eq_zero.mp h
  have hDuNonzero : Du (Submodule.Quotient.mk t) ≠ 0 := by
    rw [hUdiv]
    change (Finsupp.single (-(Z + W)) 1 + Finsupp.single (Z + W) 1 -
      Finsupp.single 0 2 : (ℂ ⧸ L.lattice) →₀ ℤ) (-(Z + W)) ≠ 0
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
      ite_eq_right hT0.symm]
    split_ifs <;> norm_num
  have he : ℘[L] t = c := by
    have hn : meromorphicOrderAt (fun s ↦ ℘[L] s - ℘[L] u) t ≠ 0 := by
      rw [hDu t]
      exact_mod_cast hDuNonzero
    have he := zero_of_order_nonzero (fun s ↦ ℘[L] s - ℘[L] u) t
      (L.analyticAt_weierstrassP_sub (℘[L] u) ht) hn
    exact (sub_eq_zero.mp he).trans huc
  change ℘[L] (z + w) = 1 / 4 * a ^ 2 - ℘[L] z - ℘[L] w
  simpa only [t, L.weierstrassP_neg, c, div_eq_mul_inv, mul_comm (a ^ 2), one_mul] using he

end MathlibExt.Analysis.WeierstrassAdditionTheoremWanted
