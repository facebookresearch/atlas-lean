/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-!
# The second coset of units at mixed cyclotomic conductor

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 6.
-/

namespace NumberField
open Polynomial IsCMField IsCyclotomicExtension
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K]
private lemma noSquare {ζ : K} (z : IsPrimitiveRoot ζ m) (normal : Odd m ∨ 4 ∣ m) (x : K)
    (ord : IsOfFinOrder x) (eq : x ^ 2 = -ζ) : False := by
  have pos := NeZero.pos m; let d := orderOf x; have hd : 0 < d := orderOf_pos_iff.mpr ord
  have dv : d ∣ 2 * m := (IsPrimitiveRoot.orderOf x).dvd_of_isCyclotomicExtension m hd.ne'
  rcases normal with odd | ⟨a, ha⟩
  · have h := (orderOf_dvd_iff_pow_eq_one.mp dv : x ^ (2 * m) = 1)
    rw [pow_mul, eq, odd.neg_pow, z.pow_eq_one] at h; norm_num at h
  · have mn : x ^ m ≠ 1 := by
      rw [show m = 2 * (2 * a) by omega, pow_mul, eq,
        (show Even (2 * a) from even_two_mul a).neg_pow]
      exact z.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    let l := m.lcm d; have md : m ∣ l := Nat.dvd_lcm_left ..
    have lm : l ∣ 2 * m := Nat.lcm_dvd (dvd_mul_left ..) dv
    obtain ⟨n, hn⟩ := md
    have n2 : n ∣ 2 :=
      (Nat.mul_dvd_mul_iff_left pos).mp (by rw [← hn, mul_comm m 2]; exact lm)
    have eqL : l = 2 * m := by
      rcases (Nat.dvd_prime Nat.prime_two).mp n2 with one | two
      · rw [one, mul_one] at hn
        exact (mn (orderOf_dvd_iff_pow_eq_one.mp (hn ▸ Nat.dvd_lcm_right m d))).elim
      · rw [hn, two, mul_comm]
    have lh :=
      z.lcm_totient_le_finrank (IsPrimitiveRoot.orderOf x)
        (cyclotomic.irreducible_rat (Nat.lcm_pos pos hd))
    change l.totient ≤ Module.finrank ℚ K at lh
    rw [eqL, Nat.totient_two_mul_of_even (by exact ⟨2 * a, by omega⟩),
      IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat pos)] at lh
    have := Nat.totient_pos.mpr pos; omega

private lemma cosets {G : Type*} [CommGroup G] (H : Subgroup G) (u : G) (hu : u ∉ H)
    (idx : H.index = 2) (x : G) : Xor (x ∈ H) (x / u ∈ H) := by
  obtain ⟨v, vout, h⟩ := H.index_eq_two_iff_exists_notMem_and.mp idx
  have vu := (h u).resolve_right hu
  have out : x / u ∈ H ∨ x ∈ H :=
    (h x).imp_left
      (fun vmem => by
        rw [show x / u = x * v / (u * v) by
        simp [div_eq_mul_inv, mul_comm, mul_assoc]]
        exact H.div_mem vmem vu)
  rw [xor_iff_or_and_not_and]; refine ⟨out.symm, ?_⟩; rintro ⟨hx, hy⟩
  exact hu (by simpa using H.div_mem hx hy)

private lemma twoCosets [IsCMField K] {ζ : K} (z : IsPrimitiveRoot ζ m)
    (normal : Odd m ∨ 4 ∣ m) (mixed : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m) :
    ∃ u : (𝓞 K)ˣ,
      u.val = 1 - z.toInteger ∧
        indexRealUnits K = 2 ∧
          u ∉ realUnits K ⊔ Units.torsion K ∧
            ∀ x : (𝓞 K)ˣ,
              Xor (x ∈ realUnits K ⊔ Units.torsion K)
                (x / u ∈ realUnits K ⊔ Units.torsion K) := by
  let zw := z.toInteger; have prim := z.toInteger_isPrimitiveRoot
  have unit : IsUnit (1 - zw) := by
    apply isUnit_iff_dvd_one.mpr
    have h := sub_dvd_eval_sub 1 zw (cyclotomic m (𝓞 K))
    rw [eval_one_cyclotomic_not_prime_pow mixed, prim.isRoot_cyclotomic (NeZero.pos m),
      sub_zero] at h
    exact h
  let u := unit.unit; let ζu : (𝓞 K)ˣ := (prim.isUnit (NeZero.ne m)).unit
  have ht : ζu ∈ Units.torsion K :=
    (CommGroup.mem_torsion _).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨m, NeZero.pos _, by apply Units.ext; exact prim.pow_eq_one⟩)
  have cj : ringOfIntegersComplexConj K zw = ↑(ζu⁻¹) :=
    congrArg _root_.Units.val (unitsComplexConj_torsion K ⟨ζu, ht⟩)
  have rat : (unitsMulComplexConjInv K u).val = -ζu := by
    rw [unitsMulComplexConjInv_apply]
    apply (mul_right_cancel (b := (unitsComplexConj K) u)); rw [inv_mul_cancel_right]
    apply Units.ext
    change 1 - zw = -zw * ringOfIntegersComplexConj K (1 - zw); rw [map_sub, map_one, cj]
    have inv : zw * (↑ζu⁻¹ : 𝓞 K) = 1 := ζu.val_inv; linear_combination -inv
  let H := realUnits K ⊔ Units.torsion K
  have out : u ∉ H := by
    intro mem; obtain ⟨v, hv, t, ht, vt⟩ := Subgroup.mem_sup.mp mem
    have rv : unitsMulComplexConjInv K v = 1 := by
      apply MonoidHom.mem_ker.mp
      rwa [unitsMulComplexConjInv_ker]
    have rt :
      unitsMulComplexConjInv K t ∈
        Subgroup.map (unitsMulComplexConjInv K) (Units.torsion K) :=
      ⟨t, ht, rfl⟩
    rw [map_unitsMulComplexConjInv_torsion] at rt; obtain ⟨b, hb⟩ := rt
    have h : b ^ 2 = unitsMulComplexConjInv K u := by
      rw [← vt, map_mul, rv, one_mul]
      exact hb
    let x : K := ((b.val.val : 𝓞 K) : K)
    have hx : IsOfFinOrder x := by
      obtain ⟨n, hn, hn'⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp b.property)
      apply isOfFinOrder_iff_pow_eq_one.mpr
      exact
        ⟨n, hn, by
          simpa [x, ← map_pow] using congrArg (fun j : (𝓞 K)ˣ => (j.val : K)) hn'⟩
    apply noSquare z normal x hx
    have e := congrArg (fun j : Units.torsion K => (j.val.val : K)) h
    change _ = (((unitsMulComplexConjInv K u).val.val : 𝓞 K) : K) at e; rw [rat] at e
    exact e
  have idx : H.index = 2 :=
    (indexRealUnits_eq_one_or_two K).resolve_left
      (fun h =>
        out
          (show u ∈ H from
            (show H = ⊤ from Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top u))
  exact ⟨u, rfl, idx, out, cosets H u out idx⟩

/-- **The second unit coset in a cyclotomic field of mixed conductor.**
For an odd conductor or one divisible by four, assume that the conductor has at least two
distinct prime factors. The roots of unity and the real units together form a subgroup of
index two in the full unit group. Subtracting a primitive root from one gives a unit in
the other coset. Every unit belongs to exactly one of those two cosets. In particular,
at conductor twelve one minus a primitive twelfth root represents the second coset.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, the twelfth cyclotomic polynomial on p. 96, Remark 6.6(b), p. 100, and the unit
argument on pp. 101–102. Proposition 6.7 treats prime powers; the mixed-conductor result
and the representative of the other coset are derived here. -/
public theorem mixed_conductor_cyclotomic_units_two_cosets (hm : 2 < m)
    (normal : Odd m ∨ 4 ∣ m) (mixed : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m) {ζ : K}
    (z : IsPrimitiveRoot ζ m) :
    let _mixedConductorCMField : IsCMField K :=
      IsCyclotomicExtension.Rat.isCMField K ⟨m, Set.mem_singleton _, hm⟩
    ∃ u : (𝓞 K)ˣ,
      u.val = 1 - z.toInteger ∧
        indexRealUnits K = 2 ∧
          u ∉ realUnits K ⊔ Units.torsion K ∧
            ∀ x : (𝓞 K)ˣ,
              Xor (x ∈ realUnits K ⊔ Units.torsion K)
                (x / u ∈ realUnits K ⊔ Units.torsion K) :=
  by intro _mixedConductorCMField; exact twoCosets z normal mixed


end NumberField
