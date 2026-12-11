/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AbelRuffini
import MathlibExt.FieldTheory.Galois.NotSolvableByRadicals
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Small Eisenstein shifts of a polynomial with prescribed simple real roots

## References

* J. S. Milne, *Fields and Galois Theory*, Example 4.17.
-/
namespace Polynomial
open Module Complex
open scoped BigOperators
noncomputable section
private abbrev base (R : Type*) [CommRing R] (m : ℕ) (S : Finset ℤ) : R[X] :=
  (X ^ 2 + C (m : R)) * ∏ a ∈ S, (X - C (a : R))

private lemma mapped {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (m : ℕ)
    (S : Finset ℤ) : (base R m S).map φ = base A m S := by
  simp [base, Polynomial.map_prod]

private lemma monBase {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) (S : Finset ℤ) :
    (base R m S).Monic := by
  apply Monic.mul (monic_X_pow_add_C (m : R) (by decide : 2 ≠ 0))
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

private lemma degBase {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) (S : Finset ℤ) :
    (base R m S).natDegree = 2 + S.card := by
  rw [base,
    (monic_X_pow_add_C (a := (m : R)) (by decide : 2 ≠ 0)).natDegree_mul
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)),
    natDegree_X_pow_add_C, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

private abbrev shift (m N : ℕ) (S : Finset ℤ) :=
  base ℚ m S - C (2 / (N : ℚ))

private lemma irShift (m N : ℕ) (S : Finset ℤ) (hm : Even m) (hn : Odd N)
    (se : S.Nonempty) (ha : ∀ a ∈ S, Even a) : Irreducible (shift m N S) := by
  let g := base ℤ m S; let f := C (N : ℤ) * g - C 2
  have nz : (N : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  have deg : f.natDegree = 2 + S.card := by
    rw [natDegree_sub_C, natDegree_C_mul nz, degBase]
  have lc : f.leadingCoeff = N := by
    dsimp only [f]
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_mul, leadingCoeff_C,
      (monBase m S).leadingCoeff, mul_one]
    rw [degree_C (by norm_num),
      degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr nz) (monBase m S).ne_zero),
      natDegree_C_mul nz, degBase]
    exact_mod_cast (by omega : 0 < 2 + S.card)
  have c0 : f.coeff 0 = (N : ℤ) * ((m : ℤ) * ∏ a ∈ S, -a) - 2 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [f, g, base, eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X,
      eval_prod]
    simp
  have d4 : (4 : ℤ) ∣ (m : ℤ) * ∏ a ∈ S, -a := by
    obtain ⟨a, h⟩ := se; obtain ⟨v, hv⟩ := hm; obtain ⟨k, hk⟩ := ha a h
    rw [← Finset.mul_prod_erase _ _ h, hv, Nat.cast_add]
    use -↑v * k * (∏ j ∈ S.erase a, -j)
    linear_combination -((v : ℤ) + v) * (∏ j ∈ S.erase a, -j) * hk
  have prim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr; intro v hv
    have D := (C_dvd_iff_dvd_coeff ..).mp hv
    have DN := D f.natDegree; rw [coeff_natDegree, lc] at DN
    have dz := D 0; rw [c0] at dz
    have dt : v ∣ (2 : ℤ) :=
      (dvd_sub (dvd_mul_of_dvd_left DN ((m : ℤ) * ∏ a ∈ S, -a)) dz) |> fun h => by
        simpa using h
    apply isUnit_of_dvd_one; obtain ⟨k, hk⟩ := hn
    have nd : (N : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    simpa [nd] using dvd_sub DN (dvd_mul_of_dvd_left dt (k : ℤ))
  have f2 : f.map (Int.castRingHom (ZMod 2)) = X ^ (2 + S.card) := by
    have om : (m : ZMod 2) = 0 := by
      obtain ⟨k, hk⟩ := hm; rw [hk, Nat.cast_add]
      exact_mod_cast (by decide : ∀ x : ZMod 2, x + x = 0) (k : ZMod 2)
    have on : (N : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hn; rw [hk]; push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    have oa (a : ℤ) (h : a ∈ S) : (a : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (even_iff_two_dvd.mp (ha a h))
    have pp : (∏ a ∈ S, (X - C (a : ZMod 2))) = X ^ S.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl; intro a h; rw [oa a h, C_0, sub_zero]
    rw [show f = C (N : ℤ) * base ℤ m S - C 2 from rfl, Polynomial.map_sub,
      Polynomial.map_mul, map_C, map_C, mapped]
    change C (N : ZMod 2) * base (ZMod 2) m S - C (2 : ZMod 2) = _
    rw [on, show (2 : ZMod 2) = 0 by
    decide, C_1, C_0, one_mul, sub_zero]
    dsimp only [base]; rw [om, C_0, add_zero, pp, pow_add]
  have ir : Irreducible f := by
    apply
      irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
        ((Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)) _ _ _ _ prim
    · rw [lc, Ideal.mem_span_singleton]; obtain ⟨k, hk⟩ := hn; omega
    · intro i hi; rw [Ideal.mem_span_singleton]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      change (Int.castRingHom (ZMod 2)) (f.coeff i) = 0
      rw [← coeff_map, f2, coeff_X_pow, ite_eq_right]; have := coe_lt_degree.mp hi; omega
    · apply natDegree_pos_iff_degree_pos.mp; omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, c0]
      have := dvd_mul_of_dvd_right d4 (N : ℤ); omega
  have q := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp ir
  have ne : (N : ℚ) ≠ 0 := by exact_mod_cast nz
  have eq : f.map (Int.castRingHom ℚ) = C (N : ℚ) * shift m N S := by
    rw [show f = C (N : ℤ) * g - C 2 from rfl, Polynomial.map_sub, Polynomial.map_mul,
      show g = base ℤ m S from rfl, mapped, map_C, map_C]
    change C (N : ℚ) * base ℚ m S - C 2 = C (N : ℚ) * (base ℚ m S - C (2 / (N : ℚ)))
    rw [mul_sub, ← C_mul]; congr 2; field_simp
  rw [eq] at q
  exact (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr ne).map C)).irreducible q

private def v (m : ℕ) (S : Finset ℤ) (b : ℤ) : ℤ :=
  (b ^ 2 + m) * ∏ k ∈ S, (b - k)

private lemma crosses (m : ℕ) (S : Finset ℤ) (hm : 0 < m) (ha : ∀ a ∈ S, Even a) {a : ℤ}
    (atS : a ∈ S) : v m S (a - 1) * v m S (a + 1) < 0 := by
  let T := S.erase a
  have pos : 0 < ∏ k ∈ T, (a - 1 - k) * (a + 1 - k) := by
    apply Finset.prod_pos; intro k hk; rcases Finset.mem_erase.mp hk with ⟨ne, ks⟩
    obtain ⟨i, hi⟩ := ha a atS; obtain ⟨j, hj⟩ := ha k ks
    rcases lt_or_gt_of_ne ne with h | h
    · apply mul_pos <;> omega
    · apply mul_pos_of_neg_of_neg <;> omega
  have A : 0 < (a - 1) ^ 2 + (m : ℤ) := by positivity
  have B : 0 < (a + 1) ^ 2 + (m : ℤ) := by positivity
  dsimp only [v]
  rw [← Finset.mul_prod_erase _ _ atS, ← Finset.mul_prod_erase S (fun k => a + 1 - k) atS]
  rw [Finset.prod_mul_distrib] at pos
  change 0 < (∏ k ∈ S.erase a, (a - 1 - k)) * (∏ k ∈ S.erase a, (a + 1 - k)) at pos
  convert neg_neg_of_pos (mul_pos (mul_pos A B) pos) using 1; ring

private lemma realLower (m N : ℕ) (S : Finset ℤ) (hm : 0 < m) (hn : 2 < N)
    (ha : ∀ a ∈ S, Even a) (fne : shift m N S ≠ 0) :
    S.card ≤ Fintype.card ((shift m N S).rootSet ℝ) := by
  classical
  let f := shift m N S; let g := fun x : ℝ => (aeval x) f
  have ev (b : ℤ) : g b = (v m S b : ℝ) - 2 / (N : ℝ) := by
    simp [g, f, shift, base, v, map_prod]
  have delta : 0 < 2 / (N : ℝ) ∧ 2 / (N : ℝ) < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hn)⟩
  have roots (a : S) :
    ∃ x : ℝ, x ∈ Set.Ioo ((a.val : ℝ) - 1) ((a.val : ℝ) + 1) ∧ g x = 0 := by
    let lo := a.val - 1; let hi := a.val + 1
    have pair := crosses m S hm ha a.prop; change v m S lo * v m S hi < 0 at pair
    have br : (g lo < 0 ∧ 0 < g hi) ∨ (g hi < 0 ∧ 0 < g lo) := by
      rw [ev, ev]; rcases mul_neg_iff.mp pair with h | h
      · right
        constructor <;>
          linarith [show (1 : ℝ) ≤ (v m S lo : ℝ) by exact_mod_cast h.1,
            show (v m S hi : ℝ) < 0 by exact_mod_cast h.2, delta.1, delta.2]
      · left
        constructor <;>
          linarith [show (1 : ℝ) ≤ (v m S hi : ℝ) by exact_mod_cast h.2,
            show (v m S lo : ℝ) < 0 by exact_mod_cast h.1, delta.1, delta.2]
    have l : (lo : ℝ) ≤ (hi : ℝ) := by dsimp [lo, hi]; push_cast; linarith
    have c : Continuous g := f.continuous_aeval
    have ex : ∃ x ∈ Set.Icc (lo : ℝ) (hi : ℝ), g x = 0 := by
      rcases br with h | h
      · exact intermediate_value_Icc l c.continuousOn ⟨h.1.le, h.2.le⟩
      · exact intermediate_value_Icc' l c.continuousOn ⟨h.1.le, h.2.le⟩
    obtain ⟨x, hx, e⟩ := ex
    have nl : x ≠ (lo : ℝ) := by rintro rfl; rcases br with b | b <;> linarith
    have nh : x ≠ (hi : ℝ) := by rintro rfl; rcases br with b | b <;> linarith
    use x; refine ⟨?_, e⟩
    simpa [lo, hi] using And.intro (lt_of_le_of_ne hx.1 nl.symm) (lt_of_le_of_ne hx.2 nh)
  choose w loc root using roots
  let e (a : S) : f.rootSet ℝ := ⟨w a, (mem_rootSet_of_ne fne).mpr (root a)⟩
  have inj : Function.Injective e := by
    intro a b eq; have H : w a = w b := congrArg Subtype.val eq
    obtain ⟨i, hi⟩ := ha _ a.prop; obtain ⟨j, hj⟩ := ha _ b.prop
    have A := loc a; have B := loc b; rw [H] at A; apply Subtype.ext
    by_contra n
    have sep : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by omega
    rcases sep with h | h
    · have nh : (a.val : ℝ) + 2 ≤ b.val := by exact_mod_cast h
      linarith [A.2, B.1]
    · have nh : (b.val : ℝ) + 2 ≤ a.val := by exact_mod_cast h
      linarith [B.2, A.1]
  simpa using Fintype.card_le_of_injective e inj

private lemma notSplitReal (m N : ℕ) (S : Finset ℤ) (hm : 0 < m) (hn : 2 < N) :
    ¬((shift m N S).map (algebraMap ℚ ℝ)).Splits := by
  intro sp; let g := (shift m N S).map (algebraMap ℚ ℝ)
  let a : ℂ := (Real.sqrt m : ℂ) * I
  have gg : g = base ℝ m S - C (2 / (N : ℝ)) := by
    rw [show g = (base ℚ m S - C (2 / (N : ℚ))).map _ from rfl, Polynomial.map_sub,
      mapped, map_C]
    simp only [map_div₀, map_ofNat, map_natCast]
  have mon : g.Monic := by
    rw [gg]; apply (monBase ..).sub_of_left
    exact
      (degree_C_le).trans_lt
        (by
          rw [degree_eq_natDegree (monBase m S).ne_zero, degBase]
          exact_mod_cast (by omega : 0 < 2 + S.card))
  have ev : (aeval a) g = -(2 / (N : ℂ)) := by
    have ss : a ^ 2 = -(m : ℂ) := by
      dsimp only [a]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring
    rw [gg]; simp [base, ss]
  have fact : g = (g.roots.map (fun r => X - C r)).prod := sp.eq_prod_roots_of_monic mon
  have norm : (2 / (N : ℝ)) = (g.roots.map (fun r : ℝ => ‖a - (r : ℂ)‖)).prod := by
    have H := congrArg (fun w : ℝ[X] => ‖aeval a w‖) fact
    have calcP (L : Multiset ℝ) :
      ‖aeval a (L.map (fun r => (X - C r : ℝ[X]))).prod‖ =
        (L.map (fun r : ℝ => ‖a - (r : ℂ)‖)).prod := by
      induction L using Multiset.induction_on with
      | empty => simp
      | cons b L ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, map_sub,
          aeval_X, aeval_C, Complex.coe_algebraMap, ih]
    rw [calcP] at H; simpa [ev] using H
  have bound : 1 ≤ (g.roots.map (fun r : ℝ => ‖a - (r : ℂ)‖)).prod :=
    Multiset.one_le_prod_map
      (fun r _ => by
        have A := Complex.abs_im_le_norm (a - (r : ℂ))
        have E : (a - (r : ℂ)).im = Real.sqrt m := by simp [a]
        rw [E, abs_of_nonneg (Real.sqrt_nonneg _)] at A
        exact le_trans (by exact (Real.one_le_sqrt.mpr (by exact_mod_cast hm))) A)
  rw [← norm] at bound
  exact
    (not_le_of_gt ((div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hn)))
      bound

/-- **Small odd-denominator shifts realize the full symmetric group in prime degree.**
Let $p\ge5$ be prime, $m$ a positive even integer, $n_1<\dots<n_{p-2}$ even integers and $N\ge3$
odd. Then $f=(X^2+m)(X-n_1)\cdots(X-n_{p-2})-2/N$ is irreducible over $\mathbb Q$ with exactly $p-2$
real roots, its Galois group acts on its roots as $S_p$, and none of its roots is expressible by
radicals.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Example 4.17 and Proposition 4.16, pp. 52–53. The uniform cutoff N ≥ 3 is derived here.
The nonsolvability uses the criterion for solvability by radicals in characteristic zero. -/
public theorem small_eisenstein_shifts_realize_prime_symmetric_groups (p m N : ℕ)
    (S : Finset ℤ) (hp : p.Prime) (hp5 : 5 ≤ p) (hs : S.card + 2 = p)
    (he : ∀ a ∈ S, Even a) (hm : 0 < m) (hme : Even m) (hn : 2 < N) (hno : Odd N) :
    let f : ℚ[X] := (X ^ 2 + C (m : ℚ)) * (∏ a ∈ S, (X - C (a : ℚ))) - C (2 / (N : ℚ))
    let _shiftSplits : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
    Irreducible f ∧
      Fintype.card (f.rootSet ℝ) = p - 2 ∧
        Function.Bijective (Gal.galActionHom f ℂ) ∧
          ∀ x : ℂ, aeval x f = 0 → x ∉ solvableByRad ℚ ℂ := by
  classical
  intro f; let _shiftSplits : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have ir : Irreducible f := irShift m N S hme hno (Finset.card_pos.mp (by omega)) he
  have d : f.natDegree = p := by rw [natDegree_sub_C, degBase]; omega
  have cr :=
    (card_rootSet_eq_natDegree ir.separable
          (IsAlgClosed.splits _ : (f.map (algebraMap ℚ ℂ)).Splits)).trans
      d
  have low := realLower m N S hm hn he ir.ne_zero
  change S.card ≤ Fintype.card (f.rootSet ℝ) at low
  have non := notSplitReal m N S hm hn
  have neq : Fintype.card (f.rootSet ℝ) ≠ p := by
    intro hr; apply non
    rw [splits_iff_card_roots, natDegree_map, d, ← hr]
    simp only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (ir.separable.map))]
  let c := Gal.galActionHom f ℂ (Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ))
  have count := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f
  simp only [Set.toFinset_card] at count
  change Fintype.card (f.rootSet ℂ) = Fintype.card (f.rootSet ℝ) + c.support.card at count
  have nc := Equiv.Perm.card_support_ne_one c
  have eq : Fintype.card (f.rootSet ℝ) = p - 2 := by omega
  have bij := Gal.galActionHom_bijective_of_prime_degree ir (d ▸ hp) (by omega)
  have e := Fintype.equivFinOfCardEq cr
  let iso := (MulEquiv.ofBijective _ bij).trans e.permCongrHom
  exact
    ⟨ir, eq, bij, fun x hx =>
      GaloisTheory.not_solvableByRad_of_gal_iso_perm hp5 ir iso hx⟩


end
end Polynomial
