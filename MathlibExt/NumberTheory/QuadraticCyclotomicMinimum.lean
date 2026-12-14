/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# The least cyclotomic overfield of a quadratic field

Quadratic Gauss sums supply square roots of signed odd primes, and the fourth and eighth
roots of unity supply the remaining signs and the factor two. For minimality we compare
the discriminant in a tower with the cyclotomic discriminant, retaining the denominator
at two. The latter is necessary to detect levels four and eight.

## References

* Brian Conrad, Math 248A, *Quadratic characters associated to quadratic fields*,
  Lemma 1.1 and Theorem 3.4, pp. 1 and 4–6,
  <https://math.stanford.edu/~conrad/248APage/handouts/quadchar.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField IntermediateField Module Nat ZMod Polynomial
open scoped IntermediateField

private noncomputable abbrev cyc (n : ℕ) := ℚ⟮Complex.exp (2*Real.pi*Complex.I/n)⟯
private instance qcmInst1 (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (cyc n) :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ

private def Root (E : IntermediateField ℚ ℂ) (d : ℤ) := ∃ x : E, x^2=d
private lemma up {E F : IntermediateField ℚ ℂ} {d : ℤ} (h : E ≤ F) (r : Root E d) : Root F d := by
  obtain ⟨x,e⟩ := r; exact ⟨inclusion h x,by rw [← map_pow,e,map_intCast]⟩
private lemma mulRoot {E : IntermediateField ℚ ℂ} {d t : ℤ} (h : Root E d) (g : Root E t) :
    Root E (d*t) := by
  obtain ⟨x,h⟩ := h; obtain ⟨y,g⟩ := g; exact ⟨x*y,by rw [mul_pow,h,g,Int.cast_mul]⟩
private lemma inc {n m : ℕ} [NeZero n] [NeZero m] (h : n ∣ m) : cyc n ≤ cyc m :=
  isCyclotomicExtension_le_of_dvd ℚ ℂ n m (cyc n) (cyc m) h
private lemma minus : Root (cyc 4) (-1) := by
  let z := IsCyclotomicExtension.zeta 4 ℚ (cyc 4)
  have h := IsCyclotomicExtension.zeta_spec 4 ℚ (cyc 4)
  exact ⟨z,by simpa using (h.pow (a := 2) (b := 2) (by decide) (by decide)).eq_neg_one_of_two_right⟩
private lemma two : Root (cyc 8) 2 := by
  let z := IsCyclotomicExtension.zeta 8 ℚ (cyc 8)
  have hz := IsCyclotomicExtension.zeta_spec 8 ℚ (cyc 8)
  have e : z^4= -1 := (hz.pow (a := 4) (b := 2) (by decide) (by decide)).eq_neg_one_of_two_right
  have nz : z≠0 := hz.ne_zero (by decide : 8≠0)
  exact ⟨z+z⁻¹,by push_cast; field_simp [nz]; linear_combination e⟩
private lemma gauss (p : ℕ) (hp : p.Prime) (odd : Odd p) : Root (cyc p) (χ₄ p*p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩; let : NeZero p := ⟨hp.ne_zero⟩
  let z := IsCyclotomicExtension.zeta p ℚ (cyc p)
  have h := IsCyclotomicExtension.zeta_spec p ℚ (cyc p)
  let ψ := AddChar.zmodChar p h.pow_eq_one
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom (cyc p))
  have ne : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; have h := Nat.odd_iff.mp odd; omega
  refine ⟨gaussSum χ ψ,?_⟩
  rw [gaussSum_sq ((MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := cyc p))).mpr
    (quadraticChar_ne_one ne)) ((quadraticChar_isQuadratic (ZMod p)).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p h)]
  simp [quadraticChar_neg_one ne]

private lemma oddRoot (n : ℕ) : Odd n → Root (cyc n) (χ₄ n*n) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => intro _; exact ⟨1,by norm_num [χ₄]⟩
  | prime q h => exact gauss q h
  | mul a b ha hb =>
    intro odd; obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    let : NeZero a := ⟨by rintro rfl; simp at oa⟩; let : NeZero b := ⟨by rintro rfl; simp at ob⟩
    have H := mulRoot (up (inc (dvd_mul_right a b)) (ha oa)) (up (inc (dvd_mul_left b a)) (hb ob))
    convert H using 1; push_cast; rw [map_mul]; ring

private lemma unsigned (n N : ℕ) [NeZero N] (hn : n ∣ N) (h4 : 4 ∣ N) (h8 : 2 ∣ n → 8 ∣ N) :
    Root (cyc N) n := by
  have neg := up (inc h4) minus
  induction n using Nat.recOnMul with
  | zero => exact ⟨0,by simp⟩
  | one => exact ⟨1,by simp⟩
  | prime q h =>
    rcases h.eq_two_or_odd' with rfl|odd
    · exact up (inc (h8 dvd_rfl)) two
    let : NeZero q := ⟨h.ne_zero⟩
    have r := up (inc hn) (gauss q h odd)
    rw [χ₄_nat_eq_if_mod_four,ite_eq_right_iff.mpr (fun h ↦ by
      have := Nat.odd_iff.mp odd; omega)] at r
    split at r <;> simp only [one_mul,neg_one_mul] at r
    · exact r
    · simpa using mulRoot neg r
  | mul a b ha hb =>
    have da := (dvd_mul_right a b).trans hn; have db := (dvd_mul_left b a).trans hn
    exact_mod_cast mulRoot (ha da (fun d ↦ h8 (d.trans (dvd_mul_right a b))))
      (hb db (fun d ↦ h8 (d.trans (dvd_mul_left b a))))

private lemma rootDiscr (d : ℤ) (hsq : Squarefree d) :
    let N := (if d%4=1 then d else 4*d).natAbs
    Root (cyc N) d := by
  intro N
  by_cases h : d%4=1
  · change Root (cyc (if d%4=1 then d else 4*d).natAbs) d; simp only [h,ite_true]
    have odd : Odd d.natAbs := by rw [Nat.odd_iff]; rcases Int.natAbs_eq d with e|e <;> omega
    have H := oddRoot d.natAbs odd
    have e : χ₄ d.natAbs * d.natAbs = d := by
      rw [χ₄_nat_eq_if_mod_four]; rcases Int.natAbs_eq d with eq|eq <;> split_ifs <;> omega
    rwa [e] at H
  · have eq : N=4*d.natAbs := by
      dsimp only [N]; simp only [h,ite_false,Int.natAbs_mul]; rfl
    let : NeZero N := ⟨by
      rw [eq]; exact mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hsq.ne_zero)⟩
    have four : 4∣N := eq ▸ dvd_mul_right ..
    have u := unsigned d.natAbs N (eq ▸ dvd_mul_left ..) four (by
      rintro ⟨b,hb⟩; rw [eq,hb]; exact ⟨b,by ring⟩)
    rcases Int.natAbs_eq d with e|e
    · rwa [← e] at u
    · convert mulRoot (up (inc four) minus) u using 1; simpa only [neg_one_mul] using e

private lemma conductor_dvd {D : ℤ} (hsq : Squarefree D) {m e : ℕ} (hm : m ≠ 0) (ep : 0 < e)
    (degEq : m.totient = 2 * e) (N : ℕ) (eq : N = if D % 4 = 1 then D.natAbs else 4 * D.natAbs)
    (bound : N ^ e ∣ m ^ m.totient / ∏ q ∈ m.primeFactors, q ^ (m.totient / (q - 1))) : N ∣ m := by
  classical
  let den := ∏ q ∈ m.primeFactors, q^(m.totient/(q-1))
  have divides := Nat.prod_primeFactors_pow_totient_ediv_dvd m
  have all : N^e*den ∣ m^m.totient := by
    rw [← Nat.div_mul_cancel divides]; exact Nat.mul_dvd_mul bound (dvd_refl den)
  have nz : D.natAbs≠0 := Int.natAbs_ne_zero.mpr hsq.ne_zero
  have nn : N≠0 := by rw [eq]; split_ifs <;> positivity
  have powdvd : N ∣ m^m.totient := (dvd_pow_self _ ep.ne').trans ((dvd_mul_right _ _).trans all)
  have small := (Nat.squarefree_iff_factorization_le_one nz).mp ((Int.squarefree_natAbs).mpr hsq)
  apply (Nat.factorization_le_iff_dvd nn hm).mp; intro p
  by_cases dp : p ∣ N
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd dp]; exact Nat.zero_le _
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have pm := hp.dvd_of_dvd_pow (dp.trans powdvd)
  have pos := hp.factorization_pos_of_dvd hm pm
  by_cases two : p=2
  · subst p; have fac : N.factorization 2 ≤ 3 := by
      rw [eq]; split_ifs
      · exact (small 2).trans (by decide)
      · rw [Nat.factorization_mul (by decide) nz,Finsupp.add_apply]; have := small 2
        have four : (4:ℕ).factorization 2=2 := by
          rw [show 4=2^2 by decide, Nat.prime_two.factorization_pow]; simp
        rw [four]; omega
    have d2 : 2^m.totient ∣ den := by
      simpa using Finset.dvd_prod_of_mem (fun q ↦ q^(m.totient/(q-1)))
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,pm,hm⟩)
    have a := Nat.mul_dvd_mul (dvd_refl (N^e)) d2 |>.trans all
    have z := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ (by decide : 2≠0))) (pow_ne_zero _ hm)).mpr a 2
    rw [Nat.factorization_mul (pow_ne_zero _ nn) (pow_ne_zero _ (by decide)),Finsupp.add_apply] at z
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.prime_two.factorization_self,
      mul_one,degEq] at z
    by_contra! bad; interval_cases N.factorization 2 <;> nlinarith
  · rw [eq]; split_ifs
    · exact (small p).trans pos
    · have np : ¬p ∣ 4 := by
        intro h; have h2 := hp.dvd_of_dvd_pow (n := 2) (show p ∣ 2^2 from h)
        exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      rw [Nat.factorization_mul (by decide) nz,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd np,zero_add]
      exact (small p).trans pos

/-- **The cyclotomic field at the absolute discriminant is the least containing a quadratic field.**
Inside the complex numbers, a quadratic field of signed discriminant $D$ is contained in
$\mathbb Q(\zeta_{|D|})$. Every cyclotomic field containing that quadratic field contains
$\mathbb Q(\zeta_{|D|})$ as a subfield, including when the discriminant is even.

Source: Brian Conrad, Math 248A, *Quadratic characters associated to quadratic fields*,
Lemma 1.1 and Theorem 3.4, pp. 1 and 4–6,
<https://math.stanford.edu/~conrad/248APage/handouts/quadchar.pdf>. The discriminant-tower
proof of minimality is derived here. -/
public theorem quadratic_cyclotomic_minimum (K : IntermediateField ℚ ℂ) [NumberField K]
    (hK : finrank ℚ K = 2) :
    let C (n : ℕ) := ℚ⟮Complex.exp (2*Real.pi*Complex.I/n)⟯
    K ≤ C (NumberField.discr K).natAbs ∧
      ∀ m : ℕ, 0 < m → K ≤ C m → C (NumberField.discr K).natAbs ≤ C m := by
  classical
  intro C
  obtain ⟨θ,d,hθ,hsq,notone⟩ := NumberField.exists_sq_eq_squarefree hK
  have disc := NumberField.discr_eq_of_sq_eq hK hθ hsq notone
  let N := (NumberField.discr K).natAbs
  let : NeZero N := ⟨Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩
  have formula : N=if d%4=1 then d.natAbs else 4*d.natAbs := by
    dsimp [N]; rw [disc]; split_ifs <;>
      simp_all only [Int.natAbs_mul,show (4:ℤ).natAbs=4 by decide]
  have nonrat : (θ:ℂ) ∉ (⊥ : IntermediateField ℚ ℂ) := by
    rintro ⟨r,hr⟩; change (r:ℂ)=(θ:ℂ) at hr
    have E : (r:ℂ)^2=(d:ℂ) := by rw [hr]; exact congrArg Subtype.val hθ
    have sq : IsSquare (d:ℚ) := ⟨r,by exact_mod_cast (show (d:ℂ)=(r:ℂ)*(r:ℂ) by rw [← sq,E])⟩
    exact notone (Int.eq_of_squarefree_of_isSquare_mul hsq squarefree_one (by
      simpa using Rat.isSquare_intCast_iff.mp sq))
  have gen : ℚ⟮(θ:ℂ)⟯=K := by
    have sub := adjoin_simple_le_iff.mpr θ.prop
    apply IntermediateField.eq_of_le_of_finrank_le sub
    rw [hK]; by_contra! small
    let := FiniteDimensional.of_injective (inclusion sub).toLinearMap (inclusion sub).injective
    have pos := finrank_pos (R := ℚ) (M := ℚ⟮(θ:ℂ)⟯)
    have one := IntermediateField.finrank_eq_one_iff.mp (show finrank ℚ ℚ⟮(θ:ℂ)⟯=1 by omega)
    exact nonrat (one ▸ mem_adjoin_simple_self ℚ (θ:ℂ))
  have rootN : Root (cyc N) d := by dsimp only [N]; rw [disc]; exact rootDiscr d hsq
  obtain ⟨r,hr⟩ := rootN
  have eq : (θ:ℂ)^2=(r:ℂ)^2 := by
    exact (congrArg Subtype.val hθ).trans (congrArg Subtype.val hr).symm
  refine ⟨?_,fun m hm incl ↦ ?_⟩
  · change K ≤ cyc N; rw [← gen]; apply adjoin_simple_le_iff.mpr
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with h|h
    · exact h ▸ r.prop
    · exact h ▸ (cyc N).neg_mem r.prop
  · let L := cyc m; let : NeZero m := ⟨hm.ne'⟩
    let : NumberField L := IsCyclotomicExtension.numberField {m} ℚ L
    let : Algebra K L := (inclusion incl).toRingHom.toAlgebra
    let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let e := finrank K L; have ep : 0<e := finrank_pos
    have phi : m.totient=2*e := by
      rw [← IsCyclotomicExtension.finrank (K := ℚ) (n := m) L (cyclotomic.irreducible_rat hm),
        ← finrank_mul_finrank ℚ K L,hK]
    have bound : N^e ∣ (NumberField.discr L).natAbs := by
      rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
      exact dvd_mul_left ..
    rw [IsCyclotomicExtension.Rat.natAbs_discr m L] at bound
    exact inc (conductor_dvd hsq hm.ne' ep phi N formula bound)

end MathlibExt.NumberTheory
