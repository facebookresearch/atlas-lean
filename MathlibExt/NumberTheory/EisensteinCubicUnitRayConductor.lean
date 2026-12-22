/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.CubicResidueSymbol
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-!
# A cubic character of exact conductor the cube of the Eisenstein prime

## References

* J. S. Milne, *Class Field Theory*, VIII, Example 5.13.
-/
open NumberField Ideal MetaMathlibExt UniqueFactorizationMonoid
namespace IsPrimitiveRoot
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {z : K}
private abbrev O (K : Type*) [Field K] :=
  NumberField.RingOfIntegers K

private abbrev sp {R : Type*} [CommRing R] (a : R) :=
  Ideal.span ({ a } : Set R)

private abbrev exp3 (n : ℕ) :=
  (n - 1) / 3

private noncomputable abbrev symb (h : IsPrimitiveRoot z 3) (I : Ideal (O K)) :=
  h.toInteger ^ (exp3 (absNorm I))

omit [IsCyclotomicExtension { 3 } ℚ K] in
private lemma oneMod {p : Ideal (O K)} (h : IsPrimitiveRoot z 3) (hp : p.IsPrime)
    (nz : p ≠ ⊥) (cop : (absNorm p).Coprime 3) : absNorm p % 3 = 1 := by
  have pm := hp.isMaximal nz; let fld := Ideal.Quotient.field p
  let ft := Fintype.ofFinite (O K ⧸ p)
  have z3 := omegaQuotient_isPrimitiveRoot h p hp nz cop
  have eq :=
    FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk p h.toInteger)
      (z3.ne_zero (by decide))
  have dv := (z3.pow_eq_one_iff_dvd _).mp eq
  have ca : Fintype.card (O K ⧸ p) = absNorm p := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  rw [ca] at dv; have pos := Fintype.card_pos (α := O K ⧸ p); rw [ca] at pos; omega

private lemma primeValue (h : IsPrimitiveRoot z 3) {p : Ideal (O K)} (hp : p.IsPrime)
    (nz : p ≠ ⊥) (cop : (absNorm p).Coprime 3) :
    primeIdealCubicSymbolFactorRaw h p h.toInteger = symb h p := by
  have u := (h.toInteger_isPrimitiveRoot.isUnit (by decide : 3 ≠ 0))
  have nm : h.toInteger ∉ p := fun v => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ v u)
  simp only [primeIdealCubicSymbolFactorRaw, dite_eq_left hp, dite_eq_left nz,
    dite_eq_left cop, dite_eq_right nm]
  symm; apply primeIdealValidCubicSymbol_unique
  · have eq := pow_mod_orderOf h.toInteger (exp3 (absNorm p))
    rw [← h.toInteger_isPrimitiveRoot.eq_orderOf] at eq; dsimp [symb]; rw [← eq]
    have lt := Nat.mod_lt (exp3 (absNorm p)) (by decide : 0 < 3)
    interval_cases e : exp3 (absNorm p) % 3 <;> simp [omega]
  · exact map_pow ..

private lemma prodValue (h : IsPrimitiveRoot z 3) (l : Multiset (Ideal (O K)))
    (valid : ∀ p ∈ l, p.IsPrime ∧ p ≠ ⊥ ∧ (absNorm p).Coprime 3) :
    (l.map (fun p => primeIdealCubicSymbolFactorRaw h p h.toInteger)).prod =
        symb h l.prod ∧
      absNorm l.prod % 3 = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp [symb, exp3]
  | cons p l ih =>
    obtain ⟨pe, nz, cp⟩ := valid _ (Multiset.mem_cons_self ..)
    obtain ⟨vals, cl⟩ := ih (fun t ht => valid _ (Multiset.mem_cons_of_mem ht))
    have c := oneMod h pe nz cp
    simp only [Multiset.map_cons, Multiset.prod_cons, primeValue h pe nz cp, vals, symb,
      map_mul]
    let a := exp3 (absNorm p); let b := exp3 (absNorm l.prod)
    have ap : absNorm p = 3 * a + 1 := by dsimp [a, exp3]; omega
    have bp : absNorm l.prod = 3 * b + 1 := by dsimp [b, exp3]; omega
    rw [ap, bp]
    have eq : (3 * a + 1) * (3 * b + 1) = 3 * (a + b + 3 * (a * b)) + 1 := by ring
    rw [eq]; constructor
    · simp only [exp3, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 3),
        pow_add, pow_mul, h.toInteger_cube_eq_one, one_pow, mul_one]
    · omega

private lemma factorValue (h : IsPrimitiveRoot z 3) {I : Ideal (O K)} (nz : I ≠ ⊥)
    (cop : (absNorm I).Coprime 3) :
    ((normalizedFactors I).map
            (fun p => primeIdealCubicSymbolFactorRaw h p h.toInteger)).prod =
        symb h I ∧
      absNorm I % 3 = 1 := by
  have eq : (normalizedFactors I).prod = I :=
    associated_iff_eq.mp (prod_normalizedFactors nz)
  have val : ∀ p ∈ normalizedFactors I, p.IsPrime ∧ p ≠ ⊥ ∧ (absNorm p).Coprime 3 := by
    intro p hp; have irr := irreducible_of_normalized_factor p hp
    have dv := dvd_of_mem_normalizedFactors hp
    exact
      ⟨Ideal.isPrime_of_prime irr.prime, irr.ne_zero,
        cop.coprime_dvd_left (map_dvd absNorm dv)⟩
  simpa only [eq] using prodValue h _ val

private lemma multValue (h : IsPrimitiveRoot z 3) {I J : Ideal (O K)} (hi : I ≠ ⊥)
    (hj : J ≠ ⊥) (ci : (absNorm I).Coprime 3) (cj : (absNorm J).Coprime 3) :
    symb h (I * J) = symb h I * symb h J := by
  rw [← (factorValue h (mul_ne_zero hi hj) (by rw [map_mul]; exact ci.mul_left cj)).1, ←
    (factorValue h hi ci).1, ← (factorValue h hj cj).1, normalizedFactors_mul hi hj,
    Multiset.map_add, Multiset.prod_add]

private lemma basisTwo (h : IsPrimitiveRoot z 3) :
    ∃ b : Module.Basis (Fin 2) ℤ (O K), b 0 = 1 ∧ b 1 = h.toInteger := by
  have d : h.integralPowerBasis.dim = 2 := h.integralPowerBasis_dim.trans (by decide)
  let e := finCongr d
  refine ⟨h.integralPowerBasis.basis.reindex e, ?_, ?_⟩ <;>
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
        h.integralPowerBasis_gen] <;>
    first
    | exact pow_zero _
    | exact pow_one _

private lemma coordinates (h : IsPrimitiveRoot z 3) (a : O K) :
    ∃ x y : ℤ, a = x + y * h.toInteger := by
  obtain ⟨b, c, d⟩ := basisTwo h
  refine ⟨b.repr a 0, b.repr a 1, ?_⟩; have e := b.sum_repr a
  rw [Fin.sum_univ_two, c, d, zsmul_eq_mul, zsmul_eq_mul, mul_one] at e; exact e.symm

private lemma normFormula (h : IsPrimitiveRoot z 3) (x y : ℤ) :
    Algebra.norm ℤ ((x : O K) + y * h.toInteger) = x ^ 2 - x * y + y ^ 2 := by
  classical
  obtain ⟨b, c, d⟩ := basisTwo h
  have w : h.toInteger ^ 2 = -h.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq h
  have v (m n : ℤ) :
    b.repr ((m : O K) + n * h.toInteger) = Finsupp.single 0 m + Finsupp.single 1 n := by
    rw [show (m : O K) + n * h.toInteger = m • b 0 + n • b 1 by
        rw [c, d, zsmul_eq_mul, zsmul_eq_mul, mul_one],
      map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
    ext i; fin_cases i <;> simp
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, c, d, mul_one]
  have fw :
    ((x : O K) + y * h.toInteger) * h.toInteger =
      ((-y : ℤ) : O K) + (x - y : ℤ) * h.toInteger :=
    by push_cast; linear_combination (y : O K) * w
  rw [fw, v, v]; simp; ring

private lemma primaryNorm (h : IsPrimitiveRoot z 3) (m n : ℤ) :
    (absNorm (sp ((1 : O K) + 3 * ((m : O K) + n * h.toInteger))) : ℤ) =
      1 + 3 * (2 * m - n) + 9 * (m ^ 2 - m * n + n ^ 2) := by
  have eq := normFormula h (1 + 3 * m) (3 * n); push_cast at eq
  rw [show
      (1 : O K) + 3 * ((m : O K) + n * h.toInteger) = 1 + 3 * m + (3 * n) * h.toInteger by
      ring,
    absNorm_span_singleton, eq, Int.natCast_natAbs, abs_of_nonneg]
  · ring
  · nlinarith [sq_nonneg ((1 + 3 * m) - (3 * n)), sq_nonneg (1 + 3 * m),
      sq_nonneg (3 * n)]

private lemma primary (h : IsPrimitiveRoot z 3) (m n : ℤ) (a : O K)
    (ha :
      a = 1 + 3 * ((m : O K) + n * h.toInteger) ∨
        a = -(1 + 3 * ((m : O K) + n * h.toInteger))) :
    ∃ v : IsCubicResidueDenominator a,
      cubicResidueSymbol h h.toInteger a v = h.toInteger ^ ((-m - n) % 3).toNat := by
  let N := absNorm (sp a)
  have eq : (N : ℤ) = 1 + 3 * (2 * m - n) + 9 * (m ^ 2 - m * n + n ^ 2) := by
    rcases ha with rfl | rfl
    · exact primaryNorm h m n
    · simpa only [N, sp, Ideal.span_singleton_neg] using primaryNorm h m n
  have rem : N % 3 = 1 := by omega
  have cp : N.Coprime 3 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have nz : a ≠ 0 := fun e =>
    by
    have H : N = 0 := by simp [N, e]
    omega
  let v : IsCubicResidueDenominator a := ⟨nz, cp⟩; refine ⟨v, ?_⟩
  unfold cubicResidueSymbol cubicResidueSymbolRaw
  rw [ite_eq_right nz, (factorValue h (by simpa [sp] using nz : sp a ≠ ⊥) cp).1]
  change h.toInteger ^ (exp3 N) = _
  rw [← pow_mod_orderOf h.toInteger (exp3 N), ← h.toInteger_isPrimitiveRoot.eq_orderOf]
  congr 1; dsimp only [exp3]; omega

private lemma splits (h : IsPrimitiveRoot z 3) (L : Type*) [Field L] [NumberField L]
    [Algebra K L] [IsCyclotomicExtension { 9 } ℚ L] (p : ℕ) [Fact p.Prime] (pn : p ≠ 3)
    (P : Ideal (O K)) (Q : Ideal (O L)) [P.IsMaximal] [Q.IsMaximal]
    [P.LiesOver (sp (p : ℤ))] [Q.LiesOver P] :
    Q.ramificationIdx (O K) = 1 ∧ (symb h P = 1 ↔ Q.inertiaDeg (O K) = 1) := by
  have hf := (Fact.out : Nat.Prime p)
  have nd : ¬p ∣ 3 := fun hd =>
    pn (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hf.ne_one)
  have nd' : ¬p ∣ 9 := fun hd => nd (hf.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd))
  let pm := Int.ideal_span_isMaximal_of_prime p
  have towerOver : Q.LiesOver (sp (p : ℤ)) := Ideal.LiesOver.trans Q P _
  have fk := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 3) p K P nd
  have fl := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 9) p L Q nd'
  have rl := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 9) p L Q nd'
  have rt := Ideal.ramificationIdx_tower (R := ℤ) P Q
  have ft := Ideal.inertiaDeg_tower (R := ℤ) P Q; rw [fl, fk] at ft; rw [rl] at rt
  refine
    ⟨Nat.eq_one_of_dvd_one
        (rt ▸ (dvd_mul_left (Q.ramificationIdx (O K)) (P.ramificationIdx ℤ))),
      ?_⟩
  have ab : absNorm P = p ^ (orderOf (p : ZMod 3)) := by
    rw [← fk]
    simpa only [Int.natAbs_natCast] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P).symm
  have cp : (absNorm P).Coprime 3 := by
    rw [ab]
    exact (hf.coprime_iff_not_dvd.mpr nd).pow_left _
  have pb : P ≠ ⊥ := by
    intro u; have e := ab; rw [u, Ideal.absNorm_bot] at e
    exact (pow_ne_zero _ hf.ne_zero) e.symm
  have rem := oneMod h inferInstance pb cp
  rw [symb, h.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd]
  have dd : 3 ∣ exp3 (absNorm P) ↔ absNorm P % 9 = 1 := by dsimp [exp3]; omega
  have cr :
    p ^ (orderOf (p : ZMod 3)) % 9 = 1 ↔ orderOf (p : ZMod 9) ∣ orderOf (p : ZMod 3) := by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod 9),
      ZMod.natCast_eq_natCast_iff]
    rfl
  rw [dd, ab, cr, ft]
  have pos : 0 < orderOf (p : ZMod 3) := by
    rw [show
        (p : ZMod 3) =
          ((ZMod.unitOfCoprime p (hf.coprime_iff_not_dvd.mpr nd)) : (ZMod 3)ˣ)
        from rfl,
      orderOf_units]
    apply orderOf_pos
  have qpos : 0 < Q.inertiaDeg (O K) := Ideal.inertiaDeg_pos ..; constructor
  · intro dvd; have bd := Nat.le_of_dvd pos dvd; nlinarith
  · intro eq; rw [eq, mul_one]

/-- **The cubic symbol of an Eisenstein unit and its exact conductor.**
Let $\omega$ be a primitive cube root of unity and $\lambda=1-\omega$. For primary
$a=\pm(1+3(m+n\omega))$, $\left(\frac{\omega}{a}\right)_3=\omega^{-m-n}$. On ideals $I$ prime to $3$
the character is $\chi(I)=\omega^{(NI-1)/3}$. Its conductor is exactly $\lambda^3$: the principal
ideal generated by four already detects failure at the square. The character is trivial on an
unramified prime precisely when it splits completely after adjoining a primitive ninth root.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
VIII, Example 5.13, p. 249, gives the first supplementary law. The exact conductor and the splitting
criterion are derived here.
-/
public theorem eisenstein_cubic_unit_symbol_exact_ray_conductor
    (h : IsPrimitiveRoot z 3) :
    let w := h.toInteger
    let ell := 1 - w
    let χ (I : Ideal (𝓞 K)) := w ^ ((absNorm I - 1) / 3)
    (∀ (a : 𝓞 K) (v : IsCubicResidueDenominator a),
      cubicResidueSymbol h w a v = χ (Ideal.span {a})) ∧
    (∀ I J : Ideal (𝓞 K),
        I ≠ ⊥ →
          J ≠ ⊥ → (absNorm I).Coprime 3 → (absNorm J).Coprime 3 → χ (I * J) = χ I * χ J) ∧
      (∀ (m n : ℤ) (a : 𝓞 K),
          a = 1 + 3 * ((m : 𝓞 K) + n * w) ∨ a = -(1 + 3 * ((m : 𝓞 K) + n * w)) →
            ∃ v : IsCubicResidueDenominator a,
              cubicResidueSymbol h w a v = w ^ ((-m - n) % 3).toNat) ∧
        (∀ a : 𝓞 K, ell ^ 3 ∣ a - 1 → χ (Ideal.span { a }) = 1) ∧
          (ell ^ 2 ∣ (4 : 𝓞 K) - 1 ∧ χ (Ideal.span {(4 : 𝓞 K)}) ≠ 1) ∧
            ∀ (L : Type*) [Field L] [NumberField L] [Algebra K L]
              [IsCyclotomicExtension { 9 } ℚ L] (p : ℕ) [Fact p.Prime],
              p ≠ 3 →
                ∀ (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [P.IsMaximal] [Q.IsMaximal]
                  [P.LiesOver (Ideal.span {(p : ℤ)})] [Q.LiesOver P],
                  Q.ramificationIdx (𝓞 K) = 1 ∧ (χ P = 1 ↔ Q.inertiaDeg (𝓞 K) = 1) := by
  intro w l χ; have rel : w ^ 2 = -w - 1 := IsCyclotomicExtension.Rat.Three.eta_sq h
  refine ⟨?_, fun _ _ => multValue h, primary h, ?_, ?_, splits h⟩
  · intro a v
    unfold cubicResidueSymbol cubicResidueSymbolRaw
    rw [ite_eq_right v.1]
    exact (factorValue h (by simpa [sp] using v.1 : sp a ≠ ⊥) v.2).1
  · rintro a ⟨t, ht⟩; obtain ⟨c, d, rfl⟩ := coordinates h t
    have eq : a = 1 + 3 * (((-c + 2 * d : ℤ) : 𝓞 K) + (-2 * c + d : ℤ) * w) := by
      dsimp [l] at ht; push_cast
      linear_combination ht + ((4 - w) * ((c : 𝓞 K) + d * w) - 6 * d) * rel
    have N := primaryNorm h (-c + 2 * d) (-2 * c + d); rw [← eq] at N
    change h.toInteger ^ (exp3 (absNorm (sp a))) = 1
    apply h.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd _ |>.mpr; dsimp [exp3]
    ring_nf at N; omega
  · constructor
    · refine ⟨-w ^ 2, ?_⟩; dsimp [l]
      linear_combination (norm := ring) (w ^ 2 - 3 * w + 3) * rel
    · have eq : (4 : O K) = 1 + 3 * ((1 : ℤ) + (0 : ℤ) * w) := by norm_num
      have N := primaryNorm h 1 0; rw [← eq] at N
      norm_num only [Int.reducePow, Int.reduceMul, Int.reduceSub, Int.reduceAdd] at N
      change h.toInteger ^ (exp3 (absNorm (sp (4 : O K)))) ≠ 1; intro he
      have dd := (h.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd _).mp he
      dsimp [exp3] at dd; omega


end IsPrimitiveRoot
