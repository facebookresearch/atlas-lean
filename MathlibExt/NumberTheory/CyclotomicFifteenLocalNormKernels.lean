/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Completion.FinitePlacesOverNormTrace
public import MathlibExt.NumberTheory.NumberField.Completion.FiniteLiesOverLocalDegree
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Norms in the ramified completions of the fifteenth cyclotomic field

## References

* J. S. Milne, *Class Field Theory*, VII, Example 8.2.
-/
open NumberField Ideal Polynomial IsDedekindDomain IntermediateField IsCyclotomicExtension
open scoped NumberField.LiesOver IntermediateField Pointwise
namespace Padic
private noncomputable abbrev K :=
  CyclotomicField 15 ℚ

local instance fifteenCyclotomicFull :
    IsCyclotomicExtension { 15 } ℚ (CyclotomicField 15 ℚ) :=
  CyclotomicField.isCyclotomicExtension 15 ℚ

private abbrev qid (p : ℕ) :=
  Ideal.span {(p : ℤ)}

private lemma orderPQ {p m : ℕ} (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) :
    orderOf (p : ZMod m) = m - 1 := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro ℓ hp hd
    have eq : ℓ = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 from hd)) |>.resolve_left
        hp.ne_one
    subst ℓ; decide +kernel
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro ℓ hp hd
    have eq := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one; subst ℓ
    decide +kernel

private lemma ef {p m : ℕ} [Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (qid p)] :
    P.ramificationIdx ℤ = p - 1 ∧ P.inertiaDeg ℤ = m - 1 := by
  have mul : 15 = p ^ (0 + 1) * m := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have cop : ¬p ∣ m := by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ord := orderPQ pair
  exact
    ⟨by
      simpa only [pow_zero, one_mul] using
        IsCyclotomicExtension.Rat.ramificationIdx_eq 15 K P mul cop,
      (IsCyclotomicExtension.Rat.inertiaDeg_eq 15 K P mul cop).trans ord⟩

private noncomputable abbrev place (p : ℕ) [h : Fact p.Prime] : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, h.out⟩

private noncomputable abbrev baseE (p : ℕ) [h : Fact p.Prime] :=
  Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, h.out⟩ : Nat.Primes)

local instance fifteenCompletionLies {p : ℕ} [Fact p.Prime] (w : (place p).placesOver K) :
    w.val.asIdeal.LiesOver (place p).asIdeal :=
  w.prop

private lemma vLies (p : ℕ) [Fact p.Prime] : (place p).asIdeal.LiesOver (qid p) := by
  constructor; change (qid p) = (place p).asIdeal.comap (algebraMap ℤ (𝓞 ℚ))
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h : (place p).asIdeal = (qid p).map e.symm := rfl; rw [h, Ideal.map_symm]
  change qid p = (qid p).comap (e.toRingHom.comp (algebraMap ℤ (𝓞 ℚ)))
  have he : e.toRingHom.comp (algebraMap ℤ (𝓞 ℚ)) = RingHom.id ℤ := Subsingleton.elim _ _
  rw [he, Ideal.comap_id]

private lemma localEF {p m : ℕ} [Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (w : (place p).placesOver K) :
    w.val.asIdeal.ramificationIdx (𝓞 ℚ) = p - 1 ∧
      w.val.asIdeal.inertiaDeg (𝓞 ℚ) = m - 1 := by
  let v := place p; have le := w.prop; have vp := vLies p
  have lp : w.val.asIdeal.LiesOver (qid p) := Ideal.LiesOver.trans _ v.asIdeal _
  have e := ef pair w.val.asIdeal
  have qm := Int.ideal_span_isMaximal_of_prime p; let G := Gal(ℚ/ℚ)
  have gr := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 ℚ) ℚ ℚ
  have qf := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (qid p) (𝓞 ℚ) G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (qid p) v.asIdeal G,
    Ideal.inertiaDegIn_eq_inertiaDeg (qid p) v.asIdeal G, IsGalois.card_aut_eq_finrank,
    Module.finrank_self] at qf
  have qq :=
    Nat.eq_one_of_dvd_one
      (qf ▸ dvd_mul_left (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) _)
  have qr := Nat.eq_one_of_dvd_one (qq ▸ dvd_mul_right (v.asIdeal.ramificationIdx ℤ) _)
  have qi := Nat.eq_one_of_dvd_one (qq ▸ dvd_mul_left (v.asIdeal.inertiaDeg ℤ) _)
  simpa only [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal w.val.asIdeal,
    Ideal.inertiaDeg_tower (R := ℤ) v.asIdeal w.val.asIdeal, qr, qi, one_mul] using e

private lemma uniquePlace {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) : Subsingleton ((place p).placesOver K) := by
  classical
  let v := place p; let w : v.placesOver K := Classical.choice inferInstance
  have lp := w.prop; let G := Gal(K/ℚ)
  have gal := IsCyclotomicExtension.isGalois { 15 } ℚ K
  have gr := IsGaloisGroup.of_isFractionRing G (𝓞 ℚ) (𝓞 K) ℚ K
  have fund :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 K) G
  obtain ⟨r, f⟩ := localEF pair w
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val.asIdeal G,
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.val.asIdeal G, r, f,
    IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 15] at fund
  have eq : (p - 1) * (m - 1) = 8 := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [eq, show Nat.totient 15 = 8 by
  decide] at fund
  have card := Nat.card_congr (v.placesOverEquivPrimesOver K)
  change _ = (v.asIdeal.primesOver (𝓞 K)).ncard at card
  exact (Nat.card_eq_one_iff_unique.mp (show Nat.card (v.placesOver K) = 1 by omega)).1

private noncomputable abbrev locNorm {p : ℕ} [Fact p.Prime] (w : (place p).placesOver K)
    (x : w.val.adicCompletion K) : ℚ_[p] :=
  (baseE p).symm (Algebra.norm ((place p).adicCompletion ℚ) x)

private lemma globalLocal {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (w : (place p).placesOver K) (x : K) :
    locNorm w (algebraMap K _ x) = ((Algebra.norm ℚ x : ℚ) : ℚ_[p]) := by
  classical let ft := Fintype.ofFinite ((place p).placesOver K)
  have un := uniquePlace pair
  have eq :=
    HeightOneSpectrum.algebraMap_norm_eq_prod_adicCompletion (place p) (L := K) x
  rw [Fintype.prod_subsingleton (a := w)] at eq; unfold locNorm; rw [← eq]
  exact (baseE p).symm.commutes _

private lemma deg8 {p m : ℕ} [Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (w : (place p).placesOver K) :
    Module.finrank ((place p).adicCompletion ℚ) (w.val.adicCompletion K) = 8 := by
  have le := w.prop
  rw [HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg,
    (localEF pair w).1, (localEF pair w).2]
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def good (p f : ℕ) [Fact p.Prime] (x : ℚ_[p]) :=
  ∃ (k : ℤ) (u : ℤ_[p]ˣ),
    PadicInt.toZMod u.val = 1 ∧ x = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ ((f : ℤ) * k)

private lemma pNZ (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma goodMul {p f : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (ha : good p f a)
    (hb : good p f b) : good p f (a * b) := by
  obtain ⟨i, u, hu, rfl⟩ := ha
  obtain ⟨j, v, hv, rfl⟩ := hb; refine ⟨i + j, u * v, by simp [hu, hv], ?_⟩
  simp only [Units.val_mul, PadicInt.coe_mul, mul_add, zpow_add₀ (pNZ p)]; ring

private lemma goodInv {p f : ℕ} [Fact p.Prime] {a : ℚ_[p]} (ha : good p f a) :
    good p f a⁻¹ := by
  obtain ⟨i, u, hu, rfl⟩ := ha
  have uv : ((u⁻¹).val : ℚ_[p]) = (u.val : ℚ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  refine ⟨-i, u⁻¹, ?_, ?_⟩
  · simp [hu]
  · rw [uv, mul_neg, zpow_neg, mul_inv_rev]; ring

private lemma residue_iff {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) :
    PadicInt.toZMod u = 1 ↔ ‖(u : ℚ_[p]) - 1‖ < 1 := by
  change PadicInt.toZMod u = 1 ↔ ‖u - 1‖ < 1
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ←
    PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero]

private lemma principal {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (h : ‖x - 1‖ < 1) :
    ∃ u : ℤ_[p]ˣ, PadicInt.toZMod u.val = 1 ∧ (u.val : ℚ_[p]) = x := by
  have e : ‖x‖ = 1 := by
    simpa using norm_eq_of_norm_sub_lt_right (z1 := x) (z2 := 1) (by simpa using h)
  let y : ℤ_[p] := ⟨x, e.le⟩; have un : IsUnit y := PadicInt.isUnit_iff.mpr e
  exact
    ⟨un.unit, (residue_iff _).mpr (by rw [un.unit_spec]; exact h), by rw [un.unit_spec]⟩

private lemma goodNat {p f n : ℕ} [Fact p.Prime] (hn : (n : ZMod p) = 1) : good p f n := by
  have eq : PadicInt.toZMod (n : ℤ_[p]) = 1 := by rwa [map_natCast]
  obtain ⟨u, hu, he⟩ := principal ((residue_iff _).mp eq); exact ⟨0, u, hu, by simp [he]⟩

private lemma goodPower (p f : ℕ) [Fact p.Prime] : good p f ((p : ℚ_[p]) ^ f) :=
  ⟨1, 1, by simp, by simp⟩

private lemma goodNear {p f : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hy : good p f y)
    (h : ‖y - x‖ < ‖x‖) : good p f x := by
  have e := norm_eq_of_norm_sub_lt_right h
  have yp : 0 < ‖y‖ := e ▸ (norm_nonneg _).trans_lt h; have yn := norm_pos_iff.mp yp
  have close : ‖x / y - 1‖ < 1 := by
    rw [div_sub_one yn, norm_div, div_lt_one yp, norm_sub_rev, e]; exact h
  obtain ⟨u, hu, he⟩ := principal close
  have a : good p f (x / y) := ⟨0, u, hu, by simp [he]⟩
  simpa only [div_mul_cancel₀ _ yn] using goodMul a hy

private lemma pow53 : ((5 ^ (3 - 1) : ℕ) : ZMod 3) = 1 := by decide +kernel

private lemma pow35 : ((3 ^ (5 - 1) : ℕ) : ZMod 5) = 1 := by decide +kernel

private lemma primeNorm {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (P : Ideal (𝓞 K)) [hp : P.IsMaximal]
    (_nz : P ≠ ⊥) : good p (m - 1) (absNorm P) := by
  let q := absNorm (P.under ℤ); have qp : Nat.Prime q := Nat.absNorm_under_prime P
  have pf : Fact q.Prime := ⟨qp⟩; have lo := Int.liesOver_span_absNorm P
  have de := Ideal.natAbs_pow_inertiaDeg (q : ℤ) P; rw [Int.natAbs_natCast] at de
  rw [← de, Nat.cast_pow]
  by_cases e : q = p
  · have ep : P.LiesOver (qid p) := e ▸ lo; rw [e, (ef pair P).2]; exact goodPower ..
  · by_cases em : q = m
    · have mf : Fact m.Prime := ⟨em ▸ qp⟩; have ml : P.LiesOver (qid m) := em ▸ lo
      have flip : (m = 3 ∧ p = 5) ∨ (m = 5 ∧ p = 3) := by tauto
      rw [em, (ef flip P).2, ← Nat.cast_pow]; apply goodNat
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pow53
      · exact pow35
    · have un : ¬q ∣ 15 := by
        intro h
        have eq : 15 = p * m := by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        rw [eq] at h; rcases qp.dvd_mul.mp h with h | h
        · exact e ((Nat.prime_dvd_prime_iff_eq qp (Fact.out : p.Prime)).mp h)
        · exact em
            ((Nat.prime_dvd_prime_iff_eq qp
                  (by rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)).mp
              h)
      have gal := IsCyclotomicExtension.isGalois { 15 } ℚ K
      have f := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 15) q K un
      rw [Ideal.inertiaDegIn_eq_inertiaDeg (qid q) P Gal(K/ℚ)] at f
      have id : (q : ZMod 15) ^ P.inertiaDeg ℤ = 1 := by rw [f, pow_orderOf_eq_one]
      have dvd : p ∣ 15 := by rcases pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      rw [← Nat.cast_pow]; apply goodNat
      simpa only [Nat.cast_pow, map_pow, map_natCast, map_one] using
        congrArg (ZMod.castHom dvd (ZMod p)) id

private lemma allIdeal {p m : ℕ} [Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) : good p (m - 1) (absNorm I) := by
  classical
  let l := UniqueFactorizationMonoid.normalizedFactors I
  have eq : l.prod = I :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors nz)
  have valid : ∀ t ∈ l, t.IsPrime ∧ t ≠ ⊥ := by
    intro t ht
    have ir := UniqueFactorizationMonoid.irreducible_of_normalized_factor t ht
    exact ⟨Ideal.isPrime_of_prime ir.prime, ir.ne_zero⟩
  rw [← eq]; clear eq; generalize l = l' at valid ⊢
  induction l' using Multiset.induction_on with
  | empty => simpa using (goodNat (p := p) (f := m - 1) (n := 1) (by simp))
  | cons a l ih =>
    obtain ⟨pr, na⟩ := valid a (Multiset.mem_cons_self ..)
    have ma := pr.isMaximal na; simp only [Multiset.prod_cons, map_mul, Nat.cast_mul]
    exact
      goodMul (primeNorm pair a na) (ih fun t ht => valid _ (Multiset.mem_cons_of_mem ht))

section NormSign

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension { 3 } ℚ K] {z : K}

private lemma basisTwo (h : IsPrimitiveRoot z 3) :
    ∃ b : Module.Basis (Fin 2) ℤ (𝓞 K), b 0 = 1 ∧ b 1 = h.toInteger := by
  have d : h.integralPowerBasis.dim = 2 := h.integralPowerBasis_dim.trans (by decide)
  let e := finCongr d
  refine ⟨h.integralPowerBasis.basis.reindex e, ?_, ?_⟩ <;>
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
        h.integralPowerBasis_gen] <;>
    first
    | exact pow_zero _
    | exact pow_one _

private lemma coordinates (h : IsPrimitiveRoot z 3) (a : 𝓞 K) :
    ∃ x y : ℤ, a = x + y * h.toInteger := by
  obtain ⟨b, c, d⟩ := basisTwo h
  refine ⟨b.repr a 0, b.repr a 1, ?_⟩; have e := b.sum_repr a
  rw [Fin.sum_univ_two, c, d, zsmul_eq_mul, zsmul_eq_mul, mul_one] at e; exact e.symm

private lemma normFormula (h : IsPrimitiveRoot z 3) (x y : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 K) + y * h.toInteger) = x ^ 2 - x * y + y ^ 2 := by
  classical
  obtain ⟨b, c, d⟩ := basisTwo h
  have w : h.toInteger ^ 2 = -h.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq h
  have v (m n : ℤ) :
    b.repr ((m : 𝓞 K) + n * h.toInteger) = Finsupp.single 0 m + Finsupp.single 1 n := by
    rw [show (m : 𝓞 K) + n * h.toInteger = m • b 0 + n • b 1 by
        rw [c, d, zsmul_eq_mul, zsmul_eq_mul, mul_one],
      map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
    ext i; fin_cases i <;> simp
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, c, d, mul_one]
  have fw :
    ((x : 𝓞 K) + y * h.toInteger) * h.toInteger =
      ((-y : ℤ) : 𝓞 K) + (x - y : ℤ) * h.toInteger :=
    by push_cast; linear_combination (y : 𝓞 K) * w
  rw [fw, v, v]; simp; ring

private lemma normNonnegThree (h : IsPrimitiveRoot z 3) (a : 𝓞 K) :
    0 ≤ Algebra.norm ℤ a := by
  obtain ⟨x, y, rfl⟩ := coordinates h a; rw [normFormula h]
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

end NormSign

set_option maxHeartbeats 800000 in
-- Elaborating the tower through the cubic roots of unity compares several field instances.
private lemma normNonneg (a : 𝓞 K) : 0 ≤ Algebra.norm ℤ a := by
  let z := zeta 15 ℚ K
  have h : IsPrimitiveRoot (z ^ 5) 3 :=
    (zeta_spec 15 ℚ K).pow (by decide : 0 < 15) (by decide : 15 = 3 * 5)
  let F := ℚ⟮z ^ 5⟯
  have cycl : IsCyclotomicExtension { 3 } ℚ F :=
    (isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ h).mpr rfl
  let ra := NumberField.RingOfIntegers.norm F a
  have hn := normNonnegThree (zeta_spec 3 ℚ F) ra; have eq := Algebra.coe_norm_int ra
  dsimp only [ra] at eq
  rw [NumberField.RingOfIntegers.coe_norm, Algebra.norm_norm, ←
    Algebra.coe_norm_int] at eq
  exact_mod_cast
    ((show (0 : ℚ) ≤ (Algebra.norm ℤ ra : ℤ) by exact_mod_cast hn).trans_eq eq)

private lemma globalGood {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (x : K) (nx : x ≠ 0) :
    good p (m - 1) ((Algebra.norm ℚ x : ℚ) : ℚ_[p]) := by
  obtain ⟨a, b, nb, eq⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have gb (t : 𝓞 K) (nt : t ≠ 0) :
    good p (m - 1) ((Algebra.norm ℚ (t : K) : ℚ) : ℚ_[p]) := by
    have h := allIdeal pair (Ideal.span { t }) (by simpa using nt)
    rw [absNorm_span_singleton] at h; rw [← Algebra.coe_norm_int]
    have he : (((Algebra.norm ℤ t).natAbs : ℕ) : ℤ) = Algebra.norm ℤ t := by
      rw [Int.natCast_natAbs, abs_of_nonneg (normNonneg t)]
    rw [Rat.cast_intCast, ← he, Int.cast_natCast]; exact h
  have na : a ≠ 0 := fun h => nx (by rw [← eq, h, map_zero, zero_div])
  have nbn := nonZeroDivisors.ne_zero nb
  have bb : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr nbn
  have bn := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr bb
  have rat : Algebra.norm ℚ x = Algebra.norm ℚ (a : K) / Algebra.norm ℚ (b : K) :=
    (eq_div_iff bn).mpr
      (by rw [← map_mul, ← eq]; exact congrArg _ (div_mul_cancel₀ _ bb))
  rw [rat, Rat.cast_div, div_eq_mul_inv]; exact goodMul (gb a na) (goodInv (gb b nbn))

private lemma continuousLoc {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (w : (place p).placesOver K) :
    Continuous (locNorm w) := by
  classical
  let A := (place p).adicCompletion ℚ; let B := w.val.adicCompletion K; let e := baseE p
  let algA : Algebra ℚ_[p] A := e.toRingEquiv.toRingHom.toAlgebra
  let algB : Algebra ℚ_[p] B := ((algebraMap A B).comp e.toRingEquiv.toRingHom).toAlgebra
  have tow : IsScalarTower ℚ_[p] A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ca : ContinuousSMul ℚ_[p] A := continuousSMul_of_algebraMap _ _ e.continuous
  have cb : ContinuousSMul ℚ_[p] B :=
    continuousSMul_of_algebraMap _ _ ((continuous_algebraMap A B).comp e.continuous)
  have fa : Module.Finite ℚ_[p] A :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] A) e.surjective
  have fb : Module.Finite A B := Module.finite_of_finrank_eq_succ (deg8 pair w)
  have tot : Module.Finite ℚ_[p] B := Module.Finite.trans A B
  let b := Module.Free.chooseBasis A B
  have cm : Continuous (Algebra.leftMulMatrix b) :=
    ((Algebra.leftMulMatrix b).toLinearMap.restrictScalars
        ℚ_[p]).continuous_of_finiteDimensional
  apply e.symm.continuous.comp; change Continuous (fun x : B => Algebra.norm A x)
  simpa only [Algebra.norm_eq_matrix_det b] using cm.matrix_det

private lemma localGood {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (w : (place p).placesOver K)
    (x : w.val.adicCompletion K) (nx : locNorm w x ≠ 0) : good p (m - 1) (locNorm w x) := by
  let U := {y : w.val.adicCompletion K | ‖locNorm w y - locNorm w x‖ < ‖locNorm w x‖}
  have op : IsOpen U :=
    isOpen_lt ((continuousLoc pair w).sub continuous_const).norm continuous_const
  have mem : x ∈ U := by
    change ‖_ - _‖ < _; rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr nx
  obtain ⟨y, hy⟩ := (w.val.denseRange_algebraMap K).exists_mem_open op ⟨x, mem⟩
  change ‖locNorm w (algebraMap K _ y) - locNorm w x‖ < _ at hy
  rw [globalLocal pair] at hy; apply goodNear _ hy; apply globalGood pair; rintro rfl
  simp [Algebra.norm_zero] at hy

private lemma eight3 : (8 : ZMod 3) ≠ 0 := by decide

private lemma eight5 : (8 : ZMod 5) ≠ 0 := by decide

private lemma eighthRoot {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (u : ℤ_[p]ˣ)
    (hu : PadicInt.toZMod u.val = 1) : ∃ v : ℚ_[p], v ^ 8 = (u.val : ℚ_[p]) := by
  let F : ℤ_[p][X] := X ^ 8 - C u.val
  have ev : aeval (1 : ℤ_[p]) F = 1 - u.val := by simp [F]
  have ed : aeval (1 : ℤ_[p]) F.derivative = 8 := by simp [F, derivative_pow]
  have eight : ‖(8 : ℤ_[p])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_ofNat]
    rcases pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first
      | exact eight3
      | exact eight5
  obtain ⟨z, hz, -⟩ :=
    hensels_lemma (F := F) (a := 1)
      (by rw [ev, ed, eight, one_pow, norm_sub_rev]; exact (residue_iff _).mp hu)
  have eq : z ^ 8 = u.val := by simpa [F, sub_eq_zero] using hz
  exact ⟨(z : ℚ_[p]), by rw [← PadicInt.coe_pow, eq]⟩

private lemma pGenerator {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) :
    ∃ x : K, Algebra.norm ℚ x = (p : ℚ) ^ (m - 1) := by
  have pp := (Fact.out : p.Prime); have np : NeZero p := ⟨pp.ne_zero⟩
  have posm : 0 < m := by rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  let z := zeta 15 ℚ K
  have h : IsPrimitiveRoot (z ^ m) p :=
    (zeta_spec 15 ℚ K).pow (by decide)
      (by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  let F := ℚ⟮z ^ m⟯
  have cycl : IsCyclotomicExtension { p } ℚ F :=
    (isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ h).mpr rfl
  let ζ := zeta p ℚ F; have sp : IsPrimitiveRoot ζ p := zeta_spec p ℚ F
  have nc : Algebra.norm ℚ (ζ - 1) = (p : ℚ) := by
    have cy : IsCyclotomicExtension {p ^ (0 + 1)} ℚ F := by
      rw [show p ^ (0 + 1) = p by simp]; exact cycl
    exact
      (show IsPrimitiveRoot ζ (p ^ (0 + 1)) by
        rw [show p ^ (0 + 1) = p by simp]
        exact sp).norm_sub_one_of_prime_ne_two
        (cyclotomic.irreducible_rat (pow_pos pp.pos _))
        (by rcases pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
  have tower := Module.finrank_mul_finrank ℚ F K
  rw [IsCyclotomicExtension.Rat.finrank p F, IsCyclotomicExtension.Rat.finrank 15 K,
    Nat.totient_prime pp, show Nat.totient 15 = 8 by
  decide] at tower
  have sz : Module.finrank F K = m - 1 := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨algebraMap F K (ζ - 1), ?_⟩
  rw [← Algebra.norm_norm (R := ℚ) (S := F), Algebra.norm_algebraMap, map_pow, nc, sz]

private lemma realize {p m : ℕ} [Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (w : (place p).placesOver K) {x : ℚ_[p]} (h : good p (m - 1) x) :
    ∃ y : w.val.adicCompletion K, locNorm w y = x := by
  let A := (place p).adicCompletion ℚ; let B := w.val.adicCompletion K
  have fin : Module.Finite A B := Module.finite_of_finrank_eq_succ (deg8 pair w)
  obtain ⟨k, u, hu, rfl⟩ := h; obtain ⟨v, hv⟩ := eighthRoot pair u hu
  obtain ⟨g, ng⟩ := pGenerator pair; let a : B := algebraMap K B g
  have la : locNorm w a = (p : ℚ_[p]) ^ (m - 1) := by
    rw [globalLocal pair, ng]
    push_cast; rfl
  let b : B := algebraMap A B (baseE p v)
  have lb : locNorm w b = v ^ 8 := by
    unfold locNorm
    rw [Algebra.norm_algebraMap, deg8 pair w, map_pow]
    exact congrArg (fun t : ℚ_[p] => t ^ 8) ((baseE p).symm_apply_apply v)
  let N : B →*₀ ℚ_[p] :=
    { (baseE p).symm.toRingEquiv.toRingHom.toMonoidHom.comp (Algebra.norm A) with
      map_zero' := by simp [Algebra.norm_zero] }
  refine ⟨b * a ^ k, ?_⟩; change N (b * a ^ k) = _
  rw [map_mul, map_zpow₀, show N b = v ^ 8 from lb,
    show N a = (p : ℚ_[p]) ^ (m - 1) from la, hv, ← zpow_natCast, ← zpow_mul]

private theorem decomp (p : ℕ) [Fact p.Prime] :
    ∀ a : ℚ_[p]ˣ,
      ∃! c : ℤ_[p]ˣ × ℤ, (a : ℚ_[p]) = (c.1.val : ℚ_[p]) * (p : ℚ_[p]) ^ c.2 := by
  classical
  let prime := (Fact.out : p.Prime)
  let P : ℚ_[p] := p
  have pn : P ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have uv (u : ℤ_[p]ˣ) : (u.val : ℚ_[p]).valuation = 0 := by
    have nu : (u.val : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr u.ne_zero
    have h := norm_eq_zpow_neg_valuation nu
    rw [PadicInt.norm_coe, PadicInt.norm_units] at h
    exact
      neg_eq_zero.mp
        ((zpow_right_inj₀ (by exact_mod_cast prime.pos : (0 : ℝ) < p)
              (by exact_mod_cast prime.ne_one)).mp
          (by simpa using h.symm :
            (p : ℝ) ^ (-(u.val : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ)))
  have value (u : ℤ_[p]ˣ) (t : ℤ) : ((u.val : ℚ_[p]) * P ^ t).valuation = t := by
    rw [valuation_mul (PadicInt.coe_ne_zero.mpr u.ne_zero) (zpow_ne_zero _ pn), uv,
      valuation_zpow, show P.valuation = 1 from valuation_p, zero_add, mul_one]
  intro a
  obtain ⟨t, u, h⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (PadicInt.irreducible_p (p := p)) a.ne_zero
  have e : (a : ℚ_[p]) = (u.val : ℚ_[p]) * P ^ t := by
    simpa [Units.smul_def, Algebra.smul_def, P] using h
  refine ⟨(u, t), e, ?_⟩; rintro ⟨v, m⟩ hv
  change (a : ℚ_[p]) = (v.val : ℚ_[p]) * P ^ m at hv
  have he := e.symm.trans hv
  have tt := congrArg valuation he; rw [value, value] at tt; subst m
  have ee := mul_right_cancel₀ (zpow_ne_zero _ pn) he
  exact Prod.ext (Units.ext (Subtype.ext ee.symm)) rfl

private noncomputable def part (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) :=
  (decomp p a).choose

private lemma spec {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    (a : ℚ_[p]) = ((part p a).1.val : ℚ_[p]) * (p : ℚ_[p]) ^ (part p a).2 :=
  (decomp p a).choose_spec.1

private lemma uniq {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
    (h : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : (u, t) = part p a :=
  (decomp p a).choose_spec.2 _ h

private noncomputable def unitHom (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℤ_[p]ˣ
    where
  toFun a := (part p a).1
  map_one' := congrArg Prod.fst (uniq 1 1 0 (by simp)).symm
  map_mul' a
    b := by
    have pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    apply
      congrArg Prod.fst
        (uniq (a * b) ((part p a).1 * (part p b).1) ((part p a).2 + (part p b).2) ?_).symm
    simp only [Units.val_mul, PadicInt.coe_mul, zpow_add₀ pn]; rw [spec a, spec b]; ring

private lemma unitHom_spec {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
    (h : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : unitHom p a = u :=
  congrArg Prod.fst (uniq a u t h).symm

private lemma genOrder {p m : ℕ} (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3))
    (c : (ZMod m)ˣ) (hc : c.val = (p : ZMod m)) : orderOf c = m - 1 := by
  rw [← orderOf_units, hc]; exact orderPQ pair

private lemma exponentExists {p m : ℕ} [Fact p.Prime]
    (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) (c : (ZMod m)ˣ)
    (hc : c.val = (p : ZMod m)) :
    ∃ Φ : ℚ_[p]ˣ →* (ZMod p)ˣ × (ZMod m)ˣ,
      Function.Surjective Φ ∧
        ∀ (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ),
          (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t →
            Φ a = ((Units.map PadicInt.toZMod.toMonoidHom u)⁻¹, c ^ t) ∧
              (a ∈ Φ.ker ↔ ((m - 1 : ℕ) : ℤ) ∣ t ∧ PadicInt.toZMod u.val = 1) := by
  let R := Units.map (PadicInt.toZMod (p := p)).toMonoidHom
  let V : ℚ_[p]ˣ →* (ZMod m)ˣ :=
    { toFun := fun a => c ^ (part p a).2,
      map_one' := by rw [← uniq (1 : ℚ_[p]ˣ) 1 0 (by simp), zpow_zero],
      map_mul' := by
        intro a b; rw [← zpow_add]; apply congrArg (fun t : ℤ => c ^ t)
        symm
        exact
          congrArg Prod.snd
            (uniq (a * b) ((part p a).1 * (part p b).1) ((part p a).2 + (part p b).2)
              (by
                simp only [Units.val_mul, PadicInt.coe_mul, zpow_add₀ (pNZ p)]
                rw [spec a, spec b]; ring)) }
  let Φ := ((R.comp (unitHom p))⁻¹).prod V; have ord := genOrder pair c hc
  have rule (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
    (eq : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : Φ a = ((R u)⁻¹, c ^ t) := by
    change ((R (unitHom p a))⁻¹, c ^ (part p a).2) = _
    rw [unitHom_spec a u t eq, ← uniq a u t eq]
  refine ⟨Φ, ?_, ?_⟩
  · rintro ⟨v, b⟩
    have pm : Nat.Prime m := by rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have non : NeZero m := ⟨pm.ne_zero⟩
    have full : Subgroup.zpowers c = ⊤ := by
      apply (Subgroup.card_eq_iff_eq_top (H := Subgroup.zpowers c)).mp
      rw [Nat.card_zpowers, ord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime pm]
    obtain ⟨t, ht⟩ :=
      Subgroup.mem_zpowers_iff.mp
        (full ▸ (show b ∈ (⊤ : Subgroup (ZMod m)ˣ) from trivial))
    let n := (v⁻¹).val.val
    have un : IsUnit (n : ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr (ZMod.val_coe_unit_coprime v⁻¹).symm)
    let u := un.unit
    have ru : R u = v⁻¹ := by
      apply Units.ext; change PadicInt.toZMod u.val = _
      rw [un.unit_spec, map_natCast]; exact ZMod.natCast_zmod_val _
    let a :=
      Units.mk0 ((u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t)
        (mul_ne_zero (PadicInt.coe_ne_zero.mpr u.ne_zero) (zpow_ne_zero _ (pNZ p)))
    exact ⟨a, by rw [rule a u t rfl, ru, ht, inv_inv]⟩
  · intro a u t eq; refine ⟨rule a u t eq, ?_⟩
    rw [MonoidHom.mem_ker, rule a u t eq, Prod.ext_iff]
    change ((R u)⁻¹ = 1 ∧ c ^ t = 1) ↔ _
    rw [inv_eq_one, zpow_eq_one_iff_modEq, Int.modEq_zero_iff_dvd, ord, and_comm]
    exact and_congr_right (fun _ => Units.ext_iff)

/-- **The two norm kernels at conductor fifteen.**
Both ramified completions of the fifteenth cyclotomic field have degree eight. At three the
ramification index is two and the residue degree four; at five they are four and two. Identify
$\mathrm{Gal}(\mathbb Q(\zeta_{15})/\mathbb Q)$ with $(\mathbb Z/3)^\times\times(\mathbb
Z/5)^\times$ by the action on $\zeta_3$ and $\zeta_5$. The local Artin map at $3$ sends $3^vu$ to
$(u^{-1}\bmod3,\ 3^v\bmod5)$, and at $5$ it sends $5^wt$ to $(5^w\bmod3,\ t^{-1}\bmod5)$. In both
cases the two exponents range independently. Their common kernel is exactly the image of the field
norm on nonzero elements. At three this requires both that four divide the valuation and that the
unit reduce to one; at five the valuation must be even and the unit must reduce to one.

Source: J. S. Milne, [*Class Field
Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), VII, Example 8.2, pp. 221–222,
gives the prime-power reciprocity rule. The two norm images for conductor fifteen are
derived here.
-/
public theorem conductor_fifteen_two_local_reciprocity_norm_kernels (p m : ℕ)
    [hp : Fact p.Prime] (pair : (p = 3 ∧ m = 5) ∨ (p = 5 ∧ m = 3)) :
    let K := CyclotomicField 15 ℚ
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp.out⟩ : Nat.Primes)
    let e := Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, hp.out⟩ : Nat.Primes)
    Subsingleton (v.placesOver K) ∧
      ∃ (c : (ZMod m)ˣ) (Φ : ℚ_[p]ˣ →* (ZMod p)ˣ × (ZMod m)ˣ),
        c.val = (p : ZMod m) ∧
          Function.Surjective Φ ∧
            (∀ (a : ℚ_[p]ˣ),
                ∃! ut : ℤ_[p]ˣ × ℤ,
                  (a : ℚ_[p]) = (ut.1.val : ℚ_[p]) * (p : ℚ_[p]) ^ ut.2) ∧
              (∀ (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ),
                  (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t →
                    Φ a = ((Units.map PadicInt.toZMod.toMonoidHom u)⁻¹, c ^ t) ∧
                      (a ∈ Φ.ker ↔ ((m - 1 : ℕ) : ℤ) ∣ t ∧ PadicInt.toZMod u.val = 1)) ∧
                ∀ w : v.placesOver K,
                  letI _fifteenNormPlaceAbove : w.val.asIdeal.LiesOver v.asIdeal := w.prop
                  w.val.asIdeal.ramificationIdx (𝓞 ℚ) = p - 1 ∧
                    w.val.asIdeal.inertiaDeg (𝓞 ℚ) = m - 1 ∧
                      Module.finrank (v.adicCompletion ℚ) (w.val.adicCompletion K) = 8 ∧
                        ∀ a : ℚ_[p]ˣ,
                          a ∈ Φ.ker ↔
                            ∃ b : (w.val.adicCompletion K)ˣ,
                              Algebra.norm (v.adicCompletion ℚ) b.val = e a.val := by
  intro K v e
  have cp : Nat.Coprime p m := by rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let c := ZMod.unitOfCoprime p cp; obtain ⟨Φ, sur, rule⟩ := exponentExists pair c rfl
  refine ⟨uniquePlace pair, c, Φ, rfl, sur, decomp p, rule, ?_⟩; intro w; dsimp only
  obtain ⟨r, f⟩ := localEF pair w; refine ⟨r, f, deg8 pair w, ?_⟩; intro a
  let u := (part p a).1; let t := (part p a).2; have eq := spec a
  have h := (rule a u t eq).2; constructor
  · intro ha; obtain ⟨⟨k, hk⟩, hu⟩ := h.mp ha
    have g : good p (m - 1) a.val := ⟨k, u, hu, by rw [← hk]; exact eq⟩
    obtain ⟨b, hb⟩ := realize pair w g
    have fin : Module.Finite (v.adicCompletion ℚ) (w.val.adicCompletion K) :=
      Module.finite_of_finrank_eq_succ (deg8 pair w)
    have nb : b ≠ 0 := by
      intro z; apply a.ne_zero; rw [← hb, z]
      simp [locNorm, Algebra.norm_zero]
    refine ⟨Units.mk0 b nb, ?_⟩; exact (e.symm_apply_eq.mp hb)
  · rintro ⟨b, hb⟩
    have lb : locNorm w b.val = a.val := by
      unfold locNorm; rw [hb]
      exact e.symm_apply_apply _
    obtain ⟨k, y, hy, he⟩ := localGood pair w b.val (lb.trans_ne a.ne_zero)
    rw [lb] at he; have spec' : (y, (↑(m - 1 : ℕ) : ℤ) * k) = (u, t) := uniq a _ _ he
    obtain ⟨eu, et⟩ := Prod.mk.inj spec'; exact h.mpr ⟨⟨k, et.symm⟩, eu ▸ hy⟩


end Padic
