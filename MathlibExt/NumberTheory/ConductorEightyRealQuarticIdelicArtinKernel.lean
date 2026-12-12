/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import MathlibExt.NumberTheory.NumberField.Idele
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.RingTheory.Frobenius
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# The diagonal real quartic quotient at conductor eighty
-/

namespace CyclotomicReciprocity
open NumberField Polynomial Module IntermediateField IsCyclotomicExtension
open scoped IntermediateField Pointwise
private abbrev U :=
  (ZMod 80)ˣ

private abbrev C4 :=
  Multiplicative (ZMod 4)

private def d₂ (n : ℕ) : ZMod 4 :=
  (![0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2] : Fin 16 → ZMod 4) (Fin.ofNat 16 n)

private def d₅ (n : ℕ) : ZMod 4 :=
  (![0, 0, 1, 3, 2] : Fin 5 → ZMod 4) (Fin.ofNat 5 n)

private def localTwo : (ZMod 16)ˣ →* C4 :=
  { toFun := fun u => Multiplicative.ofAdd (d₂ u.val.val), map_one' := by decide,
    map_mul' := by decide +kernel }

private def localFive : (ZMod 5)ˣ →* C4 :=
  { toFun := fun u => Multiplicative.ofAdd (d₅ u.val.val), map_one' := by decide,
    map_mul' := by decide +kernel }

private def chi : U →* C4 :=
  { toFun := fun u => Multiplicative.ofAdd (d₂ u.val.val + d₅ u.val.val),
    map_one' := by decide, map_mul' := by decide +kernel }

private abbrev F (p : ℕ) : ZMod 4 :=
  d₂ p + d₅ p

private def kerList : Finset ℕ :=
  { 1, 3, 9, 27, 53, 71, 77, 79 }

private lemma table :
    Function.Surjective chi ∧
      (∀ u : U, chi u = 1 ↔ u.val.val ∈ kerList) ∧
        chi (-1) = 1 ∧
          (∀ a : Fin 2,
            ∀ b : Fin 4,
              ∀ c : Fin 4,
                ∀ x : U,
                  (x.val.val : ZMod 16) = (-1) ^ a.val * 5 ^ b.val →
                    (x.val.val : ZMod 5) = 2 ^ c.val →
                      (chi x).toAdd = 2 * (a.val : ZMod 4) + b.val + c.val) :=
  by decide +kernel

private def factors (k : ℕ) (d : ℕ) : Prop :=
  ∀ u : U, u.val.val % d = 1 % d → k • (chi u).toAdd = 0

private lemma conductors (d : ℕ) (hd : d ∣ 80) :
    (factors 1 d ↔ 80 ∣ d) ∧ (factors 2 d ↔ 40 ∣ d) ∧ (factors 3 d ↔ 80 ∣ d) := by
  have le := Nat.le_of_dvd (by decide : 0 < 80) hd
  have cert :
    ∀ j : Fin 81,
      j.val ∣ 80 →
        (factors 1 j.val ↔ 80 ∣ j.val) ∧
          (factors 2 j.val ↔ 40 ∣ j.val) ∧ (factors 3 j.val ↔ 80 ∣ j.val) :=
    by unfold factors; decide +kernel
  exact cert ⟨d, by omega⟩ hd

private lemma splitType :
    ∀ u : U,
      orderOf (chi u) =
        (if (chi u).toAdd = 0 then 1 else if (chi u).toAdd = 2 then 2 else 4) := by
  intro u; generalize chi u = x; change addOrderOf x.toAdd = _; generalize x.toAdd = z
  have e := ZMod.addOrderOf_coe z.val (by decide : 4 ≠ 0)
  rw [ZMod.natCast_zmod_val] at e; rw [e]
  exact
    (by decide :
        ∀ z : ZMod 4,
          4 / (Nat.gcd 4 z.val) = (if z = 0 then 1 else if z = 2 then 2 else 4))
      _

private noncomputable def weight : (ℕ →₀ ℤ) →+ ZMod 4 :=
  Finsupp.liftAddHom (fun p : ℕ => zmultiplesHom (ZMod 4) (F p))

private lemma onSingle (p : ℕ) (e : ℤ) : weight (Finsupp.single p e) = e • F p := by
  simp [weight]

private abbrev Idl :=
  TopologicalIdeleGroup ℤ ℚ

private noncomputable abbrev diag : ℚˣ →* Idl :=
  TopologicalIdeleGroup.principalEmbedding ℤ ℚ

private def ratPrime (p : ℕ) (hp : p.Prime) : ℚˣ :=
  Units.mk0 p (by exact_mod_cast hp.ne_zero)

private lemma allQ {T : Type*} [CommGroup T] (h : ℚˣ →* T) (sg : h (-1) = 1)
    (pr : ∀ p : ℕ, ∀ hp : p.Prime, h (ratPrime p hp) = 1) : ∀ q : ℚˣ, h q = 1 := by
  let N (n : ℕ) (hn : n ≠ 0) : ℚˣ := Units.mk0 (n : ℚ) (by exact_mod_cast hn)
  have ns : ∀ n : ℕ, ∀ hn : n ≠ 0, h (N n hn) = 1 := by
    apply induction_on_primes
    · intro e; contradiction
    · intro hn; rw [show N 1 hn = 1 by apply Units.ext; norm_num [N], map_one]
    · intro p n hp ih hn; have nz : n ≠ 0 := right_ne_zero_of_mul hn
      have eq : N (p * n) hn = ratPrime p hp * N n nz := by
        apply Units.ext
        change ((p * n : ℕ) : ℚ) = p * n; push_cast; rfl
      rw [eq, map_mul, pr, ih nz, one_mul]
  intro q; let r := q.val; have nr : r ≠ 0 := q.ne_zero
  have nz : r.num.natAbs ≠ 0 := by simp [r, Rat.num_eq_zero]
  let a := N _ nz; let b := N r.den r.den_nz
  have val : r = r.num / r.den := r.num_div_den.symm
  by_cases pos : 0 ≤ r.num
  · have eq : q = a / b := by
      apply Units.ext; change r = (r.num.natAbs : ℚ) / r.den
      have ea : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg pos]
      rw [ea]; exact val
    rw [eq, _root_.map_div, ns _ nz, ns _ r.den_nz, div_one]
  · have eq : q = (-1) * a / b := by
      apply Units.ext; change r = (-1) * (r.num.natAbs : ℚ) / r.den
      have ea : (r.num.natAbs : ℚ) = -(r.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge pos),
          Int.cast_neg]
      rw [ea, neg_one_mul, neg_neg]; exact val
    rw [eq, _root_.map_div, map_mul, sg, ns _ nz, ns _ r.den_nz]; simp

private lemma principal (v : Idl →* Multiplicative (ℕ →₀ ℤ)) (u₂ : Idl →* (ZMod 16)ˣ)
    (u₅ : Idl →* (ZMod 5)ˣ)
    (neg : v (diag (-1)) = 1 ∧ u₂ (diag (-1)) = -1 ∧ u₅ (diag (-1)) = -1)
    (prime :
      ∀ p : ℕ,
        ∀ hp : p.Prime,
          let x := diag (ratPrime p hp)
          (v x).toAdd = Finsupp.single p 1 ∧
            ((u₂ x).val : ZMod 16) = (if p = 2 then 1 else (p : ZMod 16)) ∧
              ((u₅ x).val : ZMod 5) = (if p = 5 then 1 else (p : ZMod 5))) :
    let art : Idl →* C4 :=
      (AddMonoidHom.toMultiplicative weight).comp v /
        ((localTwo.comp u₂) * (localFive.comp u₅))
    (∀ x : Idl,
        (art x).toAdd = weight (v x).toAdd - d₂ (u₂ x).val.val - d₅ (u₅ x).val.val) ∧
      ∀ q : ℚˣ, art (diag q) = 1 := by
  intro art
  have formula (x : Idl) :
    (art x).toAdd = weight (v x).toAdd - d₂ (u₂ x).val.val - d₅ (u₅ x).val.val := by
    change weight (v x).toAdd - (d₂ (u₂ x).val.val + d₅ (u₅ x).val.val) = _; abel
  refine ⟨formula, allQ (art.comp diag) ?_ ?_⟩
  · apply Multiplicative.toAdd.injective; change (art (diag (-1))).toAdd = 0
    rw [formula, neg.1, neg.2.1, neg.2.2]; change weight 0 - _ - _ = 0; rw [map_zero]
    decide
  · intro p hp; let x := diag (ratPrime p hp); apply Multiplicative.toAdd.injective
    change (art x).toAdd = 0; obtain ⟨v', t, f⟩ := prime p hp
    change (v x).toAdd = _ at v'; change (u₂ x).val = _ at t; change (u₅ x).val = _ at f
    rw [formula, v', onSingle, t, f, one_zsmul]; by_cases p2 : p = 2
    · subst p; decide
    by_cases p5 : p = 5
    · subst p; decide
    rw [ite_eq_right p2, ite_eq_right p5, ZMod.val_natCast, ZMod.val_natCast]
    change d₂ p + d₅ p - d₂ (p % 16) - d₅ (p % 5) = 0
    have eq₂ : d₂ (p % 16) = d₂ p := by dsimp [d₂]; congr 1; apply Fin.ext; simp
    have eq₅ : d₅ (p % 5) = d₅ p := by dsimp [d₅]; congr 1; apply Fin.ext; simp
    rw [eq₂, eq₅]; abel

private abbrev e₈ {L : Type*} [Field L] (x : L) :=
  x + x ^ 7

private abbrev e₅ {L : Type*} [Field L] (y : L) :=
  1 + 2 * (y + y ^ 4)

private lemma periods {L : Type*} [Field L] [CharZero L] {x y : L}
    (hx : IsPrimitiveRoot x 8) (hy : IsPrimitiveRoot y 5) :
    (e₈ x * e₅ y) ^ 2 = 10 ∧
      ∀ u : U, chi u = 1 → e₈ (x ^ u.val.val) * e₅ (y ^ u.val.val) = e₈ x * e₅ y := by
  have a : x ^ 4 = -1 := by
    have z : (x ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hx.pow_eq_one
    exact
      (sq_eq_one_iff.mp z).resolve_left
        (fun e => (by decide : ¬8 ∣ 4) ((hx.pow_eq_one_iff_dvd _).mp e))
  have ysum : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0 := by
    have eq := hy.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at eq
    linear_combination eq
  have xs : e₈ x ^ 2 = 2 := by
    dsimp [e₈]
    rw [show x ^ 7 = x ^ 4 * x ^ 3 by
    ring, a, neg_one_mul]
    linear_combination (x ^ 2 - 2) * a
  have ys : e₅ y ^ 2 = 5 := by
    dsimp [e₅]
    linear_combination (4 * y ^ 4 - 4 * y ^ 3 + 8 * y - 4) * ysum
  refine ⟨by rw [mul_pow, xs, ys]; norm_num, ?_⟩; intro u hu; let n := u.val.val
  have xr (k : ℕ) : x ^ k = x ^ (k % 8) := by
    simpa only [← hx.eq_orderOf] using (pow_mod_orderOf x k).symm
  have yr (k : ℕ) : y ^ k = y ^ (k % 5) := by
    simpa only [← hy.eq_orderOf] using (pow_mod_orderOf y k).symm
  have xp : e₈ (x ^ n) = x ^ (n % 8) + x ^ (((n % 8) * 7) % 8) := by
    unfold e₈
    rw [← pow_mul, xr (n * 7), Nat.mul_mod n 7 8, xr n]
  have yp : e₅ (y ^ n) = 1 + 2 * (y ^ (n % 5) + y ^ (((n % 5) * 4) % 5)) := by
    unfold e₅
    rw [← pow_mul, yr (n * 4), Nat.mul_mod n 4 5, yr n]
  have choices :
    ((n % 8 = 1 ∨ n % 8 = 7) ∧ (n % 5 = 1 ∨ n % 5 = 4)) ∨
      ((n % 8 = 3 ∨ n % 8 = 5) ∧ (n % 5 = 2 ∨ n % 5 = 3)) :=
    (by decide +kernel :
        ∀ u : U,
          chi u = 1 →
            ((u.val.val % 8 = 1 ∨ u.val.val % 8 = 7) ∧
                (u.val.val % 5 = 1 ∨ u.val.val % 5 = 4)) ∨
              ((u.val.val % 8 = 3 ∨ u.val.val % 8 = 5) ∧
                (u.val.val % 5 = 2 ∨ u.val.val % 5 = 3)))
      u hu
  rcases choices with ⟨h, k⟩ | ⟨h, k⟩
  · have xeq : e₈ (x ^ n) = e₈ x := by
      rcases h with h | h <;> rw [xp, h] <;> norm_num [e₈]; ring
    have yeq : e₅ (y ^ n) = e₅ y := by
      rcases k with k | k <;> rw [yp, k] <;> norm_num [e₅]; ring
    exact congrArg₂ (· * ·) xeq yeq
  · have xeq : e₈ (x ^ n) = -e₈ x := by
      rcases h with h | h <;> rw [xp, h] <;> norm_num [e₈] <;>
        linear_combination (x ^ 3 + x) * a
    have yeq : e₅ (y ^ n) = -e₅ y := by
      rcases k with k | k <;> rw [yp, k] <;> norm_num [e₅] <;> linear_combination 2 * ysum
    change e₈ (x ^ n) * e₅ (y ^ n) = _; rw [xeq, yeq, neg_mul_neg]

private noncomputable abbrev L :=
  CyclotomicField 80 ℚ

public local instance conductorEightyCyclotomic :
    IsCyclotomicExtension {80} ℚ (CyclotomicField 80 ℚ) :=
  CyclotomicField.isCyclotomicExtension 80 ℚ

public local instance conductorEightyAbelian : IsAbelianGalois ℚ (CyclotomicField 80 ℚ) :=
  isAbelianGalois {80} ℚ (CyclotomicField 80 ℚ)

private noncomputable abbrev z :=
  zeta 80 ℚ L

private noncomputable abbrev gal : Gal(L/ℚ) ≃* U :=
  autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 80))

private noncomputable abbrev Art : Gal(L/ℚ) →* C4 :=
  chi.comp gal.toMonoidHom

private noncomputable abbrev T :=
  fixedField Art.ker

private noncomputable abbrev sqroot : L :=
  e₈ (z ^ 10) * e₅ (z ^ 16)

private lemma inField : sqroot ^ 2 = 10 ∧ ℚ⟮sqroot⟯ ≤ T ∧ finrank ℚ ℚ⟮sqroot⟯ = 2 := by
  have x : IsPrimitiveRoot (z ^ 10) 8 :=
    (zeta_spec 80 ℚ L).pow (by decide : 0 < 80) (by decide : 80 = 10 * 8)
  have y : IsPrimitiveRoot (z ^ 16) 5 :=
    (zeta_spec 80 ℚ L).pow (by decide : 0 < 80) (by decide : 80 = 16 * 5)
  obtain ⟨sq, stable⟩ := periods x y
  have mem : sqroot ∈ T := by
    rw [IntermediateField.mem_fixedField_iff]; intro σ hσ
    let n := ((gal σ) : ZMod 80).val
    have acts : σ z = z ^ n :=
      autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 80)) σ
    have h := stable (gal σ) hσ
    change e₈ ((z ^ 10) ^ n) * e₅ ((z ^ 16) ^ n) = sqroot at h
    unfold sqroot e₈ e₅; simp only [map_mul, map_add, map_one, map_ofNat, map_pow, acts]
    rw [pow_right_comm z n 10, pow_right_comm z n 16]; exact h
  let f : ℚ[X] := X ^ 2 - C 10; have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have irr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun a eq =>
        (by decide +kernel : ¬IsSquare (10 : ℕ))
          (Rat.isSquare_natCast_iff.mp ⟨a, by simpa [pow_two] using eq.symm⟩))
  have val : aeval sqroot f = 0 := by simp [f, show sqroot ^ 2 = 10 from sq, map_ofNat]
  refine ⟨sq, IntermediateField.adjoin_simple_le_iff.mpr mem, ?_⟩
  rw [adjoin.finrank (show _root_.IsIntegral ℚ sqroot from ⟨f, mon, val⟩), ←
    minpoly.eq_of_irreducible_of_monic irr val mon]
  exact natDegree_X_pow_sub_C _

private lemma galois :
    ∃ e : (T ≃ₐ[ℚ] T) ≃* C4,
      (∀ u : U, e ((gal.symm u).restrictNormal T) = chi u) ∧ finrank ℚ T = 4 := by
  let eq1 := IsGalois.normalAutEquivQuotient Art.ker
  let eq2 := QuotientGroup.quotientKerEquivOfSurjective Art (table.1.comp gal.surjective)
  let e := eq1.symm.trans eq2
  refine
    ⟨e, ?_,
      (IsGalois.card_aut_eq_finrank ℚ T).symm.trans
        ((Nat.card_congr e.toEquiv).trans
          (by change Nat.card (ZMod 4) = 4; rw [Nat.card_zmod]))⟩
  intro u
  have id : eq1.symm ((gal.symm u).restrictNormal T) = QuotientGroup.mk (gal.symm u) :=
    eq1.symm_apply_eq.mpr rfl
  change eq2 (eq1.symm _) = _; rw [id]; change chi (gal (gal.symm u)) = _
  rw [gal.apply_symm_apply]

private lemma realFixed (ι : L →+* ℂ) (x : T) : (ι (x : L)).im = 0 := by
  have hu : gal.symm (-1) ∈ Art.ker := by
    change chi (gal (gal.symm (-1))) = 1
    rw [gal.apply_symm_apply]; exact table.2.2.1
  have fixed : gal.symm (-1) (x : L) = (x : L) :=
    (IntermediateField.mem_fixedField_iff ..).mp x.property _ hu
  let conj := starRingEnd ℂ; let σ := gal.symm (-1)
  have agree : (conj.comp ι).toRatAlgHom = (ι.comp σ.toRingHom).toRatAlgHom := by
    apply ((zeta_spec 80 ℚ L).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]; change conj (ι z) = ι (σ z)
    rw [show σ z = z ^ 79 from
        autEquivPow_symm_apply_zeta L (cyclotomic.irreducible_rat (by decide : 0 < 80))
          (-1),
      map_pow]
    have pp : (ι z) ^ 80 = 1 := by rw [← map_pow, (zeta_spec 80 ℚ L).pow_eq_one, map_one]
    have n : ‖ι z‖ = 1 := by
      have t := congrArg norm pp; rw [norm_pow, norm_one] at t
      exact
        (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
              (by decide : 80 ≠ 0)).mp
          (by simpa using t)
    rw [← Complex.inv_eq_conj n]; symm; apply eq_inv_of_mul_eq_one_left; exact pp
  have cx := DFunLike.congr_fun agree (x : L)
  change conj (ι (x : L)) = ι (gal.symm (-1) (x : L)) at cx; rw [fixed] at cx
  have z := congrArg Complex.im cx; change -(ι (x : L)).im = (ι (x : L)).im at z; linarith

private abbrev primeInt (p : ℕ) :=
  Ideal.span {(p : ℤ)}

private lemma frobOrder {T : Type*} [Field T] [NumberField T] [IsGalois ℚ T] (p : ℕ)
    [Fact p.Prime] (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (primeInt p)]
    (σ : Gal(T/ℚ)) (frob : IsArithFrobAt ℤ σ P) (unr : P.ramificationIdx ℤ = 1) :
    orderOf σ = P.inertiaDeg ℤ := by
  classical
  let G := Gal(T/ℚ); let q := primeInt p; have qm := Int.ideal_span_isMaximal_of_prime p
  let _eightyBaseResidueField := Ideal.Quotient.field q
  let _eightyTopResidueField := Ideal.Quotient.field P
  let _eightyBaseFintype :=
    Fintype.ofEquiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  have nz : P ≠ ⊥ := by
    intro e
    have m : (p : 𝓞 T) ∈ P := by
      have a := (P.over_def q) ▸ (show (p : ℤ) ∈ q from Ideal.mem_span_singleton_self _)
      simpa [Ideal.under_def] using a
    rw [e, Ideal.mem_bot] at m; exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) m
  let _eightyTopFintype := Fintype.ofFinite (𝓞 T ⧸ P)
  let _eightyFrobeniusGroup := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 T) ℚ T
  let g : MulAction.stabilizer G P := ⟨σ, frob.mem_stabilizer⟩
  let D := Ideal.Quotient.stabilizerHom P q G
  let b := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ q) (𝓞 T ⧸ P)
  have eq : D g = b := by
    ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]; have h := frob a; rw [← P.over_def q] at h
    exact (Ideal.Quotient.eq.mpr h).trans (by simp [b, Nat.card_eq_fintype_card])
  have card := Ideal.card_stabilizer_eq (G := G) q P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P G,
    Ideal.inertiaDegIn_eq_inertiaDeg q P G, unr, one_mul] at card
  have le1 : orderOf σ ∣ P.inertiaDeg ℤ := by
    rw [← card,
      show orderOf σ = orderOf g from
        (orderOf_injective _ (Subgroup.subtype_injective _) g)]
    apply orderOf_dvd_natCard
  have le2 := orderOf_map_dvd D g
  rw [eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ←
    Ideal.inertiaDeg_eq_of_isMaximal q P, ←
    show orderOf σ = orderOf g from
      (orderOf_injective _ (Subgroup.subtype_injective _) g)] at le2
  exact Nat.dvd_antisymm le1 le2

private lemma eqP {Ω : Type*} [Field Ω] {N : ℕ} (hn : 0 < N) {z : Ω}
    (hz : IsPrimitiveRoot z N) (a b : ℕ) : z ^ a = z ^ b ↔ (a : ZMod N) = (b : ZMod N) := by
  let u := (hz.isUnit hn.ne').unit
  have p : IsPrimitiveRoot u N := IsPrimitiveRoot.coe_units_iff.mp hz
  rw [ZMod.natCast_eq_natCast_iff, p.eq_orderOf]; change (u : Ω) ^ a = (u : Ω) ^ b ↔ _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq]

private lemma subfieldResidue (T : IntermediateField ℚ L) (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (primeInt p)] (cp : p.Coprime 80) :
    P.ramificationIdx ℤ = 1 ∧
      ∀ k : ℕ,
        P.inertiaDeg ℤ ∣ k ↔
          (gal.symm (ZMod.unitOfCoprime p cp)) ^ k ∈ T.fixingSubgroup := by
  classical
  let ab := IsCyclotomicExtension.isAbelianGalois { 80 } ℚ L
  have ae := IsAbelianGalois.tower_bot ℚ T L; let G := Gal(L/ℚ)
  let inv := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L; let q := primeInt p
  have qm := Int.ideal_span_isMaximal_of_prime p; have pp := (Fact.out : p.Prime)
  let unit := ZMod.unitOfCoprime p cp
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have tq : Q.LiesOver q := Ideal.LiesOver.trans Q P _
  have nz : Q ≠ ⊥ := by
    intro e; have h := Ideal.map_le_of_le_comap (Q.over_def q).le
    rw [e] at h; simp [q, primeInt, Ideal.map_span, NeZero.ne p] at h
  have r :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 80) p L Q
      (pp.coprime_iff_not_dvd.mp cp)
  rw [Ideal.ramificationIdx_tower (R := ℤ) P Q] at r
  have ur :=
    Nat.eq_one_of_dvd_one
      (r ▸ (dvd_mul_right (P.ramificationIdx ℤ) (Q.ramificationIdx (𝓞 T))))
  have ca : Nat.card (ℤ ⧸ q) = p :=
    (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod _)
  obtain ⟨σ, fσ⟩ := IsArithFrobAt.exists_of_isInvariant (R := ℤ) (G := G) (Q := Q)
  let τ := AlgEquiv.restrictNormalHom T σ
  have ξ := (zeta_spec 80 ℚ L).toInteger
  have nn : (80 : 𝓞 L) ∉ Q := by
    intro m
    have h : (80 : ℤ) ∈ q :=
      (Q.over_def q).symm ▸
        (show (80 : ℤ) ∈ Q.under ℤ by simpa [Ideal.under_def] using m)
    apply pp.coprime_iff_not_dvd.mp cp; exact_mod_cast Ideal.mem_span_singleton.mp h
  have act :=
    fσ.apply_of_pow_eq_one (zeta_spec 80 ℚ L).toInteger_isPrimitiveRoot.pow_eq_one nn
  rw [← Q.over_def q, ca] at act; have a : σ z = z ^ p := congrArg Subtype.val act
  have gu : gal σ = unit := by
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (gal σ : ZMod 80)]; change _ = (p : ZMod 80)
    apply (eqP (by decide : 0 < 80) (zeta_spec 80 ℚ L) _ _).mp
    rw [← autEquivPow_spec L (cyclotomic.irreducible_rat (by decide)), a]
  have ft : IsArithFrobAt ℤ τ P := by
    intro x; have h := fσ (algebraMap (𝓞 T) (𝓞 L) x); rw [← Q.over_def q, ca] at h
    rw [← P.over_def q, ca]; rw [Q.over_def P]
    change algebraMap (𝓞 T) (𝓞 L) (τ • x - x ^ p) ∈ Q; rw [map_sub, map_pow]
    have natEq : algebraMap (𝓞 T) (𝓞 L) (τ • x) = σ • algebraMap (𝓞 T) (𝓞 L) x := by
      apply Subtype.ext; exact AlgEquiv.restrictNormal_commutes σ T (x : T)
    rwa [natEq]
  refine ⟨ur, fun k => ?_⟩; rw [← frobOrder p P τ ft ur, orderOf_dvd_iff_pow_eq_one]
  change
    (AlgEquiv.restrictNormalHom T σ) ^ k = 1 ↔ (gal.symm unit) ^ k ∈ T.fixingSubgroup
  rw [← map_pow, ← MonoidHom.mem_ker, T.restrictNormalHom_ker, ← gu, gal.symm_apply_apply]

private lemma good (p : ℕ) [Fact p.Prime] (cp : p.Coprime 80) (P : Ideal (𝓞 T))
    [P.IsMaximal] [P.LiesOver (primeInt p)] :
    let u := ZMod.unitOfCoprime p cp
    P.ramificationIdx ℤ = 1 ∧
      P.inertiaDeg ℤ = orderOf (chi u) ∧
        ((primeInt p).primesOver (𝓞 T)).ncard * P.inertiaDeg ℤ = 4 := by
  classical
  intro u; obtain ⟨ur, h⟩ := subfieldResidue T p P cp
  have ord (k : ℕ) : P.inertiaDeg ℤ ∣ k ↔ orderOf (chi u) ∣ k := by
    rw [h, orderOf_dvd_iff_pow_eq_one]
    change _ ∈ (fixedField Art.ker).fixingSubgroup ↔ _
    rw [fixingSubgroup_fixedField, MonoidHom.mem_ker, map_pow]
    change chi (gal (gal.symm u)) ^ k = 1 ↔ _; rw [gal.apply_symm_apply]
  have fd : P.inertiaDeg ℤ = orderOf (chi u) :=
    Nat.dvd_antisymm ((ord _).mpr dvd_rfl) ((ord _).mp dvd_rfl)
  have _eightyClassAbelian := IsAbelianGalois.tower_bot ℚ T L; let q := primeInt p
  have _eightyPrimeMaximal := Int.ideal_span_isMaximal_of_prime p
  have _eightyDecompositionGroup := IsGaloisGroup.of_isFractionRing Gal(T/ℚ) ℤ (𝓞 T) ℚ T
  have eq :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 T) Gal(T/ℚ)
  obtain ⟨_, _, dim⟩ := galois
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(T/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg q P Gal(T/ℚ), ur, one_mul,
    IsGalois.card_aut_eq_finrank, dim] at eq
  exact ⟨ur, fd, eq⟩

private lemma minimum (k c : ℕ) (hc : c ∣ 80)
    (test : ∀ d, d ∣ 80 → (factors k d ↔ c ∣ d)) :
    sInf {d : ℕ | d ∣ 80 ∧ factors k d} = c := by
  have least : IsLeast {d : ℕ | d ∣ 80 ∧ factors k d} c := by
    refine ⟨⟨hc, (test _ hc).mpr dvd_rfl⟩, ?_⟩; intro d hd
    apply Nat.le_of_dvd _ ((test d hd.1).mp hd.2)
    exact Nat.pos_of_ne_zero (fun z => by have e := hd.1; rw [z] at e; norm_num at e)
  exact least.csInf_eq

private lemma primeWeight (p : ℕ) (h : p.Coprime 80) :
    F p = (chi (ZMod.unitOfCoprime p h)).toAdd := by
  change d₂ p + d₅ p = d₂ (p % 80) + d₅ (p % 80); congr 1
  · unfold d₂; congr 1; apply Fin.ext; change p % 16 = (p % 80) % 16
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 80)]
  · unfold d₅; congr 1; apply Fin.ext; change p % 5 = (p % 80) % 5
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 80)]

/-- **The idelic Artin kernel of a real cyclic quartic of conductor eighty.** Write a
unit as $(-1)^a5^b$ modulo sixteen and $2^c$ modulo five. Its Artin exponent is
$2a+b+c$ modulo four. This surjection has kernel $1,3,9,27,53,71,77,79$ modulo
eighty. Complex conjugation belongs to the kernel, so its fixed field is totally
real. An explicit product of periods of orders eight and five squares to ten
and generates its quadratic subfield. At each prime not dividing eighty the
residue degree is one, two or four according as the exponent is zero, two or
odd; the number of primes above it is four divided by the residue degree.
The three nontrivial characters have conductors eighty, forty and eighty. Using
the conductor–discriminant formula for this real abelian field, its discriminant
is $256000$.

For the idelic interpretation take the usual local cyclotomic reciprocity maps,
with arithmetic Frobenius away from the modulus. Record the finitely supported
valuations and the unit parts at two and five, reduced modulo sixteen and five.
These coordinates are multiplicative. On a principal positive prime its own
valuation is one, its own unit part is one and at every other place the unit
part is the prime itself. Minus one has zero valuations and unit parts minus
one. With these inputs the Artin exponent is the sum of the valuation terms
minus the two unit exponents. At two and five the valuation has coefficient
one from the other prime-power factor; the real place contributes zero. This
homomorphism vanishes on every principal idèle, including negative rationals
and rationals with denominators.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_adelic-recip.html#rmk-cyclotomic-Artin),
§6.4, Proposition 6.4.7 and Remark 6.4.8, and §2.2, Example 2.2.9. The diagonal
quartic quotient and its arithmetic are a specialization. -/
public theorem conductor_eighty_real_quartic_idelic_artin_kernel :
    let t₂ (n : ℕ) : ZMod 4 :=
      (![0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2] : Fin 16 → ZMod 4)
        (Fin.ofNat 16 n)
    let t₅ (n : ℕ) : ZMod 4 := (![0, 0, 1, 3, 2] : Fin 5 → ZMod 4) (Fin.ofNat 5 n)
    let w (p : ℕ) := t₂ p + t₅ p
    let U := (ZMod 80)ˣ
    let B := Multiplicative (ZMod 4)
    ∃ χ : U →* B,
      Function.Surjective χ ∧
        (∀ u : U, (χ u).toAdd = w u.val.val) ∧
          χ (-1) = 1 ∧
            (∀ u : U,
                χ u = 1 ↔ u.val.val ∈ ({ 1, 3, 9, 27, 53, 71, 77, 79 } : Finset ℕ)) ∧
              (∀ a : Fin 2,
                  ∀ b c : Fin 4,
                    ∀ x : U,
                      (x.val.val : ZMod 16) = (-1) ^ a.val * 5 ^ b.val →
                        (x.val.val : ZMod 5) = 2 ^ c.val →
                          (χ x).toAdd = 2 * (a.val : ZMod 4) + b.val + c.val) ∧
                (w 2 = 1 ∧
                    w 5 = 1 ∧
                      ∀ p : ℕ,
                        ∀ h : p.Coprime 80, w p = (χ (ZMod.unitOfCoprime p h)).toAdd) ∧
                  let cond (k : ℕ) :=
                    sInf
                      {d : ℕ |
                        d ∣ 80 ∧ ∀ u : U, u.val.val % d = 1 % d → k • (χ u).toAdd = 0}
                  let K := CyclotomicField 80 ℚ
                  let g :=
                    autEquivPow K (cyclotomic.irreducible_rat (by decide : 0 < 80))
                  let T := fixedField (χ.comp g.toMonoidHom).ker
                  let z := zeta 80 ℚ K
                  let q := ((z ^ 10) + (z ^ 10) ^ 7) * (1 + 2 * ((z ^ 16) + (z ^ 16) ^ 4))
                  cond 1 = 80 ∧
                    cond 2 = 40 ∧
                      cond 3 = 80 ∧
                        (discr T = (cond 1 * cond 2 * cond 3 : ℕ) → discr T = 256000) ∧
                          q ^ 2 = 10 ∧
                            ℚ⟮q⟯ ≤ T ∧
                              finrank ℚ ℚ⟮q⟯ = 2 ∧
                                finrank ℚ T = 4 ∧
                                  (∀ ι : K →+* ℂ, ∀ x : T, (ι (x : K)).im = 0) ∧
                                    (∃ e : (T ≃ₐ[ℚ] T) ≃* B,
                                        ∀ u : U, e ((g.symm u).restrictNormal T) = χ u) ∧
                                      (∀ (p : ℕ) [Fact p.Prime] (_hp : p.Coprime 80)
                                          (P : Ideal (𝓞 T)) [P.IsMaximal]
                                          [P.LiesOver (Ideal.span {(p : ℤ)})],
                                          P.ramificationIdx ℤ = 1 ∧
                                            P.inertiaDeg ℤ =
                                                (if w p = 0 then 1
                                                else if w p = 2 then 2 else 4) ∧
                                              ((Ideal.span {(p : ℤ)}).primesOver
                                                      (𝓞 T)).ncard *
                                                  P.inertiaDeg ℤ =
                                                4) ∧
                                        let I := TopologicalIdeleGroup ℤ ℚ
                                        let j :=
                                          TopologicalIdeleGroup.principalEmbedding ℤ ℚ
                                        ∀ (v : I →* Multiplicative (ℕ →₀ ℤ))
                                          (u₂ : I →* (ZMod 16)ˣ) (u₅ : I →* (ZMod 5)ˣ),
                                          (v (j (-1)) = 1 ∧
                                              u₂ (j (-1)) = -1 ∧ u₅ (j (-1)) = -1) →
                                            (∀ (p : ℕ) (hp : p.Prime),
                                                let x :=
                                                  j
                                                    (Units.mk0 (p : ℚ)
                                                      (by exact_mod_cast hp.ne_zero))
                                                (v x).toAdd = Finsupp.single p 1 ∧
                                                  ((u₂ x).val : ZMod 16) =
                                                      (if p = 2 then 1
                                                      else (p : ZMod 16)) ∧
                                                    ((u₅ x).val : ZMod 5) =
                                                      (if p = 5 then 1
                                                      else (p : ZMod 5))) →
                                              ∃ r : I →* B,
                                                (∀ x : I,
                                                    (r x).toAdd =
                                                      (v x).toAdd.sum
                                                            (fun p e => e • w p) -
                                                          t₂ (u₂ x).val.val -
                                                        t₅ (u₅ x).val.val) ∧
                                                  ∀ a : ℚˣ, r (j a) = 1 := by
  intro t₂ t₅ w U B
  refine
    ⟨chi, table.1, fun _ => rfl, table.2.2.1, table.2.1, table.2.2.2,
      ⟨by decide, by decide, primeWeight⟩, ?_⟩
  intro c K g T z q
  have a : c 1 = 80 := minimum 1 80 dvd_rfl (fun d hd => (conductors d hd).1)
  have b : c 2 = 40 := minimum 2 40 (by decide) (fun d hd => (conductors d hd).2.1)
  have d : c 3 = 80 := minimum 3 80 dvd_rfl (fun d hd => (conductors d hd).2.2)
  obtain ⟨sq, inc, deg⟩ := inField; obtain ⟨e, im, rank⟩ := galois
  refine
    ⟨a, b, d, fun h => by rw [a, b, d] at h; exact h, sq, inc, deg, rank, realFixed,
      ⟨e, im⟩, ?_, ?_⟩
  · intro p _ hp P _ _; obtain ⟨ur, fd, n⟩ := good p hp P; refine ⟨ur, ?_, n⟩
    rw [fd, splitType]
    change
      (if _ then 1 else if _ then 2 else 4) =
        (if F p = 0 then 1 else if F p = 2 then 2 else 4)
    rw [primeWeight p hp]
  · intro I j v u₂ u₅ n pr; have h := principal v u₂ u₅ n pr; exact ⟨_, h.1, h.2⟩


end CyclotomicReciprocity
