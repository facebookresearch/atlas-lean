/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A quintic with three real roots and a four-cycle at two
-/

namespace Polynomial
open IntermediateField Module
open scoped IntermediateField
private noncomputable abbrev q (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 - 6 * X ^ 4 + 3

private abbrev value {R : Type*} [CommRing R] (x : R) :=
  x ^ 5 - 6 * x ^ 4 + 3

private lemma mon {R : Type*} [CommRing R] [Nontrivial R] : (q R).Monic := by
  unfold q
  monicity!

private lemma deg {R : Type*} [CommRing R] [Nontrivial R] : (q R).natDegree = 5 := by
  unfold q; compute_degree!

private lemma irr : Irreducible (q ℚ) := by
  have h : (q ℤ).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
    refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
    · intro n hn; rw [deg] at hn
      interval_cases n <;>
        norm_num [q, Ideal.mem_span_singleton, coeff_sub, coeff_add, coeff_X_pow,
          coeff_ofNat_mul, show (3 : ℤ[X]) = C 3 from (map_ofNat C 3).symm, coeff_C]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [q, coeff_sub, coeff_add, coeff_X_pow, coeff_ofNat_mul,
        show (3 : ℤ[X]) = C 3 from (map_ofNat C 3).symm, coeff_C]
  have ir :=
    h.irreducible
      ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr (by norm_num))
      (mon (R := ℤ)).isPrimitive (deg (R := ℤ) ▸ (by decide : 0 < 5))
  simpa [q] using
    ((mon (R := ℤ)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir

private lemma der :
    {R : Type*} → [CommRing R] → (q R).derivative = X ^ 3 * (5 * X - 24) := by
  intro R _
  simp [q, derivative_sub, derivative_add, derivative_mul, map_ofNat]; ring

private lemma resultantData : (q ℚ).resultant (q ℚ).derivative 5 4 = -53494587 := by
  let f := q ℚ; let g : ℚ[X] := X ^ 3; let h : ℚ[X] := C 5 * (X - C (24 / 5 : ℚ))
  have eq : (q ℚ).derivative = g * h := by
    rw [der]; dsimp [g, h]
    apply Polynomial.funext; intro x
    simp only [eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_ofNat]; ring
  have gd : g.natDegree = 3 := natDegree_X_pow 3
  have hd : h.natDegree = 1 := by dsimp [h]; compute_degree!
  have r := resultant_mul_right f g h 5 (le_of_eq deg); rw [gd, hd] at r
  rw [eq]; change f.resultant (g * h) 5 (3 + 1) = _; rw [r]
  change f.resultant (X ^ 3) 5 3 * f.resultant (C 5 * (X - C (24 / 5 : ℚ))) 5 1 = _
  rw [resultant_X_pow_right _ _ _ (le_of_eq deg), resultant_C_mul_right,
    resultant_X_sub_C_right _ _ _ (le_of_eq deg)]
  norm_num [f, q, coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul]

private lemma disc : (q ℚ).discr = -53494587 := by
  have h :=
    resultant_deriv (f := q ℚ)
      (natDegree_pos_iff_degree_pos.mp (deg (R := ℚ) ▸ (by decide : 0 < 5)))
  rw [deg, mon.leadingCoeff] at h; norm_num at h; exact h.symm.trans resultantData

private lemma reals : Fintype.card ((q ℚ).rootSet ℝ) = 3 := by
  classical
  let f := q ℚ; let g := value (R := ℝ)
  have con : Continuous g := by dsimp [g, value]; fun_prop
  have ev (x : ℝ) : aeval x f = g x := by simp [f, q, g, value, map_ofNat]
  have iv {a b : ℝ} (ab : a < b) (sg : g a < 0 ∧ 0 < g b ∨ g b < 0 ∧ 0 < g a) :
    ∃ x, a < x ∧ x < b ∧ x ∈ f.rootSet ℝ := by
    rcases sg with ⟨n, p⟩ | ⟨n, p⟩
    · obtain ⟨x, h, z⟩ :=
        intermediate_value_Icc ab.le con.continuousOn (Set.mem_Icc.mpr ⟨n.le, p.le⟩)
      exact
        ⟨x, lt_of_le_of_ne h.1 (by rintro rfl; linarith),
          lt_of_le_of_ne h.2 (by rintro rfl; linarith),
          (mem_rootSet_of_ne mon.ne_zero).mpr ((ev x).trans z)⟩
    · obtain ⟨x, h, z⟩ :=
        intermediate_value_Icc' ab.le con.continuousOn (Set.mem_Icc.mpr ⟨n.le, p.le⟩)
      exact
        ⟨x, lt_of_le_of_ne h.1 (by rintro rfl; linarith),
          lt_of_le_of_ne h.2 (by rintro rfl; linarith),
          (mem_rootSet_of_ne mon.ne_zero).mpr ((ev x).trans z)⟩
  obtain ⟨a, a1, a2, ha⟩ := iv (a := -1) (b := 0) (by norm_num) (by norm_num [g, value])
  obtain ⟨b, b1, b2, hb⟩ := iv (a := 0) (b := 1) (by norm_num) (by norm_num [g, value])
  obtain ⟨c, c1, c2, hc⟩ := iv (a := 5) (b := 6) (by norm_num) (by norm_num [g, value])
  let emb : Fin 3 ↪ f.rootSet ℝ :=
    ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], by
      intro i j h; apply_fun Subtype.val at h
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith⟩
  have dc : (f.derivative.rootSet ℝ).toFinset ⊆ ({0, 24 / 5} : Finset ℝ) := by
    intro x hx
    have h := aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.mp hx)
    rw [show f.derivative = X ^ 3 * (5 * X - 24) from der] at h
    simp only [map_mul, map_pow, map_sub, map_ofNat, aeval_X, mul_eq_zero,
      pow_eq_zero_iff (by decide : 3 ≠ 0)] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h.imp_right (fun z => by linarith)
  have ub := Finset.card_le_card dc; rw [Set.toFinset_card] at ub
  have two : ({0, 24 / 5} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  rw [two] at ub; change Fintype.card (f.rootSet ℝ) = 3
  exact
    le_antisymm (by have bnd := f.card_rootSet_le_derivative; omega)
      (by simpa using Fintype.card_le_of_embedding emb)

private lemma permGroup : Nonempty ((q ℚ).Gal ≃* Equiv.Perm (Fin 5)) := by
  classical
  have card : Fintype.card ((q ℚ).rootSet ℂ) = 5 :=
    (card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)).trans deg
  let e := Fintype.equivFinOfCardEq card
  have all :=
    Gal.galActionHom_bijective_of_prime_degree irr
      (deg (R := ℚ) ▸ (by decide : Nat.Prime 5)) (by rw [card, reals])
  exact ⟨(MulEquiv.ofBijective _ all).trans e.permCongrHom⟩

private lemma discriminantRoot {K : Type*} [Field K] [CharZero K] (sp : (q K).Splits) :
    ∃ d : K, d ^ 2 = -660427 := by
  classical
  let f := q K; let φ := algebraMap ℚ K; have fm : (q ℚ).map φ = f := by simp [f, q, φ]
  have sep : f.Separable := fm ▸ irr.separable.map
  have nod : f.roots.Nodup := nodup_roots sep
  have c5 : f.roots.card = 5 := sp.natDegree_eq_card_roots.symm.trans deg
  obtain ⟨a, l, ha, c4⟩ := Multiset.card_eq_succ_iff.mp c5
  obtain ⟨b, m, hb, c3⟩ := Multiset.card_eq_succ_iff.mp c4
  obtain ⟨c, n, hc, c2⟩ := Multiset.card_eq_succ_iff.mp c3
  obtain ⟨d, o, hd, c1⟩ := Multiset.card_eq_succ_iff.mp c2
  obtain ⟨e, he⟩ := Multiset.card_eq_one.mp c1
  have roots : f.roots = a ::ₘ b ::ₘ c ::ₘ d ::ₘ { e } := by
    rw [← ha, ← hb, ← hc, ← hd, he]
  rw [roots] at nod
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or,
    Multiset.nodup_singleton, and_true] at nod
  have res : f.resultant f.derivative 5 4 = -53494587 := by
    have z := congrArg φ resultantData
    rw [← resultant_map_map, ← derivative_map, fm] at z
    simpa only [map_neg, map_ofNat] using z
  have dd : f.derivative.natDegree ≤ 4 := by rw [der]; compute_degree!
  have prod := resultant_eq_prod_eval f f.derivative 4 dd sp
  rw [deg, mon.leadingCoeff, one_pow, one_mul, res] at prod
  let val := fun x : K => ((f.roots.erase x).map (x - ·)).prod
  have valEq (x : K) (hx : x ∈ f.roots) : f.derivative.eval x = val x :=
    sp.eval_root_derivative mon hx
  rw [roots] at prod
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at prod
  have rt (x : K) (hx : x ∈ (a ::ₘ b ::ₘ c ::ₘ d ::ₘ { e } : Multiset K)) : x ∈ f.roots :=
    roots.symm ▸ hx
  rw [valEq a (rt _ (by simp)), valEq b (rt _ (by simp)), valEq c (rt _ (by simp)),
    valEq d (rt _ (by simp)), valEq e (rt _ (by simp))] at prod
  dsimp [val] at prod; rw [roots] at prod; have ab := nod.1.1; have ac := nod.1.2.1
  have ad := nod.1.2.2.1; have ae := nod.1.2.2.2; have bc := nod.2.1.1
  have bd := nod.2.1.2.1; have be := nod.2.1.2.2; have cd := nod.2.2.1.1
  have ce := nod.2.2.1.2; have de := nod.2.2.2
  simp only [Multiset.erase_cons_head, Multiset.erase_cons_tail _ ab,
    Multiset.erase_cons_tail _ ac, Multiset.erase_cons_tail _ ad,
    Multiset.erase_cons_tail _ ae, Multiset.erase_cons_tail _ bc,
    Multiset.erase_cons_tail _ bd, Multiset.erase_cons_tail _ be,
    Multiset.erase_cons_tail _ cd, Multiset.erase_cons_tail _ ce,
    Multiset.erase_cons_tail _ de, Multiset.erase_singleton, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_zero, Multiset.prod_cons,
    Multiset.prod_singleton, Multiset.prod_zero, mul_one] at prod
  let v :=
    (a - b) * (a - c) * (a - d) * (a - e) * (b - c) * (b - d) * (b - e) * (c - d) *
        (c - e) *
      (d - e)
  refine ⟨v / 9, ?_⟩
  have sq : v ^ 2 = -53494587 := by
    rw [prod]; dsimp [v]; simp only [sq]
    rw [show b - a = -(a - b) by abel, show c - a = -(a - c) by abel,
      show c - b = -(b - c) by abel, show d - a = -(a - d) by abel,
      show d - b = -(b - d) by abel, show d - c = -(c - d) by abel,
      show e - a = -(a - e) by abel, show e - b = -(b - e) by abel,
      show e - c = -(c - e) by abel, show e - d = -(d - e) by
    abel]
    simp only [neg_mul, mul_neg, neg_neg]; ac_rfl
  rw [div_pow, sq]; norm_num

private lemma quadDegree {F K : Type*} [Field F] [Field K] [Algebra F K] {n : F} {d : K}
    (eq : d ^ 2 = algebraMap F K n) (no : ∀ x : F, x ^ 2 ≠ n) : finrank F F⟮d⟯ = 2 := by
  let p : F[X] := X ^ 2 - C n; have monic : p.Monic := monic_X_pow_sub_C _ (by decide)
  have ir : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two no
  have ev : aeval d p = 0 := by simp [p, eq]
  rw [adjoin.finrank (show IsIntegral F d from ⟨p, monic, ev⟩), ←
    minpoly.eq_of_irreducible_of_monic ir ev monic]
  exact natDegree_X_pow_sub_C _

private lemma globalData :
    let f := q ℚ
    let K := f.SplittingField
    (∀ x : ℂ, aeval x f = 0 → x ∉ solvableByRad ℚ ℂ) ∧
      ∃ d : K,
        d ^ 2 = -660427 ∧ ∀ L : IntermediateField ℚ K, finrank ℚ L = 2 ↔ L = ℚ⟮d⟯ := by
  intro f K; obtain ⟨e⟩ := permGroup; let _dyadicQuinticGalois : IsGalois ℚ K := ⟨⟩
  constructor
  · intro x hx hr; have sol := isSolvable_gal_of_irreducible hr irr hx
    exact
      Equiv.Perm.not_isSolvable_fin_5
        (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
  · have sp : (q K).Splits := by simpa [f, q, map_ofNat] using SplittingField.splits f
    obtain ⟨d, hd⟩ := discriminantRoot sp
    have d2 : finrank ℚ ℚ⟮d⟯ = 2 :=
      quadDegree (n := (-660427 : ℚ)) (by simpa only [map_neg, map_ofNat] using hd)
        (by intro x h; nlinarith [sq_nonneg x])
    refine ⟨d, hd, ?_⟩; intro L; refine ⟨?_, fun h => h ▸ d2⟩; intro hl
    have same (A : IntermediateField ℚ K) (h : finrank ℚ A = 2) :
      e.mapSubgroup A.fixingSubgroup = alternatingGroup (Fin 5) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two
        ((Subgroup.index_map_equiv A.fixingSubgroup e).trans
          (A.finrank_eq_fixingSubgroup_index.symm.trans h))
    have eq := e.mapSubgroup.injective ((same _ hl).trans (same _ d2).symm)
    simpa only [IsGalois.fixedField_fixingSubgroup] using
      congrArg IntermediateField.fixedField eq

private instance quinticFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private lemma reduction {T : Type*} [Field T] [CharP T 2] : q T = X ^ 5 - 1 := by
  have ch : (2 : T[X]) = 0 := CharP.cast_eq_zero _ 2; dsimp [q]
  linear_combination (-3 * X ^ 4 + 2) * ch

private lemma finiteOrder (n : ℕ) :
    orderOf (ZMod.unitOfCoprime (2 ^ n) ((by decide : Nat.Coprime 2 5).pow_left n)) =
      4 / (Nat.gcd 4 n) := by
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have ord : orderOf u = 4 := by
    change orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)) = 4
    rw [orderOf_eq_iff (by decide : 0 < 4)]; decide +kernel
  have eq :
    ZMod.unitOfCoprime (2 ^ n) ((by decide : Nat.Coprime 2 5).pow_left n) = u ^ n := by
    apply Units.ext; simp [u, ZMod.coe_unitOfCoprime]
  rw [eq, orderOf_pow, ord]

private lemma factors {T : Type*} [Field T] [Fintype T] [DecidableEq T] [CharP T 2]
    (n : ℕ) (size : Fintype.card T = 2 ^ n) :
    q T = (X - 1) * cyclotomic 5 T ∧
      (UniqueFactorizationMonoid.normalizedFactors (cyclotomic 5 T)).toFinset.card =
          Nat.gcd 4 n ∧
        (∀ g : T[X],
          Irreducible g → g ∣ cyclotomic 5 T → g.natDegree = 4 / (Nat.gcd 4 n)) := by
  have cop : Nat.Coprime 2 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [reduction, mul_comm, cyclotomic_prime_mul_X_sub_one]
  · rw [normalizedFactors_cyclotomic_card size cop, finiteOrder]
    change 4 / (4 / (Nat.gcd 4 n)) = _
    exact Nat.div_div_self (Nat.gcd_dvd_left 4 n) (by decide)
  · intro g ir dvd
    rw [natDegree_of_dvd_cyclotomic_of_irreducible size cop dvd ir, finiteOrder]

private lemma residue {T : Type} [Field T] [Fintype T] [CharP T 2] (n : ℕ)
    (size : Fintype.card T = 2 ^ n) :
    let f := q T
    let K := f.SplittingField
    f.Separable ∧
      finrank T K = 4 / (Nat.gcd 4 n) ∧
        IsCyclic f.Gal ∧
          ∃ b : ZMod 5 ≃ f.rootSet K,
            ∀ j,
              (FiniteField.frobeniusAlgEquivOfAlgebraic T K) (b j).val =
                (b (((2 ^ n : ℕ) : ZMod 5) * j)).val := by
  classical
  intro f K; have ch : (2 : T) = 0 := CharP.cast_eq_zero _ 2
  have five : (5 : T) ≠ 0 := by
    rw [show (5 : T) = 1 by linear_combination 2 * ch]
    exact one_ne_zero
  have sep : f.Separable := by
    rw [show f = X ^ 5 - 1 from reduction]
    exact X_pow_sub_one_separable_iff.mpr five
  have split : ((q T).map (algebraMap T K)).Splits := SplittingField.splits f
  have count : Fintype.card (f.rootSet K) = 5 :=
    (card_rootSet_eq_natDegree sep split).trans deg
  have mem (x : K) : x ∈ f.rootSet K ↔ x ^ 5 = 1 := by
    rw [mem_rootSet_of_ne mon.ne_zero, reduction]; simp [sub_eq_zero]
  obtain ⟨x, ne⟩ : ∃ x : f.rootSet K, x.val ≠ 1 := by
    by_contra! h
    have sub : Subsingleton (f.rootSet K) :=
      ⟨fun a b => Subtype.ext ((h a).trans (h b).symm)⟩
    have le := Fintype.card_le_one_iff.mpr sub.elim; omega
  let z := x.val; have pow : z ^ 5 = 1 := (mem _).mp x.prop
  have prim : IsPrimitiveRoot z 5 := (orderOf_eq_prime pow ne) ▸ IsPrimitiveRoot.orderOf z
  let b : ZMod 5 → f.rootSet K := fun j =>
    ⟨z ^ j.val, (mem _).mpr (by rw [← pow_mul, mul_comm, pow_mul, pow, one_pow])⟩
  have bi : Function.Injective b := fun i j e =>
    ZMod.val_injective _ (prim.pow_inj i.val_lt j.val_lt (congrArg Subtype.val e))
  have onto : Function.Surjective b :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨bi, by rw [count, ZMod.card]⟩ |>.2
  have gen : Algebra.adjoin T { z } = ⊤ := by
    rw [← top_le_iff, ← SplittingField.adjoin_rootSet f]; apply Algebra.adjoin_le
    intro a ha; obtain ⟨j, eq⟩ := onto ⟨a, ha⟩
    have ze : z ^ j.val = a := congrArg Subtype.val eq; rw [← ze]
    exact (Algebra.adjoin T { z }).pow_mem (Algebra.self_mem_adjoin_singleton T z) j.val
  have iz := Algebra.IsIntegral.isIntegral (R := T) z
  let pb := PowerBasis.ofAdjoinEqTop' iz gen
  have eqz : pb.gen = z := PowerBasis.ofAdjoinEqTop'_gen ..
  have hd :=
    natDegree_of_dvd_cyclotomic_of_irreducible size (by decide : Nat.Coprime 2 5)
      (minpoly.dvd T z
        (by
          rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
          exact prim.isRoot_cyclotomic (by decide)))
      (minpoly.irreducible iz)
  refine
    ⟨sep, ?_, inferInstanceAs (IsCyclic (K ≃ₐ[T] K)), Equiv.ofBijective b ⟨bi, onto⟩, ?_⟩
  · rw [pb.finrank, ← pb.natDegree_minpoly, eqz, hd, finiteOrder]
  · intro j; change (z ^ j.val) ^ Fintype.card T = z ^ (_ * j).val
    rw [size, ZMod.val_mul, ZMod.val_natCast, ← pow_mul]
    apply (prim.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mpr
    rw [← prim.eq_orderOf]; change _ % 5 = _; simp [Nat.mul_mod, mul_comm]

private abbrev Q2 :=
  ℚ_[2]

private abbrev B :=
  ZMod 2

private noncomputable abbrev L2 :=
  (q Q2).SplittingField

private noncomputable abbrev R2 :=
  (q B).SplittingField

private abbrev unr (L : Type) [Field L] [Algebra Q2 L] : Prop :=
  letI _quinticIntegerScalars : Algebra ℤ_[2] L :=
    ((algebraMap Q2 L).comp (algebraMap ℤ_[2] Q2)).toAlgebra
  Algebra.Unramified ℤ_[2] (integralClosure ℤ_[2] L)

private lemma nonsquareTwo (x : Q2) : x ^ 2 ≠ -660427 := by
  intro e; have bound : ‖(-660427 : Q2)‖ ≤ 1 := PadicInt.norm_le_one (-660427 : ℤ_[2])
  rw [← e, norm_pow] at bound; have le : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  let u : ℤ_[2] := ⟨x, le⟩; have eq : u ^ 2 = -660427 := Subtype.ext e
  let π : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3; have red := congrArg π eq
  rw [map_pow, map_neg, map_ofNat] at red
  exact (by decide +kernel : ∀ y : ZMod 8, y ^ 2 ≠ -660427) _ red

private abbrev respects {f : Q2[X]} {g : B[X]} (e : f.Gal ≃* g.Gal)
    (b : g.rootSet g.SplittingField ≃ f.rootSet f.SplittingField) :=
  ∀ (h : f.Gal) (x y : g.rootSet g.SplittingField),
    h (b x).val = (b y).val ↔ (e h) x.val = y.val

private abbrev liftRule :=
  ∀ (p : ℤ[X]) (f : Q2[X]) (g : B[X]),
    p.Monic →
      f = p.map (Int.castRingHom Q2) →
        g = p.map (Int.castRingHom B) →
          g.Separable →
            unr f.SplittingField ∧
              (∀ M : IntermediateField Q2 f.SplittingField, unr M) ∧
                ∃ e : f.Gal ≃* g.Gal,
                  ∃ b : g.rootSet g.SplittingField ≃ f.rootSet f.SplittingField,
                    respects e b

private lemma localData (lift : liftRule) :
    let f := q Q2
    let g := q B
    let fr := FiniteField.frobeniusAlgEquivOfAlgebraic B R2
    unr L2 ∧
      finrank Q2 L2 = 4 ∧
        IsCyclic f.Gal ∧
          (∃ e : f.Gal ≃* g.Gal, ∃ b : g.rootSet R2 ≃ f.rootSet L2, respects e b) ∧
            (∀ (e : f.Gal ≃* g.Gal) (b : g.rootSet R2 ≃ f.rootSet L2),
                respects e b →
                  orderOf (e.symm fr) = 4 ∧
                    ∃ label : ZMod 5 ≃ f.rootSet L2,
                      ∀ j, (e.symm fr) (label j).val = (label (2 * j)).val) ∧
              (∃ d : L2,
                d ^ 2 = -660427 ∧
                  unr Q2⟮d⟯ ∧
                    (∀ M : IntermediateField Q2 L2, finrank Q2 M = 2 ↔ M = Q2⟮d⟯) ∧
                      (∀ a : L2, a ^ 2 = -660427 → Q2⟮a⟯ = Q2⟮d⟯)) := by
  intro f g fr; obtain ⟨sep, rank, cyc, lbl, acts⟩ := residue (T := B) 1 (by decide)
  have dim : finrank B R2 = 4 := rank
  obtain ⟨un, unsub, iso, cmp, hcmp⟩ :=
    lift (q ℤ) f g mon (by simp [f, q]) (by simp [g, q]) sep
  let _dyadicFiveLocalGalois : IsGalois Q2 L2 := ⟨⟩
  let _dyadicFiveResidueGalois : IsGalois B R2 :=
    IsGalois.of_separable_splitting_field sep
  have span := Nat.card_congr iso.toEquiv
  change Nat.card (L2 ≃ₐ[Q2] L2) = Nat.card (R2 ≃ₐ[B] R2) at span
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, dim] at span
  let _dyadicFiveLocalCyclic : IsCyclic (L2 ≃ₐ[Q2] L2) :=
    isCyclic_of_surjective iso.symm.toMonoidHom iso.symm.surjective
  refine ⟨un, span, _dyadicFiveLocalCyclic, ⟨iso, cmp, hcmp⟩, ?_, ?_⟩
  · intro e b hb; let fg : g.Gal := fr
    have efg : e (e.symm fg) = fg := e.apply_symm_apply fg
    refine ⟨?_, lbl.trans b, ?_⟩
    · change orderOf (e.symm fg) = 4
      exact
        (orderOf_injective e.symm.toMonoidHom e.symm.injective fg).trans
          ((FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic B R2).trans dim)
    · intro j; apply (hb (e.symm fg) (lbl j) (lbl (2 * j))).mpr
      exact (congrArg (fun h : g.Gal => h (lbl j).val) efg).trans (acts j)
  · have sp : (q L2).Splits := by simpa [f, q, map_ofNat] using SplittingField.splits f
    obtain ⟨d, hd⟩ := discriminantRoot sp
    have d2 : finrank Q2 Q2⟮d⟯ = 2 :=
      quadDegree (n := (-660427 : Q2)) (by simpa only [map_neg, map_ofNat] using hd)
        nonsquareTwo
    refine ⟨d, hd, unsub _, ?_, ?_⟩
    · intro M; refine ⟨?_, fun h => h ▸ d2⟩; intro hm
      have eq : M.fixingSubgroup = (Q2⟮d⟯).fixingSubgroup :=
        (IsCyclic.subgroup_eq_iff_index_eq ..).mpr
          (M.finrank_eq_fixingSubgroup_index.symm.trans
            (hm.trans (d2.symm.trans (Q2⟮d⟯).finrank_eq_fixingSubgroup_index)))
      simpa only [IsGalois.fixedField_fixingSubgroup] using
        congrArg IntermediateField.fixedField eq
    · intro a ha
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hd.symm) with rfl | eq
      · rfl
      · rw [eq]; apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
        · exact (Q2⟮d⟯).neg_mem (mem_adjoin_simple_self Q2 d)
        · simpa only [neg_neg] using (Q2⟮-d⟯).neg_mem (mem_adjoin_simple_self Q2 (-d))

private lemma residueQuartic : Irreducible (cyclotomic 5 B) := by
  apply
    irreducible_of_dvd_cyclotomic_of_natDegree (f := 1) (p := 2)
      (by decide : Fintype.card B = 2 ^ 1) (by decide : Nat.Coprime 2 5) (dvd_refl _)
  rw [natDegree_cyclotomic, finiteOrder]; decide

private lemma embedGlobal : Nonempty ((q ℚ).SplittingField →ₐ[ℚ] L2) := by
  have s : (q L2).Splits := by simpa [q, map_ofNat] using SplittingField.splits (q Q2)
  exact ⟨SplittingField.lift (q ℚ) (by simpa [q, map_ofNat] using s)⟩

/-- **A nonsolvable quintic with unramified quartic splitting field at two.**
The polynomial $X^5-6X^4+3$ is Eisenstein at three and has exactly three real roots.
Complex conjugation exchanges the other two roots; the global group is the symmetric
group on five letters, and no root can be obtained by radicals over the rationals.
The polynomial discriminant is $-3^4\cdot271\cdot2437$. The unique quadratic field
in the splitting field is generated by a square root of $-660427$.

At two the reduction is the product of a linear factor and the irreducible fifth
cyclotomic polynomial. Over the field with $2^r$ elements the cyclotomic factor has
$\gcd(4,r)$ irreducible factors, each of degree $4/\gcd(4,r)$; the splitting field
has that degree and cyclic group. For the local-field conclusion use the standard
Hensel comparison for a monic integral polynomial with separable reduction at two:
the splitting field and its subextensions are unramified, and reduction identifies
the two Galois groups and their actions on the roots. Here unramified means that the
integral closure of the dyadic integers is unramified over them. Under this comparison
the local splitting field is cyclic of degree four. Arithmetic Frobenius fixes one
root and cycles the other four; on indices modulo five it acts by multiplication by
two. Under any embedding of the global splitting field into the local one, adjoining
the image of the global square root to the dyadic field gives its unique quadratic
subfield. It is unramified and is genuinely quadratic, since $-660427$ is not a square
modulo eight.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
version 5.10, Exercise A-35, p. 125, with its solution on p. 139, and Proposition 4.16,
p. 52. The discriminant, dyadic comparison and extension-degree formulas are deductions.
-/
public theorem three_real_root_quintic_and_fourfold_dyadic_frobenius :
    let f (T : Type) [Field T] : T[X] := X ^ 5 - 6 * X ^ 4 + 3
    let B := ZMod 2
    let Q := ℚ_[2]
    let G := (f ℚ).SplittingField
    let L := (f Q).SplittingField
    let R := (f B).SplittingField
    let U (A : Type) [Field A] [Algebra Q A] : Prop :=
      letI _quinticPublicIntegerScalars : Algebra ℤ_[2] A :=
        ((algebraMap Q A).comp (algebraMap ℤ_[2] Q)).toAlgebra
      Algebra.Unramified ℤ_[2] (integralClosure ℤ_[2] A)
    let compare {p : Q[X]} {t : B[X]} (e : p.Gal ≃* t.Gal)
      (b : t.rootSet t.SplittingField ≃ p.rootSet p.SplittingField) : Prop :=
      ∀ h : p.Gal,
        ∀ x y : t.rootSet t.SplittingField, h (b x).val = (b y).val ↔ (e h) x.val = y.val
    Irreducible (f ℚ) ∧
      Fintype.card ((f ℚ).rootSet ℝ) = 3 ∧
        Nonempty ((f ℚ).Gal ≃* Equiv.Perm (Fin 5)) ∧
          (∀ x : ℂ, aeval x (f ℚ) = 0 → x ∉ solvableByRad ℚ ℂ) ∧
            (f ℚ).discr = -(3 ^ 4 * 271 * 2437) ∧
              Irreducible (cyclotomic 5 B) ∧
                (∀ (T : Type) [Field T] [Fintype T] [DecidableEq T] [CharP T 2] (r : ℕ),
                    Fintype.card T = 2 ^ r →
                      f T = (X - 1) * cyclotomic 5 T ∧
                        (UniqueFactorizationMonoid.normalizedFactors
                                (cyclotomic 5 T)).toFinset.card =
                            Nat.gcd 4 r ∧
                          (∀ g : T[X],
                              Irreducible g →
                                g ∣ cyclotomic 5 T → g.natDegree = 4 / (Nat.gcd 4 r)) ∧
                            finrank T (f T).SplittingField = 4 / (Nat.gcd 4 r) ∧
                              IsCyclic (f T).Gal) ∧
                  ∃ d : G,
                    d ^ 2 = -660427 ∧
                      (∀ M : IntermediateField ℚ G, finrank ℚ M = 2 ↔ M = ℚ⟮d⟯) ∧
                        Nonempty (G →ₐ[ℚ] L) ∧
                          ((∀ (h : ℤ[X]) (p : Q[X]) (t : B[X]),
                              h.Monic →
                                p = h.map (Int.castRingHom Q) →
                                  t = h.map (Int.castRingHom B) →
                                    t.Separable →
                                      U p.SplittingField ∧
                                        (∀ M : IntermediateField Q p.SplittingField,
                                            U M) ∧
                                          ∃ e : p.Gal ≃* t.Gal,
                                            ∃ b :
                                              t.rootSet t.SplittingField ≃
                                                p.rootSet p.SplittingField,
                                              compare e b) →
                            U L ∧
                              finrank Q L = 4 ∧
                                IsCyclic (f Q).Gal ∧
                                  (∃ e : (f Q).Gal ≃* (f B).Gal,
                                      ∃ b : (f B).rootSet R ≃ (f Q).rootSet L,
                                        compare e b) ∧
                                    (∀ (e : (f Q).Gal ≃* (f B).Gal)
                                        (b : (f B).rootSet R ≃ (f Q).rootSet L),
                                        compare e b →
                                          let fr :=
                                            e.symm
                                              (FiniteField.frobeniusAlgEquivOfAlgebraic B
                                                R)
                                          orderOf fr = 4 ∧
                                            ∃ label : ZMod 5 ≃ (f Q).rootSet L,
                                              ∀ j,
                                                fr (label j).val = (label (2 * j)).val) ∧
                                      ∃ w : L,
                                        w ^ 2 = -660427 ∧
                                          U Q⟮w⟯ ∧
                                            (∀ M : IntermediateField Q L,
                                                finrank Q M = 2 ↔ M = Q⟮w⟯) ∧
                                              ∀ j : G →ₐ[ℚ] L, Q⟮j d⟯ = Q⟮w⟯) := by
  intro f B Q G L R U compare; obtain ⟨nonsol, d, ds, unique⟩ := globalData
  refine
    ⟨irr, reals, permGroup, nonsol, disc.trans (by norm_num), residueQuartic, ?_, d, ds,
      unique, embedGlobal, ?_⟩
  · intro T _ _ _ _ r size; obtain ⟨p, num, gr⟩ := factors r size
    obtain ⟨_, dim, cyc, _⟩ := residue r size; exact ⟨p, num, gr, dim, cyc⟩
  · intro lift; obtain ⟨u, dim, cyc, equiv, gen, w, ws, uq, un, all⟩ := localData lift
    exact
      ⟨u, dim, cyc, equiv, gen, w, ws, uq, un, fun j =>
        all _ (by rw [← map_pow, ds, map_neg, map_ofNat])⟩


end Polynomial
