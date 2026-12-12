/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MathlibExt.FieldTheory.SolvableByRadicals
import MathlibExt.GroupTheory.SpecificGroups.OrderTen
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# The dihedral group criterion for quintic trinomials

## References

* J. S. Milne, *Fields and Galois Theory*, Exercise 4-7 and its solution.
-/
namespace Polynomial
open Module Equiv Subgroup Matrix
open scoped BigOperators
noncomputable section
private abbrev P :=
  Equiv.Perm (Fin 5)

private abbrev Alt :=
  alternatingGroup (Fin 5)

private abbrev D :=
  DihedralGroup 5

private abbrev f (a b : ℚ) : ℚ[X] :=
  X ^ 5 + C a * X + C b

private lemma deg (a b : ℚ) : (f a b).natDegree = 5 := by dsimp [f]; compute_degree!

private lemma mon (a b : ℚ) : (f a b).Monic := by dsimp [f]; monicity!

private lemma galDvd (g : ℚ[X]) : Nat.card g.Gal ∣ g.natDegree.factorial := by
  let fs : Fact ((g.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have d := card_dvd_of_injective (Gal.galActionHom g ℂ) (Gal.galActionHom_injective g ℂ)
  rw [Nat.card_perm] at d
  exact d.trans (Nat.factorial_dvd_factorial (g.ncard_rootSet_le ℂ))

private lemma irOfFive (a b : ℚ) (h : 5 ∣ Nat.card (f a b).Gal) : Irreducible (f a b) := by
  apply (mon a b).irreducible_iff_natDegree'.mpr
  refine ⟨fun e => by have d := deg a b; simp [e] at d, ?_⟩
  intro u v mu mv eq dv
  have d := mu.natDegree_mul mv; rw [eq, deg] at d; rw [Finset.mem_Ioc, deg] at dv
  have hu : u.natDegree < 5 := by omega
  have hv : v.natDegree < 5 := by omega
  rw [← eq] at h
  have divides :=
    h.trans
      (card_dvd_of_injective (Gal.restrictProd u v) (Gal.restrictProd_injective u v))
  rw [Nat.card_prod] at divides
  rcases (by decide : Nat.Prime 5).dvd_mul.mp divides with l | l
  · exact (by decide : Nat.Prime 5).dvd_factorial.mp (l.trans (galDvd u)) |>.not_gt hu
  · exact (by decide : Nat.Prime 5).dvd_factorial.mp (l.trans (galDvd v)) |>.not_gt hv

private lemma evenCard (a b : ℚ) (ir : Irreducible (f a b)) : 2 ∣ Nat.card (f a b).Gal := by
  classical
  let g := f a b; let fs : Fact ((g.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have d1 : g.derivative = C 5 * X ^ 4 + C a := by
    norm_num [g, f, derivative_add, derivative_mul, derivative_X_pow, C_ofNat]
  have d2 : g.derivative.derivative = C 20 * X ^ 3 := by
    rw [d1]
    norm_num [derivative_add, derivative_mul, derivative_X_pow, C_ofNat]; ring
  have single : Subsingleton (g.derivative.derivative.rootSet ℝ) :=
    ⟨by
      intro x y; apply Subtype.ext; have X := aeval_eq_zero_of_mem_rootSet x.prop
      have Y := aeval_eq_zero_of_mem_rootSet y.prop
      change (aeval (x.val : ℝ)) (g.derivative.derivative) = 0 at X
      change (aeval (y.val : ℝ)) (g.derivative.derivative) = 0 at Y
      simp only [d2] at X Y; norm_num [map_ofNat] at X Y; exact X.trans Y.symm⟩
  have small := Fintype.card_le_one_iff_subsingleton.mpr single
  have low := card_rootSet_le_derivative g
  have low' := card_rootSet_le_derivative g.derivative
  let c := Gal.restrict g ℂ (Complex.conjAe.restrictScalars ℚ)
  have nc : c ≠ 1 := by
    intro e; have count := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv g
    change _ = _ + (Gal.galActionHom g ℂ c).support.card at count
    rw [e, map_one, Equiv.Perm.support_one, Finset.card_empty, add_zero] at count
    simp only [Set.toFinset_card] at count
    have hC : Fintype.card (g.rootSet ℂ) = 5 :=
      (card_rootSet_eq_natDegree ir.separable
            (IsAlgClosed.splits _ : (g.map (algebraMap ℚ ℂ)).Splits)).trans
        (deg a b)
    omega
  have pow : c ^ 2 = 1 := by
    dsimp only [c]
    rw [← map_pow,
      show (Complex.conjAe.restrictScalars ℚ) ^ 2 = 1 from AlgEquiv.ext Complex.conj_conj,
      map_one]
  have e := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one pow)
  exact (e.resolve_left (mt orderOf_eq_one_iff.mp nc)) ▸ orderOf_dvd_natCard c

private lemma solD : Group.IsSolvable D := by
  let r : Multiplicative (ZMod 5) →* D :=
    { toFun := fun i => .r i.toAdd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let t : D →* Multiplicative (ZMod 2) :=
    { toFun := fun g =>
        match g with
        | .r _ => 1
        | .sr _ => Multiplicative.ofAdd 1
      map_one' := rfl
      map_mul' := by
        rintro (i | i) (j | j) <;>
          first
          | rfl
          | exact (by decide : (0 : ZMod 2) = 1 + 1) }
  apply Group.isSolvable_of_ker_le_range r t; rintro (i | i) h
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) h)

private lemma noTen (σ : P) : orderOf σ ≠ 10 := by
  intro h
  have only (n : ℕ) (hn : n ∈ σ.cycleType) : n = 2 ∨ n = 5 := by
    have d := Equiv.Perm.dvd_of_mem_cycleType hn; rw [h] at d
    have ub := (Multiset.le_sum_of_mem hn).trans σ.sum_cycleType_le
    rw [Fintype.card_fin] at ub
    have lb := Equiv.Perm.two_le_of_mem_cycleType hn; interval_cases n <;> norm_num at *
  by_cases five : 5 ∈ σ.cycleType
  · have s :=
      Equiv.Perm.cycleType_of_card_le_mem_cycleType_add_two
        (by decide : Fintype.card (Fin 5) < 5 + 2) five
    have d := σ.lcm_cycleType; rw [s, h] at d; norm_num at d
  · have d : σ.cycleType.lcm ∣ 2 :=
      Multiset.lcm_dvd.mpr
        (fun n hn => by rw [(only n hn).resolve_right (fun e => five (e ▸ hn))])
    rw [σ.lcm_cycleType, h] at d; norm_num at d

private lemma size (H : Subgroup P) (ev : H ≤ Alt) (sol : Group.IsSolvable H)
    (ten : 10 ∣ Nat.card H) : Nat.card H = 10 := by
  classical
  let J := H.subgroupOf Alt; let e : J ≃* H := subgroupOfEquivOfLe ev
  have c : Nat.card J = Nat.card H := Nat.card_congr e.toEquiv
  let si := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have cA : Nat.card Alt = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have nTop : J ≠ ⊤ := by
    intro j
    have sur : Function.Surjective J.subtype := by
      intro x
      exact ⟨⟨x, j ▸ mem_top x⟩, rfl⟩
    let solJ := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    let solA := Group.isSolvable_of_surjective (f := J.subtype) sur
    have ss :=
      Group.isSolvable_of_ker_le_range Alt.subtype (Equiv.Perm.sign : P →* ℤˣ)
        (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)
    exact Equiv.Perm.not_isSolvable_fin_5 ss
  have core := IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore
  have small := J.index_normalCore_le_factorial_index
  rw [core.resolve_right (fun e => nTop (top_unique (e ▸ J.normalCore_le))),
    Subgroup.index_bot, cA] at small
  have idx : 5 ≤ J.index := by
    by_contra! h
    have v := Nat.factorial_le (show J.index ≤ 4 by omega); norm_num at v; omega
  have ord := J.index_mul_card; rw [c, cA] at ord; obtain ⟨k, hk⟩ := ten
  have ub : 5 * Nat.card H ≤ 60 := ord ▸ Nat.mul_le_mul_right (Nat.card H) idx
  have pos : 0 < Nat.card H := Nat.card_pos; omega

private lemma evenOfTen (H : Subgroup P) (c : Nat.card H = 10) (e : D ≃* H) : H ≤ Alt := by
  classical
  intro v hv; rw [Equiv.Perm.mem_alternatingGroup]
  obtain ⟨g, eq⟩ := e.surjective (⟨v, hv⟩ : H)
  let phi := H.subtype.comp e.toMonoidHom; have vv : phi g = v := congrArg Subtype.val eq
  cases g with
  | r
    i =>
    have h5 : v ^ 5 = 1 := by
      rw [← vv, ← map_pow,
        show (DihedralGroup.r i : D) ^ 5 = 1 from
          (by decide +kernel : ∀ i : ZMod 5, (DihedralGroup.r i : D) ^ 5 = 1) i,
        map_one]
    have z := congrArg Equiv.Perm.sign h5; rw [map_pow, map_one] at z
    exact
      (Int.units_eq_one_or v.sign).resolve_right (fun e => by rw [e] at z; norm_num at z)
  | sr i =>
    by_contra n
    have h2 : v ^ 2 = 1 := by
      rw [← vv, ← map_pow, ← DihedralGroup.orderOf_sr i, pow_orderOf_eq_one, map_one]
    have sign := Equiv.Perm.sign_of_pow_two_eq_one h2
    rw [v.card_fixedPoints, Fintype.card_fin] at sign
    have ub := v.sum_cycleType_le; rw [Fintype.card_fin] at ub
    have even := Equiv.Perm.two_dvd_card_support h2; rw [← v.sum_cycleType] at even
    have two : v.cycleType.sum = 2 := by interval_cases w : v.cycleType.sum <;> simp_all
    have sw := Equiv.Perm.card_support_eq_two.mp (v.sum_cycleType ▸ two)
    have top :=
      Equiv.Perm.subgroup_eq_top_of_swap_mem (H := H) (by decide)
        (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, c]; decide) hv sw
    have ch : Nat.card H = 120 :=
      (Nat.card_congr (MulEquiv.subgroupCongr top).toEquiv).trans
        ((Nat.card_congr (Subgroup.topEquiv (G := P)).toEquiv).trans
          (by rw [Nat.card_perm, Nat.card_fin]; decide))
    omega

private lemma discrFive {L : Type*} [Field L] [CharZero L] (a b : L) (v : Fin 5 → L)
    (h : X ^ 5 + C a * X + C b = ∏ i : Fin 5, (X - C (v i))) :
    (Matrix.vandermonde v).det ^ 2 = 256 * a ^ 5 + 3125 * b ^ 4 := by
  let G (n : ℕ) := ∑ i : Fin 5, v i ^ n
  let E1 := v 0 + v 1 + v 2 + v 3 + v 4
  let E2 :=
    v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 0 * v 4 + v 1 * v 2 + v 1 * v 3 + v 1 * v 4 +
          v 2 * v 3 +
        v 2 * v 4 +
      v 3 * v 4
  let E3 :=
    v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 1 * v 4 + v 0 * v 2 * v 3 +
                v 0 * v 2 * v 4 +
              v 0 * v 3 * v 4 +
            v 1 * v 2 * v 3 +
          v 1 * v 2 * v 4 +
        v 1 * v 3 * v 4 +
      v 2 * v 3 * v 4
  let E4 :=
    v 0 * v 1 * v 2 * v 3 + v 0 * v 1 * v 2 * v 4 + v 0 * v 1 * v 3 * v 4 +
        v 0 * v 2 * v 3 * v 4 +
      v 1 * v 2 * v 3 * v 4
  let E5 := v 0 * v 1 * v 2 * v 3 * v 4
  have poly :
    (X ^ 5 + C a * X + C b : L[X]) =
      X ^ 5 - C E1 * X ^ 4 + C E2 * X ^ 3 - C E3 * X ^ 2 + C E4 * X - C E5 :=
    by rw [h]; simp [Fin.prod_univ_succ, E1, E2, E3, E4, E5]; ring
  have co (n : ℕ) := congrArg (fun p : L[X] => p.coeff n) poly
  have es : E1 = 0 ∧ E2 = 0 ∧ E3 = 0 ∧ E4 = a := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have H := co 4; norm_num [coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at H
      linear_combination H
    · have H := co 3; norm_num [coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at H
      linear_combination -H
    · have H := co 2; norm_num [coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at H
      linear_combination H
    · have H := co 1; norm_num [coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at H
      linear_combination -H
  have g0 : G 0 = 5 := by simp [G]
  have g1 : G 1 = 0 := by
    have eq : G 1 = E1 := by simp [G, E1, Fin.sum_univ_succ]; ring
    exact eq.trans es.1
  have g2 : G 2 = 0 := by
    calc
      _ = E1 ^ 2 - 2 * E2 := by simp [G, E1, E2, Fin.sum_univ_succ]; ring
      _ = _ := by rw [es.1, es.2.1]; ring
  have g3 : G 3 = 0 := by
    calc
      _ = E1 ^ 3 - 3 * E1 * E2 + 3 * E3 := by
        simp [G, E1, E2, E3, Fin.sum_univ_succ]
        ring
      _ = _ := by rw [es.1, es.2.2.1]; ring
  have g4 : G 4 = -4 * a := by
    calc
      _ = E1 ^ 4 - 4 * E1 ^ 2 * E2 + 2 * E2 ^ 2 + 4 * E1 * E3 - 4 * E4 := by
        simp [G, E1, E2, E3, E4, Fin.sum_univ_succ]; ring
      _ = _ := by rw [es.1, es.2.1, es.2.2.2]; ring
  have root (i : Fin 5) : v i ^ 5 + a * v i + b = 0 := by
    have eq := congrArg (eval (v i)) h
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_prod] at eq
    exact eq.trans (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have powers (k : ℕ) : G (k + 5) = -a * G (k + 1) - b * G k := by
    dsimp only [G]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [pow_add, pow_succ]
    linear_combination (v i) ^ k * root i
  have g5 := powers 0; have g6 := powers 1; have g7 := powers 2; have g8 := powers 3
  norm_num only [Nat.reduceAdd, g0, g1, g2, g3, g4, zero_mul, mul_zero, zero_sub,
    sub_zero] at g5 g6 g7 g8
  let M : Matrix (Fin 5) (Fin 5) L :=
    !![5, 0, 0, 0, -4 * a;
      0, 0, 0, -4 * a, -5 * b;
      0, 0, -4 * a, -5 * b, 0;
      0, -4 * a, -5 * b, 0, 0;
      -4 * a, -5 * b, 0, 0, 4 * a ^ 2]
  have gram : (Matrix.vandermonde v).transpose * Matrix.vandermonde v = M := by
    ext i j
    change (∑ k : Fin 5, v k ^ i.val * v k ^ j.val) = M i j; simp only [← pow_add]
    change G (i.val + j.val) = _
    fin_cases i <;> fin_cases j <;> norm_num [M, g0, g1, g2, g3, g4, g5, g6, g7, g8] <;>
      ring
  calc
    _ = ((Matrix.vandermonde v).transpose * Matrix.vandermonde v).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
    _ = _ := by
      rw [gram]
      norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix,
        Fin.succAbove, Fin.reduceFinMk]
      ring

private lemma rootsProd (a b : ℚ) (ir : Irreducible (f a b)) :
    let g := f a b
    let K := g.SplittingField
    ∃ e : Fin 5 ≃ g.rootSet K,
      g.map (algebraMap ℚ K) = ∏ i : Fin 5, (X - C ((e i).val)) := by
  classical
  intro g K; have s := SplittingField.splits g
  let e :=
    (Fintype.equivFinOfCardEq
        ((card_rootSet_eq_natDegree ir.separable s).trans (deg a b))).symm
  refine ⟨e, ?_⟩
  let R := (g.map (algebraMap ℚ K)).roots
  have nr : R.Nodup := nodup_roots ir.separable.map
  rw [s.eq_prod_roots_of_monic ((mon a b).map _),
    Fintype.prod_equiv e (fun i => X - C (e i).val) (fun i : g.rootSet K => X - C i.val)
      (fun _ => rfl)]
  rw [←
    Finset.prod_subtype R.toFinset (fun y => by rw [rootSet_def]; rfl) (fun y => X - C y)]
  change (R.map (fun y => X - C y)).prod = (R.toFinset.val.map (fun y => X - C y)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nr]

private lemma action (a b : ℚ) (ir : Irreducible (f a b)) :
    ∃ ρ : (f a b).Gal →* P,
      Function.Injective ρ ∧ (ρ.range ≤ Alt ↔ IsSquare (256 * a ^ 5 + 3125 * b ^ 4)) := by
  classical
  let g := f a b; let K := g.SplittingField
  let fs : Fact ((g.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits _⟩
  let ga : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := g) ir.separable
  obtain ⟨e, prod⟩ := rootsProd a b ir; let w (i : Fin 5) : K := (e i).val
  let φ := Gal.restrict g K
  have injφ : Function.Injective φ :=
    (Finite.injective_iff_surjective (f := φ)).mpr (Gal.restrict_surjective _ _)
  let ρ : g.Gal →* P :=
    e.symm.permCongrHom.toMonoidHom.comp ((Gal.galActionHom g K).comp φ)
  have ins : Function.Injective ρ :=
    e.symm.permCongrHom.injective.comp ((Gal.galActionHom_injective g K).comp injφ)
  let δ := (Matrix.vandermonde w).det
  have nz : δ ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  have sq : δ ^ 2 = algebraMap ℚ K (256 * a ^ 5 + 3125 * b ^ 4) := by
    rw [discrFive (algebraMap ℚ K a) (algebraMap ℚ K b) w
        (by simpa [g, f, w] using prod)]
    simp only [map_add, map_pow, map_mul, map_ofNat]
  have tr (σ : g.Gal) : σ δ = ((Equiv.Perm.sign (ρ σ) : ℤˣ) : ℤ) * δ := by
    have perm (i) : w ((ρ σ) i) = σ (w i) := by
      change (e (e.symm (((Gal.galActionHom g K) (φ σ)) (e i)))).val = _
      rw [e.apply_symm_apply]; exact Gal.galActionHom_restrict g K σ (e i)
    change σ.toRingHom (Matrix.vandermonde w).det = _
    rw [RingHom.map_det, ← Matrix.det_permute (ρ σ) (Matrix.vandermonde w)]; congr 1
    ext i j
    change σ ((w i)^j.val) = w ((ρ σ) i)^j.val
    rw [perm,map_pow]
  refine ⟨ρ, ins, ?_⟩; constructor
  · intro alt
    have h : δ ∈ Set.range (algebraMap ℚ K) :=
      (IsGalois.mem_range_algebraMap_iff_fixed ..).mpr
        (fun σ =>
          (tr σ).trans
            (by rw [Equiv.Perm.mem_alternatingGroup.mp (alt ⟨σ, rfl⟩)]; norm_num))
    obtain ⟨v, hv⟩ := h; refine ⟨v, ?_⟩; apply (algebraMap ℚ K).injective
    rw [map_mul, hv, ← sq, pow_two]
  · rintro ⟨v, hv⟩ z ⟨σ, rfl⟩; rw [Equiv.Perm.mem_alternatingGroup]
    have sd : δ = algebraMap ℚ K v ∨ δ = -algebraMap ℚ K v :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, hv, map_mul, pow_two])
    have cp : σ (algebraMap ℚ K v) = algebraMap ℚ K v := σ.commutes v
    have fix : σ δ = δ := by rcases sd with h | h <;> simp only [h, map_neg, cp]
    have sign := tr σ; rw [fix] at sign
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ σ)) with u | u
    · exact u
    · rw [u] at sign; norm_num at sign; exact (nz (by linear_combination sign / 2)).elim

/-- **The Galois group of $X^5+aX+b$ over $\mathbb Q$ is dihedral exactly under three conditions.**
Its splitting group is dihedral of order ten if and only if it is irreducible, its discriminant
$4^4a^5+5^5b^4$ is a rational square, and all roots are expressible by radicals. The binomial shape
of its derivative rules out a totally real cyclic quintic.

Source: posed as an exercise in J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Exercise 4-7, p. 60, with Milne's solution on pp. 134–135. The Vandermonde trace-matrix certificate and the subgroup-index proof are derived here.
-/
public theorem dihedral_quintic_trinomial_radical_criterion (a b : ℚ) :
    let p : ℚ[X] := X ^ 5 + C a * X + C b
    Nonempty (p.Gal ≃* DihedralGroup 5) ↔
      Irreducible p ∧
        IsSquare (256 * a ^ 5 + 3125 * b ^ 4) ∧
          ∀ x : AlgebraicClosure ℚ,
            aeval x p = 0 → x ∈ solvableByRad ℚ (AlgebraicClosure ℚ) := by
  intro g
  have radicals :=
    MathlibExt.Algebra.SolvableByRadicalsWanted.Algebra.solvable_iff_solvableByRad ℚ g
      (mon a b).ne_zero
  have cd : Nat.card D = 10 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  constructor
  · rintro ⟨e⟩; have c : Nat.card g.Gal = 10 := (Nat.card_congr e.toEquiv).trans cd
    have ir := irOfFive a b (by rw [c]; decide)
    obtain ⟨ρ, inj, ev⟩ := action a b ir; let eq := MonoidHom.ofInjective inj
    have ch := (Nat.card_congr eq.symm.toEquiv).trans c
    let sl := solD
    exact
      ⟨ir, ev.mp (evenOfTen _ ch (e.symm.trans eq)),
        radicals.mpr
          (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)⟩
  · rintro ⟨ir, d, rad⟩; obtain ⟨ρ, inj, ev⟩ := action a b ir
    let eq := MonoidHom.ofInjective inj; let sl := radicals.mp rad
    have S := Group.isSolvable_of_surjective (f := eq.toMonoidHom) eq.surjective
    have five : 5 ∣ Nat.card g.Gal := by
      have h := Gal.prime_degree_dvd_card ir (by rw [deg]; decide); rwa [deg] at h
    have c :=
      size ρ.range (ev.mpr d) S
        (by
          rw [← Nat.card_congr eq.toEquiv]
          exact
            (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd (evenCard a b ir) five)
    have card := (Nat.card_congr eq.toEquiv).trans c
    apply
      MetaMathlibExt.nonempty_mulEquiv_dihedralGroup_of_card_eq_ten_of_not_isCyclic _
        (by simpa only [← Nat.card_eq_fintype_card] using card)
    intro h; obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
    apply noTen (ρ x); rw [orderOf_injective ρ inj, hx, card]


end
end Polynomial
