/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Three successive Cartier ranks
-/
namespace TernaryCartierRanks
open Polynomial
private noncomputable def h {K : Type*} [Field K] (a b : K) : K[X] :=
  X ^ 7 + C a * X ^ 5 + C (a * b ^ 3) * X ^ 4 + C (a * b) * X ^ 3 + X ^ 2 + C b

private noncomputable def d {K : Type*} [Field K] (a b : K) : K[X] :=
  X ^ 6 - C a * X ^ 4 + C (a * b ^ 3) * X ^ 3 - X

private lemma monics {K : Type*} [Field K] (a b : K) :
    (h a b).Monic ∧ (h a b).natDegree = 7 ∧ (d a b).Monic ∧ (d a b).natDegree = 6 := by
  unfold h d; constructor
  · monicity!
  · constructor
    · compute_degree!
    · constructor
      · monicity!
      · compute_degree!

private lemma derivativeH {K : Type*} [Field K] [CharP K 3] (a b : K) :
    (h a b).derivative = d a b := by
  have e : (3 : K) = 0 := CharP.cast_eq_zero _ 3
  have e2 : (2 : K) = -1 := by linear_combination e
  have e4 : (4 : K) = 1 := by linear_combination e
  have e5 : (5 : K) = -1 := by linear_combination 2 * e
  have e7 : (7 : K) = 1 := by linear_combination 2 * e
  simp [h, d, derivative_pow, e, e2, e4, e5, e7]; ring

private lemma evD {K : Type*} [Field K] (a b x : K) :
    (d a b).eval x = x ^ 6 - a * x ^ 4 + a * b ^ 3 * x ^ 3 - x := by simp [d]

private lemma evH {K : Type*} [Field K] [CharP K 3] (a b x : K)
    (hx : (d a b).eval x = 0) : (h a b).eval x = (b - x ^ 2) * (a * x ^ 3 + 1) := by
  have eq3 : (3 : K) = 0 := CharP.cast_eq_zero _ 3
  rw [evD] at hx; simp [h]; linear_combination x * hx + (a * x ^ 5 + x ^ 2) * eq3

private lemma mulNorm {K : Type*} [Field K] (D : K[X]) (x : K) (hD : D.Monic)
    (hn : D.natDegree = 6) (hs : D.Splits) :
    (D.roots.map (fun z => z - x)).prod = D.eval x := by
  have q := resultant_eq_prod_eval D (X - C x) 1 (by compute_degree) hs
  rw [hD.leadingCoeff, one_pow, one_mul] at q; simp only [eval_sub, eval_X, eval_C] at q
  rw [← q, hn, resultant_X_sub_C_right _ _ _ (by omega)]; norm_num

private lemma special {K : Type*} [Field K] [CharP K 3] [IsAlgClosed K] (a b : K) :
    resultant (h a b) (d a b) 7 6 = b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) ^ 4 := by
  let D := d a b; obtain ⟨hm, hn, dm, dn⟩ := monics a b
  have mon : D.Monic := dm; have deg : D.natDegree = 6 := dn
  have spl : D.Splits := IsAlgClosed.splits _
  have card : D.roots.card = 6 := spl.natDegree_eq_card_roots.symm.trans deg
  let N : (K → K) → K := fun f => (D.roots.map f).prod
  have prod (f g : K → K) : N (fun z => f z * g z) = N f * N g := Multiset.prod_map_mul
  have pow (f : K → K) (n : ℕ) : N (fun z => f z ^ n) = (N f) ^ n := by
    induction n with
    | zero => simp [N]
    | succ n ih => simp only [pow_succ, prod, ih]
  have const (x : K) : N (fun _ => x) = x ^ 6 := by simp [N, card]; ring
  have lin (x : K) : N (fun z => z - x) = D.eval x := mulNorm _ _ mon deg spl
  have hnrm :
    resultant (h a b) (d a b) 7 6 = N (fun z => (b - z ^ 2) * (a * z ^ 3 + 1)) := by
    rw [resultant_comm]; norm_num; change resultant D (h a b) 6 7 = _
    rw [← deg, resultant_eq_prod_eval _ _ _ (by omega) spl, mon.leadingCoeff, one_pow,
      one_mul]
    apply congrArg Multiset.prod; apply Multiset.map_congr rfl; intro z hz
    exact evH a b z ((mem_roots (mon.ne_zero)).mp hz)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by decide)
  have nquad : N (fun z => b - z ^ 2) = D.eval u * D.eval (-u) := by
    have e : (fun z : K => b - z ^ 2) = (fun z => (-1 : K) * ((z - u) * (z - -u))) := by
      funext z; rw [← hu]; ring
    rw [e, prod, const, prod, lin, lin]; norm_num
  have qeval : D.eval u * D.eval (-u) = -b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) := by
    dsimp [D]; rw [evD, evD, ← hu]; ring
  rw [hnrm, prod, nquad, qeval]; by_cases ha : a = 0
  · subst a; simp [const]; ring
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / a) (n := 3) (by decide)
  have e : (fun z : K => a * z ^ 3 + 1) = (fun z => a * (z - v) ^ 3) := by
    funext z; have z3 : (z - v) ^ 3 = z ^ 3 - v ^ 3 := sub_pow_char z v
    rw [z3, hv]; field_simp; ring
  have ve : a ^ 2 * D.eval v = 1 - a ^ 2 * b ^ 3 := by
    change a ^ 2 * (d a b).eval v = _; rw [evD]
    have h3 : a * v ^ 3 = -1 := by rw [hv]; field_simp
    linear_combination (a * v ^ 3 - 1 - a ^ 2 * v + a ^ 2 * b ^ 3) * h3
  rw [e, prod, const, pow, lin]
  linear_combination
    -b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) *
        ((a ^ 2 * D.eval v) ^ 2 + (a ^ 2 * D.eval v) * (1 - a ^ 2 * b ^ 3) +
          (1 - a ^ 2 * b ^ 3) ^ 2) *
      ve

private lemma disc {K : Type*} [Field K] [CharP K 3] (a b : K) :
    (h a b).discr = -b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) ^ 4 := by
  let f := algebraMap K (AlgebraicClosure K)
  have fm : Function.Injective f := RingHom.injective _
  have q := special (f a) (f b); have mh : (h a b).map f = h (f a) (f b) := by simp [h]
  have md : (d a b).map f = d (f a) (f b) := by simp [d]
  have e : resultant (h a b) (d a b) 7 6 = b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) ^ 4 := by
    apply fm; rw [← resultant_map_map, mh, md, q]; simp
  obtain ⟨hm, hn, _, _⟩ := monics a b
  have hpos : 0 < (h a b).degree := by rw [degree_eq_natDegree hm.ne_zero, hn]; decide
  have t := resultant_deriv hpos; rw [hn, derivativeH, hm.leadingCoeff] at t
  norm_num at t; linear_combination t - e

section Matrices

open Matrix

variable {K : Type*} [Field K]

private abbrev T3 (K : Type*) :=
  Matrix (Fin 3) (Fin 3) K

private abbrev T2 (K : Type*) :=
  Matrix (Fin 2) (Fin 2) K

private def cm (a b : K) : T3 K :=
  !![1, 0, b; a, a * b ^ 3, a * b; 0, 1, 0]

private def leftM (a b : K) : Matrix (Fin 3) (Fin 2) K :=
  !![1, 0; a, a * b ^ 3; 0, 1]

private def rightM (b : K) : Matrix (Fin 2) (Fin 3) K :=
  !![1, 0, b; 0, 1, 0]

private def core (a b c : K) : T2 K :=
  !![1, b; a, a * c ^ 3]

private def wrap (a b c : K) (T : T2 K) :=
  leftM a b * T * rightM c

private lemma coreProd (a b c : K) : rightM b * leftM a c = core a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightM, leftM, core, Matrix.mul_apply, Fin.sum_univ_succ, Fin.isValue]

private lemma unwrap (a b : K) : cm a b = leftM a b * rightM b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cm, leftM, rightM, Matrix.mul_apply, Fin.sum_univ_succ, Fin.isValue]

private lemma wrapRank (a b c : K) (T : T2 K) : (wrap a b c T).rank = T.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  · let f : Fin 2 → Fin 3 := ![0, 2]; let g : Fin 2 → Fin 3 := ![0, 1]
    have h : (wrap a b c T).submatrix f g = T := by
      ext i j
      fin_cases i <;> fin_cases j <;>
          simp only [wrap, Matrix.submatrix_apply, Matrix.mul_apply,
            Fin.sum_univ_succ] <;>
        simp [leftM, rightM, f, g, Fin.isValue]
    simpa only [h] using rank_submatrix_le (wrap a b c T) f g

private lemma rankOne (x y : K) : (!![1, y; x, x * y] : T2 K).rank = 1 := by
  let L : Matrix (Fin 2) (Fin 1) K := !![1; x]
  let R : Matrix (Fin 1) (Fin 2) K := !![1, y]; let A : T2 K := !![1, y; x, x * y]
  have h : L * R = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, R, A, Matrix.mul_apply, Fin.isValue]
  have lo : A.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) = 1 := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have up := rank_mul_le_left L R; rw [h] at up; have le := rank_le_width L
  have low := rank_submatrix_le A (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  rw [lo, rank_one, Fintype.card_fin] at low; change A.rank = 1; omega

private lemma twist (a b : K) (n : ℕ) :
    (cm a b).map (· ^ (n + 1)) = cm (a ^ (n + 1)) (b ^ (n + 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cm, mul_pow, Matrix.map_apply, Fin.isValue, ← pow_mul, Nat.mul_comm]

private lemma rone (a b : K) : (cm a b).rank = 2 := by
  have h := wrapRank a b b (1 : T2 K); simpa [wrap, ← unwrap] using h

private lemma rtwo (a b : K) : ((cm a b).map (· ^ 3) * cm a b).rank = 1 := by
  rw [twist a b 2, unwrap (a ^ 3) (b ^ 3), unwrap a b]
  calc
    _ = (wrap (a ^ 3) (b ^ 3) b (rightM (b ^ 3) * leftM a b)).rank := by
      simp only [wrap, Matrix.mul_assoc]
    _ = _ := by rw [wrapRank, coreProd]; exact rankOne _ _

private lemma direct [DecidableEq K] (a b : K) :
    ((cm a b).map (· ^ 9) * ((cm a b).map (· ^ 3) * cm a b)).rank =
      (if a * b ^ 9 = -1 then 0 else 1) := by
  classical
  rw [twist a b 8, twist a b 2, unwrap (a ^ 9) (b ^ 9), unwrap (a ^ 3) (b ^ 3),
    unwrap a b]
  have q :
    (rightM (b ^ 9) * leftM (a ^ 3) (b ^ 3)) * (rightM (b ^ 3) * leftM a b) =
      (1 + a * b ^ 9) • (!![1, b ^ 3; a ^ 3, a ^ 3 * b ^ 3] : T2 K) := by
    rw [coreProd, coreProd]; ext i j
    fin_cases i <;> fin_cases j <;>
        simp [core, Matrix.mul_apply, Fin.sum_univ_succ, Fin.isValue] <;>
      ring
  calc
    _ =
        (wrap (a ^ 9) (b ^ 9) b
            ((rightM (b ^ 9) * leftM (a ^ 3) (b ^ 3)) *
              (rightM (b ^ 3) * leftM a b))).rank :=
      by simp only [wrap, Matrix.mul_assoc]
    _ = _ := by
      rw [wrapRank, q]; by_cases h : a * b ^ 9 = -1
      · simp [h, Matrix.rank_zero]
      · have e : 1 + a * b ^ 9 ≠ 0 := by intro z; apply h; linear_combination z
        rw [ite_eq_right h,
          Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero e),
          rankOne]

private lemma reversed (a b : K) :
    (cm a b * ((cm a b).map (· ^ 3) * (cm a b).map (· ^ 9))).rank = 2 ↔
      a ≠ 0 ∧ b ^ 9 ≠ b ∧ b ^ 27 ≠ b ^ 3 := by
  rw [twist a b 8, twist a b 2, unwrap (a ^ 9) (b ^ 9), unwrap (a ^ 3) (b ^ 3),
    unwrap a b]
  let T := (rightM b * leftM (a ^ 3) (b ^ 3)) * (rightM (b ^ 3) * leftM (a ^ 9) (b ^ 9))
  have eq :
    (leftM a b * rightM b *
          (leftM (a ^ 3) (b ^ 3) * rightM (b ^ 3) *
            (leftM (a ^ 9) (b ^ 9) * rightM (b ^ 9)))).rank =
      T.rank :=
    by rw [← wrapRank a b (b ^ 9) T]; simp only [wrap, T, Matrix.mul_assoc]
  rw [eq]; change T.rank = Fintype.card (Fin 2) ↔ _
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have d : T.det = a ^ 12 * (b ^ 9 - b) * (b ^ 27 - b ^ 3) := by
    dsimp [T]
    rw [Matrix.det_mul, coreProd, coreProd]; simp [core, Matrix.det_fin_two, Fin.isValue]
    ring
  rw [d]; simp [sub_ne_zero, not_or, and_assoc]

private lemma coeffs (a b : K) :
    (fun i j : Fin 3 =>
        if j.val + 1 ≤ 3 * (i.val + 1) then (h a b).coeff (3 * (i.val + 1) - (j.val + 1))
        else 0) =
      cm a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_X_pow, Polynomial.coeff_C] <;>
    norm_num [cm, Fin.isValue]

end Matrices

section FiniteField

open Finset

private abbrev I :=
  Option (Fin 26)

private def val {K : Type*} [Field K] (g : K) : I → K
  | none => 0
  | some i => g ^ i.val

private def times : I → I → I
  | some i, some j => some (i + j)
  | _, _ => none

private def power (x : I) (n : ℕ) : I :=
  match x with
  | none => if n = 0 then some 0 else none
  | some i => some (Fin.ofNat 26 (i.val * n))

private def conditions (t : Fin 4) (x : I × I) : Prop :=
  let a := x.1
  let b := x.2
  b ≠ none ∧
    power b 5 ≠ some 0 ∧
      times (power a 2) (power b 3) ≠ some 0 ∧
        (match t.val with
        | 0 => True
        | 1 => times a (power b 9) = some 13
        | 2 => times a (power b 9) ≠ some 13
        | _ => a ≠ none ∧ power b 9 ≠ b ∧ power b 27 ≠ power b 3)

private instance instConditions (t : Fin 4) (x : I × I) : Decidable (conditions t x) := by
  unfold conditions; dsimp only; split <;> infer_instance

private lemma countSmall (t : Fin 4) :
    (univ.filter (conditions t)).card = (![651, 25, 626, 600] : Fin 4 → ℕ) t := by
  fin_cases t <;> decide +kernel

private def accept {K : Type*} [Field K] (t : Fin 4) (x : K × K) : Prop :=
  let a := x.1
  let b := x.2
  b ≠ 0 ∧
    b ^ 5 ≠ 1 ∧
      a ^ 2 * b ^ 3 ≠ 1 ∧
        (match t.val with
        | 0 => True
        | 1 => a * b ^ 9 = -1
        | 2 => a * b ^ 9 ≠ -1
        | _ => a ≠ 0 ∧ b ^ 9 ≠ b ∧ b ^ 27 ≠ b ^ 3)

private lemma census {K : Type*} [Field K] [Fintype K] (hk : Fintype.card K = 27)
    (t : Fin 4) :
    Nat.card { p : K × K // accept t p } = (![651, 25, 626, 600] : Fin 4 → ℕ) t := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ); let g : K := u
  have hg : orderOf g = 26 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hk]
  have gn : g ≠ 0 := u.ne_zero
  have inj : Function.Injective (val g) := by
    intro x y xy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact (pow_ne_zero _ gn xy.symm).elim
    | some i =>
      cases y with
      | none => exact (pow_ne_zero _ gn xy).elim
      | some j =>
        congr 1; apply Fin.ext
        exact
          pow_injOn_Iio_orderOf (by simp [Set.mem_Iio, hg]) (by simp [Set.mem_Iio, hg]) xy
  let e : I ≃ K :=
    Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by simp [hk]⟩)
  have id0 : e none = 0 := rfl
  have id1 : e (some 0) = 1 := by change g ^ 0 = 1; exact pow_zero _
  have neg : e (some 13) = -1 := by
    have z : g ^ 26 = 1 := hg ▸ pow_orderOf_eq_one g
    have nz : e (some 13) ≠ 1 := by rw [← id1]; exact e.injective.ne (by decide)
    change g ^ 13 = -1
    have mul : (g ^ 13 - 1) * (g ^ 13 + 1) = 0 := by linear_combination z
    rcases mul_eq_zero.mp mul with h | h
    · exact (nz (sub_eq_zero.mp h)).elim
    · linear_combination h
  have vm (x y : I) : e (times x y) = e x * e y := by
    cases x with
    | none => simp [times, id0]
    | some i =>
      cases y with
      | none => simp [times, id0]
      | some j =>
        change g ^ ((i.val + j.val) % 26) = g ^ i.val * g ^ j.val
        rw [← pow_add]; simpa only [hg] using pow_mod_orderOf g (i.val + j.val)
  have vp (x : I) (n : ℕ) : e (power x n) = (e x) ^ n := by
    cases x with
    | none => by_cases h : n = 0 <;> simp [power, h, id0, id1]
    | some i =>
      change g ^ ((i.val * n) % 26) = (g ^ i.val) ^ n; rw [← pow_mul]
      simpa only [hg] using pow_mod_orderOf g (i.val * n)
  have ne1 : -e (some 0) = e (some 13) := by rw [id1, neg]
  have he (p : I × I) : conditions t p ↔ accept t ((e.prodCongr e) p) := by
    rcases p with ⟨a, b⟩
    fin_cases t <;>
        simp only [conditions, accept, Equiv.prodCongr_apply, Prod.map_apply,
          Fin.isValue] <;>
      simp only [← id0, ← id1, ne1, ← vp, ← vm, ne_eq, Equiv.apply_eq_iff_eq]
  let iso := Equiv.subtypeEquiv (e.prodCongr e) he
  rw [← Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact countSmall t

end FiniteField

private lemma smoothEq {K : Type*} [Field K] [CharP K 3] (a b : K) :
    (h a b).discr ≠ 0 ↔ b ≠ 0 ∧ b ^ 5 ≠ 1 ∧ a ^ 2 * b ^ 3 ≠ 1 := by
  rw [disc]
  simp [sub_ne_zero, and_assoc]

private lemma witness {K : Type*} [Field K] [CharP K 3] (u : K)
    (hu : u ^ 3 - u - 1 = 0) :
    let a := -u ^ 2 - u
    (h a u).discr ≠ 0 ∧
      ((cm a u).map (· ^ 9) * ((cm a u).map (· ^ 3) * cm a u)).rank = 0 ∧
        (cm a u * ((cm a u).map (· ^ 3) * (cm a u).map (· ^ 9))).rank = 2 := by
  classical
  have eq3 : (3 : K) = 0 := CharP.cast_eq_zero _ 3
  have h3 : u ^ 3 = u + 1 := by linear_combination hu
  have h9 : u ^ 9 = u - 1 := by
    calc
      u ^ 9 = (u ^ 3) ^ 3 := by ring
      _ = (u + 1) ^ 3 := by rw [h3]
      _ = u ^ 3 + 1 := by simp [add_pow_char]
      _ = u - 1 := by rw [h3]; linear_combination eq3
  have h27 : u ^ 27 = u := by
    calc
      u ^ 27 = (u ^ 9) ^ 3 := by ring
      _ = (u - 1) ^ 3 := by rw [h9]
      _ = u ^ 3 - 1 := by simp [sub_pow_char]
      _ = u := by rw [h3]; ring
  intro a; have a9 : a * u ^ 9 = -1 := by dsimp [a]; rw [h9]; linear_combination -hu
  have hb : u ≠ 0 := by intro z; subst u; norm_num at hu
  have ha : a ≠ 0 := by intro z; rw [z, zero_mul] at a9; norm_num at a9
  have ord : u ^ 26 = 1 := by
    apply mul_right_cancel₀ hb
    simpa only [← pow_succ, one_mul] using h27
  have hu1 : u ≠ 1 := by intro z; rw [z] at hu; norm_num at hu
  have h5 : u ^ 5 ≠ 1 := by
    intro z; apply hu1
    calc
      u = (u ^ 5) ^ 5 * u := by rw [z, one_pow, one_mul]
      _ = u ^ 26 := by ring
      _ = 1 := ord
  have h2 : a ^ 2 * u ^ 3 ≠ 1 := by
    intro v; have e : a ^ 2 * u ^ 18 = 1 := by linear_combination (a * u ^ 9 - 1) * a9
    have z : u ^ 15 = 1 := by
      calc
        u ^ 15 = (a ^ 2 * u ^ 3) * u ^ 15 := by rw [v, one_mul]
        _ = 1 := by linear_combination e
    apply hu1
    calc
      u = (u ^ 26) ^ 4 * u := by rw [ord, one_pow, one_mul]
      _ = (u ^ 15) ^ 7 := by ring
      _ = 1 := by rw [z, one_pow]
  rw [smoothEq, direct, reversed]; refine ⟨⟨hb, h5, h2⟩, by simp [a9], ha, ?_, ?_⟩
  · rw [h9]; intro z; exact one_ne_zero (by linear_combination -z)
  · rw [h27, h3]; intro z; exact one_ne_zero (by linear_combination -z)

/-- **Stable Cartier rank in a ternary genus-three family.** Let $k$ be a field of
characteristic three and $a,b\in k$, and put
$$h(x)=x^7+ax^5+ab^3x^4+abx^3+x^2+b.$$
Its discriminant is $-b(b^5-1)(a^2b^3-1)^4$. Use the coefficient matrix
$M_{ij}=[x^{3i-j}]h(x)$ for $1\le i,j\le3$, with coefficients of negative powers zero, and
write $M^{(d)}$ for entrywise $d$th powers. For all $a,b$, $M$ has rank two, $M^{(3)}M$
has rank one, and $M^{(9)}M^{(3)}M$ has rank zero if $ab^9=-1$ and rank one otherwise.
If $u\in k$ satisfies $u^3-u-1=0$, then $b=u$, $a=-u^2-u$ gives a nonzero discriminant,
$M^{(9)}M^{(3)}M$ of rank zero, and $MM^{(3)}M^{(9)}$ (the three factors in reversed order)
of rank two.

When $k$ has 27 elements, there are 651 parameter pairs with nonzero discriminant (smooth
models), of which 25 have stable rank zero and 626 have stable rank one. Reversing the order
of the three factors gives rank two for 600 of these pairs. The counts are of parameter pairs,
without identifying isomorphic curves.

Source: Rachel Pries, [The Torelli locus and Newton polygons](https://swc-math.github.io/aws/2024/2024PriesNotes.pdf#page=37), §4.2.3, Lemma 4.2.6, Example 4.2.8 and Remark 4.2.9, pp. 37–38. The family, product ranks, smooth parameter census and reversed-order example are derived here.
By Example 4.2.8, Lemma 4.2.6 and Remark 4.2.9 there, for a smooth model $y^2=h(x)$ over a
perfect field these ranks give $a$-number one and $p$-rank zero or one respectively.
-/
public theorem stable_cartier_ranks_in_a_ternary_genus_three_family {K : Type*} [Field K]
    [DecidableEq K] [CharP K 3] (a b : K) :
    let H (u v : K) : K[X] :=
      X ^ 7 + C u * X ^ 5 + C (u * v ^ 3) * X ^ 4 + C (u * v) * X ^ 3 + X ^ 2 + C v
    let M (u v : K) : Matrix (Fin 3) (Fin 3) K := fun i j =>
      if j.val + 1 ≤ 3 * (i.val + 1) then (H u v).coeff (3 * (i.val + 1) - (j.val + 1))
      else 0
    let correct (u v : K) : ℕ :=
      (((M u v : Matrix (Fin 3) (Fin 3) K).map (· ^ 9)) *
          ((M u v).map (· ^ 3) * M u v)).rank
    let reverseRank (u v : K) : ℕ :=
      (M u v * ((M u v).map (· ^ 3) * (M u v).map (· ^ 9))).rank
    (H a b).discr = -b * (b ^ 5 - 1) * (a ^ 2 * b ^ 3 - 1) ^ 4 ∧
      (M a b).rank = 2 ∧
        ((M a b).map (· ^ 3) * M a b).rank = 1 ∧
          correct a b = (if a * b ^ 9 = -1 then 0 else 1) ∧
            (∀ u : K,
                u ^ 3 - u - 1 = 0 →
                  (H (-u ^ 2 - u) u).discr ≠ 0 ∧
                    correct (-u ^ 2 - u) u = 0 ∧ reverseRank (-u ^ 2 - u) u = 2) ∧
              (Nat.card K = 27 →
                Nat.card { p : K × K // (H p.1 p.2).discr ≠ 0 } = 651 ∧
                  Nat.card { p : K × K // (H p.1 p.2).discr ≠ 0 ∧ correct p.1 p.2 = 0 } =
                      25 ∧
                    Nat.card
                          { p : K × K // (H p.1 p.2).discr ≠ 0 ∧ correct p.1 p.2 = 1 } =
                        626 ∧
                      Nat.card
                          { p : K × K //
                            (H p.1 p.2).discr ≠ 0 ∧ reverseRank p.1 p.2 = 2 } =
                        600) := by
  intro H M cr rr; have mat : ∀ u v : K, M u v = cm u v := coeffs
  have fc (u v : K) : cr u v = (if u * v ^ 9 = -1 then 0 else 1) := by
    dsimp only [cr]
    rw [mat]; exact direct _ _
  have fr (u v : K) : rr u v = 2 ↔ u ≠ 0 ∧ v ^ 9 ≠ v ∧ v ^ 27 ≠ v ^ 3 := by
    dsimp only [rr]; rw [mat]; exact reversed _ _
  refine ⟨disc _ _, by rw [mat, rone], by rw [mat, rtwo], fc _ _, ?_, ?_⟩
  · intro u hu; dsimp only [cr, rr]; rw [mat]; exact witness u hu
  · intro card
    classical
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite K
    have hk : Fintype.card K = 27 := by simpa only [Nat.card_eq_fintype_card] using card
    have conv (t : Fin 4) (P : K × K → Prop) (hP : ∀ p, P p ↔ accept t p) :
      Nat.card { p // P p } = (![651, 25, 626, 600] : Fin 4 → ℕ) t := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hP)]; exact census hk t
    have sm (x y : K) : (H x y).discr ≠ 0 ↔ y ≠ 0 ∧ y ^ 5 ≠ 1 ∧ x ^ 2 * y ^ 3 ≠ 1 :=
      smoothEq x y
    refine ⟨conv 0 _ ?_, conv 1 _ ?_, conv 2 _ ?_, conv 3 _ ?_⟩ <;> rintro ⟨x, y⟩
    · simp [accept, sm]
    · simp [accept, sm, fc]; tauto
    · simp [accept, sm, fc]; tauto
    · simp [accept, sm, fr]; tauto


end TernaryCartierRanks
