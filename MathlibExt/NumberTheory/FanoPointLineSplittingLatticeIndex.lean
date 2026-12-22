/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Point and line actions of the binary general linear group
-/

namespace Matrix.GeneralLinearGroup
open Matrix
open scoped Matrix
private instance fanoBinaryPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private abbrev k :=
  ZMod 2

private abbrev V :=
  Fin 3 → k

private abbrev M :=
  Matrix (Fin 3) (Fin 3) k

private abbrev G :=
  Matrix.GeneralLinearGroup (Fin 3) k

private abbrev P :=
  Fin 7

private def vec (i : P) (c : Fin 3) : k :=
  ((i.val + 1) / 2 ^ c.val : ℕ)

private def row (v : V) : ℕ :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val

private def dec (v : V) : P :=
  ⟨(row v - 1) % 7, Nat.mod_lt _ (by decide)⟩

private abbrev inc (i j : P) : Prop :=
  vec i ⬝ᵥ vec j = 0

private def mat (a : Fin 512) : M := fun i j => (a.val / 2 ^ (3 * i.val + j.val) : ℕ)

private def code (m : M) : Fin 512 :=
  ⟨(row (m 0) + 8 * row (m 1) + 64 * row (m 2)) % 512, Nat.mod_lt _ (by decide)⟩

private lemma encoding :
    (∀ v : V, v ≠ 0 → vec (dec v) = v) ∧
      (∀ i : P, dec (vec i) = i ∧ vec i ≠ 0) ∧ (∀ m : M, mat (code m) = m) :=
  by decide +kernel

private lemma nonzero (g : G) (i : P) : g.val *ᵥ vec i ≠ 0 := by
  intro h
  have e := congrArg (g.inv.mulVec) h
  rw [mulVec_mulVec, g.inv_val, one_mulVec, mulVec_zero] at e; exact (encoding.2.1 i).2 e

private def dual : G →* G
    where
  toFun
    g :=
    ⟨g.inv.transpose, g.val.transpose, by rw [← transpose_mul, g.val_inv, transpose_one],
      by rw [← transpose_mul, g.inv_val, transpose_one]⟩
  map_one' := Units.ext transpose_one
  map_mul' _ _ := Units.ext (transpose_mul ..)

private def rep : G →* Equiv.Perm P
    where
  toFun
    g :=
    { toFun := fun i => dec (g.val *ᵥ vec i), invFun := fun i => dec (g.inv *ᵥ vec i),
      left_inv := fun i => by
        change dec (g.inv *ᵥ vec (dec (g.val *ᵥ vec i))) = i
        rw [encoding.1 _ (nonzero g i), mulVec_mulVec, g.inv_val, one_mulVec,
          (encoding.2.1 i).1],
      right_inv := fun i => by
        change dec (g.val *ᵥ vec (dec ((g⁻¹).val *ᵥ vec i))) = i
        rw [encoding.1 _ (nonzero g⁻¹ i), mulVec_mulVec,
          show g.val * (g⁻¹).val = 1 from g.val_inv, one_mulVec, (encoding.2.1 i).1] }
  map_one' :=
    Equiv.ext
      (fun i => by change dec (1 *ᵥ vec i) = i; rw [one_mulVec, (encoding.2.1 i).1])
  map_mul' g
    h :=
    Equiv.ext
      (fun i => by
        change dec ((g.val * h.val) *ᵥ vec i) = dec (g.val *ᵥ vec (dec (h.val *ᵥ vec i)))
        rw [encoding.1 _ (nonzero h i), mulVec_mulVec])

private abbrev lines : G →* Equiv.Perm P :=
  rep.comp dual

private lemma preservation (g : G) (x y : P) : inc ((rep g) x) ((lines g) y) ↔ inc x y := by
  change (vec (dec (g.val *ᵥ vec x))) ⬝ᵥ (vec (dec ((dual g).val *ᵥ vec y))) = 0 ↔ _
  rw [encoding.1 _ (nonzero g x), encoding.1 _ (nonzero (dual g) y)]
  change (g.val *ᵥ vec x) ⬝ᵥ (g.inv.transpose *ᵥ vec y) = 0 ↔ _
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, g.inv_val,
    one_mulVec, dotProduct_comm]

private def symW (j : Fin 20) : Fin 512 :=
  ![84, 94, 161, 266, 239, 443, 485, 177, 340, 95, 187, 229, 244, 334, 426, 494, 267, 335,
      417, 500]
    j

private def symInv (j : Fin 20) : Fin 512 :=
  ![84, 500, 161, 266, 351, 254, 171, 417, 85, 244, 229, 187, 95, 442, 335, 501, 282, 426,
      177, 94]
    j

private def moveW (x y : P) : Fin 512 :=
  ![161, 273, 165, 161, 163, 305, 167, 266, 140, 172, 140, 270, 156, 174, 169, 141, 267,
      141, 171, 157, 271, 98, 84, 102, 84, 226, 212, 230, 225, 85, 229, 85, 99, 213, 103,
      106, 204, 236, 92, 234, 92, 110, 233, 205, 111, 93, 107, 93, 239]
    (⟨7 * x.val + y.val, by omega⟩ : Fin 49)

private def moveInv (x y : P) : Fin 512 :=
  ![161, 273, 163, 161, 165, 305, 167, 266, 98, 99, 98, 298, 102, 359, 225, 226, 282, 226,
      485, 486, 314, 140, 84, 156, 84, 141, 86, 159, 169, 340, 187, 340, 172, 470, 188,
      396, 114, 123, 116, 461, 116, 444, 233, 242, 412, 372, 428, 372, 351]
    (⟨7 * x.val + y.val, by omega⟩ : Fin 49)

private lemma certifiedUnits :
    (∀ j, mat (symW j) * mat (symInv j) = 1 ∧ mat (symInv j) * mat (symW j) = 1) ∧
      ∀ x y,
        mat (moveW x y) * mat (moveInv x y) = 1 ∧
          mat (moveInv x y) * mat (moveW x y) = 1 :=
  by decide +kernel

private lemma moveImages :
    ∀ x y : P,
      mat (moveW x y) *ᵥ vec 0 = vec x ∧
        ((mat (moveInv x y)).transpose *ᵥ vec (if inc x y then 1 else 0)) = vec y :=
  by decide +kernel

set_option maxHeartbeats 1600000 in
-- Check the conjugating matrices against all 512 binary matrices.
private lemma transposes :
    ∀ a : Fin 512, ∃ j, mat (symW j) * mat a = (mat a).transpose * mat (symW j) := by
  decide +kernel

private lemma cycles (g : G) : (rep g).cycleType = (lines g).cycleType := by
  obtain ⟨j, h⟩ := transposes (code g.inv); rw [encoding.2.2] at h
  let t : G :=
    ⟨mat (symW j), mat (symInv j), (certifiedUnits.1 j).1, (certifiedUnits.1 j).2⟩
  have eq : t * g⁻¹ = (dual g) * t := Units.ext h
  have conj : (dual g) = t * g⁻¹ * t⁻¹ := by rw [eq, mul_inv_cancel_right]
  change _ = (rep (dual g)).cycleType
  rw [conj, map_mul, map_mul, map_inv, map_inv, Equiv.Perm.cycleType_conj,
    Equiv.Perm.cycleType_inv]

private lemma moves (x y : P) :
    ∃ g : G, rep g 0 = x ∧ lines g (if inc x y then 1 else 0) = y := by
  obtain ⟨a, b⟩ := certifiedUnits.2 x y
  refine ⟨⟨mat (moveW x y), mat (moveInv x y), a, b⟩, ?_, ?_⟩
  · change dec (mat (moveW x y) *ᵥ vec 0) = _; rw [(moveImages x y).1, (encoding.2.1 x).1]
  · change dec ((mat (moveInv x y)).transpose *ᵥ _) = _
    rw [(moveImages x y).2, (encoding.2.1 y).1]

private def weights (a b : ℤ) : Matrix P P ℤ := fun y x => if inc x y then a else b

private def incidence : Matrix P P ℤ :=
  weights 1 0

private def ones : Matrix P P ℤ := fun _ _ => 1

private lemma classification (M : Matrix P P ℤ) :
    (∀ (g : G) (x y : P), M (lines g y) (rep g x) = M y x) ↔ ∃ a b : ℤ, M = weights a b := by
  constructor
  · intro h; refine ⟨M 1 0, M 0 0, ?_⟩; ext y x; obtain ⟨g, hx, hy⟩ := moves x y
    specialize h g 0 (if inc x y then 1 else 0); rw [hx, hy] at h
    split_ifs at h ⊢ <;> simp_all [weights]
  · rintro ⟨a, b, rfl⟩ g x y; simp only [weights, preservation]

private lemma gram :
    incidence * incidence.transpose = (2 : ℤ) • (1 : Matrix P P ℤ) + ones ∧
      incidence * ones = (3 : ℤ) • ones ∧
        ones * incidence.transpose = (3 : ℤ) • ones ∧ ones * ones = (7 : ℤ) • ones :=
  by decide +kernel

private lemma detScalar (a b : ℤ) :
    (a • (1 : Matrix P P ℤ) + b • ones).det = a ^ 6 * (a + 7 * b) := by
  let u : P → ℤ := fun _ => -b; let v : P → ℤ := fun _ => 1
  have eq :
    a • (1 : Matrix P P ℤ) + b • ones = Matrix.scalar P a - Matrix.vecMulVec u v := by
    ext i j
    change
      a * (1 : Matrix P P ℤ) i j + b * 1 =
        (Matrix.diagonal (fun _ : P => a)) i j - (-b) * 1
    by_cases h : i = j <;>
      simp only [Matrix.one_apply, Matrix.diagonal_apply, h, ite_true, ite_false, mul_one,
        mul_zero, sub_neg_eq_add, zero_add]
  rw [eq, ← Matrix.eval_charpoly, Matrix.charpoly_vecMulVec]
  simp [u, v, dotProduct, Finset.sum_const]; ring

private lemma determinant (a b : ℤ) :
    (weights a b).det.natAbs = 8 * (a - b).natAbs ^ 6 * (3 * a + 4 * b).natAbs := by
  let d := a - b
  have eq : weights a b = d • incidence + b • ones := by
    ext y x
    simp only [weights, incidence, ones, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> dsimp [d] <;> ring
  have gg :
    (weights a b) * (weights a b).transpose =
      (2 * d ^ 2) • (1 : Matrix P P ℤ) + (d ^ 2 + 6 * b * d + 7 * b ^ 2) • ones := by
    rw [eq, transpose_add, transpose_smul, transpose_smul,
      show ones.transpose = ones from rfl, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, Matrix.mul_smul, gram.1, gram.2.1, gram.2.2.1, gram.2.2.2]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply]
    change
      d * (d * (2 * (1 : Matrix P P ℤ) i j + ones i j)) + d * (b * (3 * ones i j)) +
          (b * (d * (3 * ones i j)) + b * (b * (7 * ones i j))) =
        _
    change
      _ =
        (2 * d ^ 2) * (1 : Matrix P P ℤ) i j + (d ^ 2 + 6 * b * d + 7 * b ^ 2) * ones i j
    ring
  have dd := congrArg Matrix.det gg; rw [det_mul, det_transpose, detScalar] at dd
  have sq : (weights a b).det ^ 2 = (8 * d ^ 6 * (3 * a + 4 * b)) ^ 2 := by
    dsimp [d] at dd ⊢; linear_combination dd
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e | e <;> rw [e] <;>
    simp [Int.natAbs_mul, Int.natAbs_pow, d]

private lemma sharp (a b : ℤ) (nz : (weights a b).det ≠ 0) :
    24 ≤ (weights a b).det.natAbs ∧
      ((weights a b).det.natAbs = 24 ↔ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0)) := by
  rw [determinant]; have non := Int.natAbs_ne_zero.mpr nz; rw [determinant] at non
  let x := (a - b).natAbs; let y := (3 * a + 4 * b).natAbs
  change 8 * x ^ 6 * y ≠ 0 at non; change 24 ≤ 8 * x ^ 6 * y ∧ (8 * x ^ 6 * y = 24 ↔ _)
  have xp : 0 < x := by
    by_contra! h
    have z : x = 0 := by omega
    simp [z] at non
  have yp : 0 < y := by
    by_contra! h
    have z : y = 0 := by omega
    simp [z] at non
  by_cases h : 2 ≤ x
  · have z := Nat.pow_le_pow_left h 6
    have v := Nat.mul_le_mul_left (8 * x ^ 6) (show 1 ≤ y by omega); norm_num at z v
    constructor
    · omega
    · constructor
      · omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [x] at h
  · have xx : x = 1 := by omega
    rw [xx]; norm_num; dsimp [x] at xx; dsimp [y]; omega

private lemma latticeIndex (f : Matrix P P ℤ) (nz : f.det ≠ 0) :
    Nat.card ((P → ℤ) ⧸ LinearMap.range (Matrix.toLin' f)) = f.det.natAbs := by
  let T := Matrix.toLin' f
  have inj : Function.Injective T := Matrix.mulVec_injective_of_det_ne_zero nz
  let E := LinearEquiv.ofInjective T inj
  have eq := Submodule.natAbs_det_equiv (LinearMap.range T) E
  change (LinearMap.det T).natAbs = _ at eq; rw [← eq]
  change (LinearMap.det (Matrix.toLin' f)).natAbs = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ P)]
  change (LinearMap.toMatrix' (Matrix.toLin' f)).det.natAbs = _
  rw [LinearMap.toMatrix'_toLin']

private def st {Γ : Type*} [Group Γ] (r : Γ →* Equiv.Perm P) (x : P) : Subgroup Γ :=
  (MulAction.stabilizer (Equiv.Perm P) x).comap r

private lemma mSt {Γ : Type*} [Group Γ] (r : Γ →* Equiv.Perm P) (x : P) (g : Γ) :
    g ∈ st r x ↔ r g x = x :=
  Iff.rfl

private lemma transitive :
    (∀ x : P, ∃ g : G, rep g 0 = x) ∧ ∀ y : P, ∃ g : G, lines g 0 = y := by
  refine ⟨fun x => (moves x 0).imp (fun _ h => h.1), ?_⟩; intro y
  obtain ⟨x, n⟩ := (show ∀ y : P, ∃ x : P, ¬inc x y by decide +kernel) y
  obtain ⟨g, _, h⟩ := moves x y; exact ⟨g, by simpa [n] using h⟩

private lemma separates (x y : P) : ∃ g : G, rep g x = x ∧ lines g y ≠ y := by
  obtain ⟨z, neq, e⟩ :=
    (show ∀ x y : P, ∃ z : P, z ≠ y ∧ (inc x z ↔ inc x y) by decide +kernel) x y
  obtain ⟨a, ax, ay⟩ := moves x y; obtain ⟨b, bx, bz⟩ := moves x z; simp only [e] at bz
  refine ⟨b * a⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← ax, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, bx, ax]
  · rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← ay, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, bz, ay]
    exact neq

private lemma indexSeven {Γ : Type*} [Group Γ] (r : Γ →* Equiv.Perm P)
    (full : ∀ x, ∃ g : Γ, r g 0 = x) : (st r 0).index = 7 := by
  let _fanoOrbitAction := MulAction.compHom P r
  have h : MulAction.orbit Γ (0 : P) = Set.univ := Set.eq_univ_of_forall full
  rw [Subgroup.index_eq_card]; change Nat.card (Γ ⧸ MulAction.stabilizer Γ (0 : P)) = 7
  rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Γ (0 : P)), h,
    Nat.card_congr (Equiv.Set.univ P), Nat.card_fin]

private lemma fieldDegree {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (H : Subgroup Gal(L/K)) :
    Module.finrank K (IntermediateField.fixedField H) = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [← IntermediateField.finrank_fixedField_eq_card, Module.finrank_mul_finrank,
    IntermediateField.finrank_fixedField_eq_card, mul_comm, H.card_mul_index,
    IsGalois.card_aut_eq_finrank]

private lemma fields {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (e : Gal(L/K) ≃* G) :
    let H := st (rep.comp e.toMonoidHom) 0
    let J := st (lines.comp e.toMonoidHom) 0
    let E := IntermediateField.fixedField H
    let F := IntermediateField.fixedField J
    Module.finrank K E = 7 ∧ Module.finrank K F = 7 ∧ ¬Nonempty (E ≃ₐ[K] F) := by
  intro H J E F
  refine
    ⟨(fieldDegree H).trans
        (indexSeven _
          (fun x => by
            obtain ⟨g, h⟩ := transitive.1 x
            exact ⟨e.symm g, by simpa using h⟩)),
      (fieldDegree J).trans
        (indexSeven _
          (fun x => by
            obtain ⟨g, h⟩ := transitive.2 x
            exact ⟨e.symm g, by simpa using h⟩)),
      ?_⟩
  rintro ⟨u⟩; let a := u.liftNormal L
  have up (x : E) : a x.val = (u x).val := u.liftNormal_commutes L x
  obtain ⟨g, hg, hj⟩ := separates (rep (e a) 0) 0; let γ := e.symm g; let δ := a⁻¹ * γ * a
  have δh : δ ∈ H := by
    change rep (e (a⁻¹ * γ * a)) 0 = 0
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, γ, e.apply_symm_apply, hg,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have fixes : δ ∈ E.fixingSubgroup :=
    (IntermediateField.fixingSubgroup_fixedField H).symm ▸ δh
  have γj : γ ∈ F.fixingSubgroup := by
    intro y; let z := u.symm y
    have yz : a z.val = y.val :=
      (up z).trans (congrArg Subtype.val (u.apply_symm_apply y))
    change γ y.val = y.val; rw [← yz]; apply a.symm.injective
    change δ z.val = a.symm (a z.val); rw [a.symm_apply_apply]
    exact fixes ⟨z.val, z.property⟩
  rw [show F.fixingSubgroup = J from IntermediateField.fixingSubgroup_fixedField J] at γj
  apply hj; have h : lines (e γ) 0 = 0 := γj; simpa [γ] using h

private lemma orbitFiber {Γ Y : Type*} [Group Γ] [MulAction Γ Y] (y : Y) (z : Y)
    (h : ∃ g : Γ, g • y = z) :
    Nat.card { g : Γ // g • y = z } = Nat.card (MulAction.stabilizer Γ y) := by
  obtain ⟨a, rfl⟩ := h
  let e : { g : Γ // g • y = a • y } ≃ MulAction.stabilizer Γ y :=
    {
      toFun := fun g =>
        ⟨a⁻¹ * g.val, by
          change (a⁻¹ * g.val) • y = y
          rw [mul_smul, g.property, inv_smul_smul]⟩,
      invFun := fun u =>
        ⟨a * u.val, by rw [mul_smul, show u.val • y = y from u.property]⟩,
      left_inv := fun g => Subtype.ext (by simp),
      right_inv := fun u => Subtype.ext (by simp) }
  exact Nat.card_congr e

private lemma fibComp {X Y Z : Type*} [Finite X] [Finite Y] (a : X → Y) (f : Y → Z)
    (z : Z) (n : ℕ) (cnt : ∀ y, Nat.card { x // a x = y } = n) :
    Nat.card { x // f (a x) = z } = Nat.card { y // f y = z } * n := by
  classical
  let S := { y // f y = z }; let _fanoFiberIndex := Fintype.ofFinite S
  let E : { x // f (a x) = z } ≃ ((y : S) × { x // a x = y.val }) :=
    { toFun := fun x => ⟨⟨a x.val, x.property⟩, x.val, rfl⟩,
      invFun := fun p => ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩,
      left_inv := fun _ => rfl,
      right_inv := by
        rintro ⟨⟨y, h⟩, ⟨x, eq⟩⟩; change a x = y at eq; subst y; rfl }
  rw [Nat.card_congr E, Nat.card_sigma]
  simp only [cnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card]
  rfl

private lemma quotientFibers {Γ Y Z : Type*} [Group Γ] [Finite Γ] [Finite Y]
    [MulAction Γ Y] [MulAction.IsPretransitive Γ Y] (θ : Γ →* Equiv.Perm P)
    (full : ∀ x, ∃ g : Γ, θ g 0 = x) (w : Y) (q : Y → Z) (onto : Function.Surjective q)
    (rel : ∀ u v, q u = q v ↔ ∃ h : st θ 0, h.val • u = v) :
    ∃ f : P → Z,
      Function.Surjective f ∧
        (∀ x y, f x = f y ↔ ∃ d : MulAction.stabilizer Γ w, θ d.val x = y) ∧
          ∀ z,
            Nat.card { x // f x = z } * Nat.card (st θ 0) =
              Nat.card { y // q y = z } * Nat.card (MulAction.stabilizer Γ w) := by
  classical
  choose a ha using full; let v (g : Γ) := g⁻¹ • w; let f (x : P) := q (v (a x))
  have same (b c : Γ) (eq : θ b 0 = θ c 0) : q (v b) = q (v c) := by
    apply (rel _ _).mpr
    have m : c⁻¹ * b ∈ st θ 0 := by
      change θ (c⁻¹ * b) 0 = 0
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, eq, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]
    exact ⟨⟨_, m⟩, by change (c⁻¹ * b) • (b⁻¹ • w) = _; rw [mul_smul, smul_inv_smul]⟩
  have fg (g : Γ) : f (θ g 0) = q (v g) := same _ _ (ha _)
  have vs : Function.Surjective v := by
    intro y
    obtain ⟨g, e⟩ := MulAction.exists_smul_eq Γ w y; exact ⟨g⁻¹, by simpa [v] using e⟩
  refine
    ⟨f, fun z => by
      obtain ⟨y, rfl⟩ := onto z; obtain ⟨g, rfl⟩ := vs y
      exact ⟨θ g 0, fg g⟩, ?_, ?_⟩
  · intro x y; constructor
    · intro eq; obtain ⟨h, m⟩ := (rel _ _).mp eq; let d := a y * h.val * (a x)⁻¹
      have fix : d • w = w := by
        change (a y * h.val * (a x)⁻¹) • w = w
        rw [mul_smul, mul_smul, show h.val • ((a x)⁻¹ • w) = (a y)⁻¹ • w from m,
          smul_inv_smul]
      refine ⟨⟨d, fix⟩, ?_⟩; change θ (a y * h.val * (a x)⁻¹) x = y
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
      rw [Equiv.Perm.inv_def,
        show (θ (a x)).symm x = 0 from (θ (a x)).symm_apply_eq.mpr (ha x).symm,
        show θ h.val 0 = 0 from h.property, ha]
    · rintro ⟨d, rfl⟩
      have e : θ (d.val * a x) 0 = θ d.val x := by rw [map_mul, Equiv.Perm.mul_apply, ha]
      rw [← e, fg]; change q (v (a x)) = q ((d.val * a x)⁻¹ • w)
      rw [_root_.mul_inv_rev, mul_smul, show d.val⁻¹ • w = w from (d⁻¹).property]
  · intro z; let _fanoPointAction := MulAction.compHom P θ
    have h1 :=
      fibComp (fun g : Γ => θ g 0) f z (Nat.card (st θ 0))
        (fun x => orbitFiber (Γ := Γ) (0 : P) x ⟨a x, ha x⟩)
    have h2 :=
      fibComp v q z (Nat.card (MulAction.stabilizer Γ w))
        (fun y => by
          let e :=
            Equiv.subtypeEquiv (Equiv.inv Γ) (p := fun g => v g = y) (q := fun g =>
              g • w = y) (fun _ => Iff.rfl)
          exact
            (Nat.card_congr e).trans (orbitFiber w y (MulAction.exists_smul_eq Γ w y)))
    rw [← h1, ← h2]; exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => by rw [fg]))

private lemma orbitCompare {Γ Z W : Type*} [Group Γ] (D : Subgroup Γ) [IsCyclic D]
    (a b : Γ →* Equiv.Perm P) (same : ∀ g, (a g).cycleType = (b g).cycleType) (f : P → Z)
    (h : P → W) (fs : Function.Surjective f) (hs : Function.Surjective h)
    (fr : ∀ x y, f x = f y ↔ ∃ d : D, a d.val x = y)
    (hr : ∀ x y, h x = h y ↔ ∃ d : D, b d.val x = y) :
    ∃ e : Z ≃ W, ∀ z, Nat.card { x // f x = z } = Nat.card { x // h x = e z } := by
  classical
  obtain ⟨g, gen⟩ := IsCyclic.exists_generator (α := D)
  obtain ⟨t, conj⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr (same g.val))
  let u : Equiv.Perm P := t
  have commute (d : D) (x : P) : u (a d.val x) = b d.val (u x) := by
    obtain ⟨i, hi⟩ := gen d; have ee := congrArg (fun z : Equiv.Perm P => z ^ i) conj
    change (u * a g.val * u⁻¹) ^ i = (b g.val) ^ i at ee
    rw [← hi, Subgroup.coe_zpow, map_zpow, map_zpow]
    have eq : u * (a g.val) ^ i * u⁻¹ = (b g.val) ^ i := by
      simpa only [conj_zpow] using ee
    exact
      congrArg (fun z : Equiv.Perm P => z x)
        (show u * (a g.val) ^ i = (b g.val) ^ i * u by rw [← eq]; group)
  have relation (x y : P) : f x = f y ↔ h (u x) = h (u y) := by
    rw [fr, hr]; constructor
    · rintro ⟨d, rfl⟩; exact ⟨d, (commute _ _).symm⟩
    · rintro ⟨d, e⟩; exact ⟨d, u.injective ((commute _ _).trans e)⟩
  choose F hf using fs; choose H hh using hs
  let e : Z ≃ W :=
    { toFun := fun z => h (u (F z)), invFun := fun z => f (u.symm (H z)),
      left_inv := fun z =>
        ((relation _ _).mpr (by rw [u.apply_symm_apply, hh])).trans (hf z),
      right_inv := fun z =>
        ((relation _ _).mp (hf _)).trans (by rw [u.apply_symm_apply, hh]) }
  exact
    ⟨e, fun z =>
      Nat.card_congr
        (Equiv.subtypeEquiv u (p := fun x => f x = z) (q := fun x => h x = e z)
          (fun x => by change f x = z ↔ h (u x) = h (u (F z)); rw [← relation, hf]))⟩

open NumberField Module
open scoped Pointwise

private lemma primeResidue {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    (p : Ideal R) [p.IsMaximal] (pn : p ≠ ⊥) : Finite p.ResidueField := by
  let _fanoPrimeQuot := Ring.HasFiniteQuotients.finiteQuotient pn
  exact Finite.of_surjective _ p.bijective_algebraMap_quotient_residueField.2

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

private abbrev Γ :=
  Gal(L/K)

private abbrev topPrimes (p : Ideal (𝓞 K)) :=
  p.primesOver (𝓞 L)

private noncomputable abbrev genericPrimeAction {A B Γ : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Group Γ] [MulSemiringAction Γ B] [SMulCommClass Γ A B] (p : Ideal A) :
    MulAction Γ (p.primesOver B) :=
  inferInstance

private noncomputable local instance fanoPrimesAction (p : Ideal (𝓞 K)) :
    MulAction Gal(L/K) (p.primesOver (𝓞 L)) :=
  genericPrimeAction p

set_option maxHeartbeats 800000 in
-- The orbit calculation uses both Galois actions and all three rings of integers.
private lemma primeModel (p : Ideal (𝓞 K)) [p.IsMaximal] (pn : p ≠ ⊥)
    (unr : p.ramificationIdxIn (𝓞 L) = 1) (w : topPrimes (L := L) p)
    (r : Γ (L := L) (K := K) →* Equiv.Perm P) (trans : ∀ x, ∃ g, r g 0 = x) :
    let H := st r 0
    let E := IntermediateField.fixedField H
    let D := MulAction.stabilizer Gal(L/K) w
    ∃ f : P → p.primesOver (𝓞 E),
      Function.Surjective f ∧
        (∀ x y, f x = f y ↔ ∃ d : D, r d.val x = y) ∧
          ∀ z, Nat.card { x // f x = z } = z.val.inertiaDeg (𝓞 K) := by
  classical
  intro H E D; let Y := topPrimes (L := L) p; let Z := p.primesOver (𝓞 E)
  let _fanoTopFieldGroup : IsGaloisGroup H E L :=
    IsGaloisGroup.of_fixedPoints_eq Gal(L/K) K L H E (by rfl)
  let _fanoTopIntegersGroup : IsGaloisGroup H (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  let _fanoFullIntegersGroup : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := inferInstance
  let _fanoPrimeResidue : Finite p.ResidueField := primeResidue p pn
  let q (y : Y) : Z :=
    ⟨y.val.under (𝓞 E), (Ideal.IsPrime.under _ _), (Ideal.LiesOver.tower_bot y.val _ p)⟩
  have onto : Function.Surjective q := by
    intro z
    let b : z.val.primesOver (𝓞 L) := Classical.choice inferInstance
    let u : Y := ⟨b.val, b.property.1, Ideal.LiesOver.trans b.val z.val p⟩
    exact ⟨u, Subtype.ext (b.val.over_def z.val).symm⟩
  have rel (u v : Y) : q u = q v ↔ ∃ h : H, h.val • u = v := by
    constructor
    · intro eq
      have same : u.val.under (𝓞 E) = v.val.under (𝓞 E) := congrArg Subtype.val eq
      let _fanoRelatedPrime : v.val.LiesOver (u.val.under (𝓞 E)) := ⟨same⟩
      obtain ⟨g, hg⟩ :=
        Ideal.exists_smul_eq_of_isGaloisGroup (u.val.under (𝓞 E)) u.val v.val H
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨h, rfl⟩; apply Subtype.ext
      exact (Ideal.under_smul (A := 𝓞 E) (g := h) (P := u.val)).symm
  let _fanoTransitivePrime : MulAction.IsPretransitive Gal(L/K) Y :=
    Ideal.isPretransitive_of_isGaloisGroup p Gal(L/K)
  let _fanoFiniteUpperPrimes : Finite Y :=
    Finite.of_surjective (fun g : Gal(L/K) => g • w)
      (fun y => MulAction.exists_smul_eq Gal(L/K) w y)
  obtain ⟨f, fs, fr, c⟩ := quotientFibers r trans w q onto rel
  refine ⟨f, fs, fr, ?_⟩; intro z
  have sub : Nat.card { y : Y // q y = z } = (z.val.primesOver (𝓞 L)).ncard := by
    let e : { y : Y // q y = z } ≃ z.val.primesOver (𝓞 L) :=
      {
        toFun := fun y =>
          ⟨y.val.val, y.val.property.1, ⟨(congrArg Subtype.val y.property).symm⟩⟩,
        invFun := fun y =>
          ⟨⟨y.val, y.property.1, Ideal.LiesOver.trans y.val z.val p⟩,
            Subtype.ext (y.val.over_def z.val).symm⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_coe_set_eq _)
  have Dcard : Nat.card D = p.inertiaDegIn (𝓞 L) := by
    have d : D = MulAction.stabilizer Gal(L/K) w.val := by
      ext g
      change g • w = w ↔ g • w.val = w.val
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [d, Ideal.card_stabilizer_eq (p := p) (P := w.val) (G := Gal(L/K)), unr, one_mul]
  let y : z.val.primesOver (𝓞 L) := Classical.choice inferInstance
  let _fanoOverBase := Ideal.LiesOver.trans y.val z.val p
  have yn : y.val ≠ ⊥ := by
    intro eq; apply pn
    rw [y.val.over_def p, eq, Ideal.under,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
  have zn : z.val ≠ ⊥ := by
    intro eq; apply pn
    rw [z.val.over_def p, eq, Ideal.under,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
  let _fanoIntermediatePrimeResidue := primeResidue z.val zn
  have topI : y.val.inertia Gal(L/K) = ⊥ :=
    Subgroup.card_eq_one.mp ((Ideal.card_inertia_eq_ramificationIdxIn p y.val).trans unr)
  have e1 : z.val.ramificationIdxIn (𝓞 L) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := H) z.val y.val,
      show y.val.inertia H = (y.val.inertia Gal(L/K)).subgroupOf H from
        (AddSubgroup.subgroupOf_inertia _ _).symm,
      topI, Subgroup.bot_subgroupOf]
    exact Nat.card_unique
  have fdeg : p.inertiaDegIn (𝓞 L) = z.val.inertiaDeg (𝓞 K) * z.val.inertiaDegIn (𝓞 L) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p y.val Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg z.val y.val H,
      Ideal.inertiaDeg_tower (R := 𝓞 K) z.val y.val]
  have fund :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn z.val (𝓞 L) H
  rw [e1, one_mul] at fund; have hc := c z; rw [sub, Dcard, fdeg] at hc
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  change Nat.card { x // f x = z } * Nat.card H = _ at hc; rw [hc, ← fund]; ring

private lemma cyclicDecomp (p : Ideal (𝓞 K)) [p.IsMaximal] (pn : p ≠ ⊥)
    (unr : p.ramificationIdxIn (𝓞 L) = 1) (w : topPrimes (L := L) p) :
    IsCyclic (MulAction.stabilizer Gal(L/K) w) := by
  have d : MulAction.stabilizer Gal(L/K) w = MulAction.stabilizer Gal(L/K) w.val := by
    ext g; change g • w = w ↔ g • w.val = w.val
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [d]; let _fanoBaseResidue := primeResidue p pn
  have wn : w.val ≠ ⊥ := by
    intro e; apply pn
    rw [w.val.over_def p, e, Ideal.under,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
  let _fanoBaseQField := Ideal.Quotient.field p
  let _fanoUpperQField := Ideal.Quotient.field w.val
  let _fanoBaseQFinite := Ring.HasFiniteQuotients.finiteQuotient pn
  let _fanoUpperQFinite := Ring.HasFiniteQuotients.finiteQuotient wn
  have i : w.val.inertia Gal(L/K) = ⊥ :=
    Subgroup.card_eq_one.mp ((Ideal.card_inertia_eq_ramificationIdxIn p w.val).trans unr)
  let h := Ideal.Quotient.stabilizerHom w.val p Gal(L/K); apply isCyclic_of_injective h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Ideal.Quotient.ker_stabilizerHom,
    show
      w.val.inertia (MulAction.stabilizer Gal(L/K) w.val) =
        (w.val.inertia Gal(L/K)).subgroupOf _
      from (AddSubgroup.subgroupOf_inertia _ _).symm,
    i, Subgroup.bot_subgroupOf]

private lemma primeSplitting (e : Gal(L/K) ≃* G) (p : Ideal (𝓞 K)) [p.IsMaximal]
    (pn : p ≠ ⊥) (unr : p.ramificationIdxIn (𝓞 L) = 1) :
    let E := IntermediateField.fixedField (st (rep.comp e.toMonoidHom) 0)
    let F := IntermediateField.fixedField (st (lines.comp e.toMonoidHom) 0)
    ∃ b : p.primesOver (𝓞 E) ≃ p.primesOver (𝓞 F),
      ∀ z, z.val.inertiaDeg (𝓞 K) = (b z).val.inertiaDeg (𝓞 K) := by
  let w : topPrimes (L := L) p := Classical.choice inferInstance
  let _fanoDecompCyclic := cyclicDecomp p pn unr w
  obtain ⟨f, fs, fr, fd⟩ :=
    primeModel p pn unr w (rep.comp e.toMonoidHom)
      (fun x => by obtain ⟨g, h⟩ := transitive.1 x; exact ⟨e.symm g, by simpa using h⟩)
  obtain ⟨h, hs, hr, hd⟩ :=
    primeModel p pn unr w (lines.comp e.toMonoidHom)
      (fun x => by obtain ⟨g, h⟩ := transitive.2 x; exact ⟨e.symm g, by simpa using h⟩)
  obtain ⟨b, cnt⟩ :=
    orbitCompare (MulAction.stabilizer Gal(L/K) w) _ _ (fun g => cycles (e g)) f h fs hs
      fr hr
  exact ⟨b, fun z => (fd z).symm.trans ((cnt z).trans (hd _))⟩

private lemma finiteIndex {M : Matrix P P ℤ}
    (finite : Finite ((P → ℤ) ⧸ LinearMap.range (Matrix.toLin' M))) : M.det ≠ 0 := by
  let N := (Matrix.toLin' M).range; let n := N.toAddSubgroup.index
  have nz : n ≠ 0 := (Nat.card_pos (α := (P → ℤ) ⧸ N)).ne'
  have pre (j : P) : ∃ v : P → ℤ, M *ᵥ v = n • (fun i => (1 : Matrix P P ℤ) i j) :=
    N.toAddSubgroup.nsmul_index_mem _
  choose v hv using pre; let C : Matrix P P ℤ := fun i j => v j i
  have eq : M * C = (n : ℤ) • (1 : Matrix P P ℤ) := by ext i j; exact congrFun (hv j) i
  have e := congrArg Matrix.det eq; rw [det_mul, det_smul, det_one, mul_one] at e
  intro zero; rw [zero, zero_mul] at e
  exact pow_ne_zero _ (Int.natCast_ne_zero.mpr nz) e.symm

private lemma castDetNonzero (N : Matrix P P ℤ) (nz : N.det ≠ 0) :
    IsUnit (N.map (Int.castRingHom ℚ)).det := by
  have h : (N.map (Int.castRingHom ℚ)).det = (N.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det N).symm
  rw [h, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.mpr nz

private lemma rational :
    ∃ E : (P → ℚ) ≃ₗ[ℚ] (P → ℚ),
      ∀ g : G, ∀ v : P → ℚ, ∀ i : P, E (v ∘ (rep g).symm) (lines g i) = E v i := by
  let M := incidence.map (Int.castRingHom ℚ)
  have nz : incidence.det ≠ 0 := by
    have e := determinant 1 0; norm_num at e
    exact fun h => by change (weights 1 0).det = 0 at h; simp [h] at e
  have u : IsUnit M.det := castDetNonzero incidence nz
  let E := M.toLinearEquiv (Pi.basisFun ℚ P) u
  have act (v : P → ℚ) : E v = M *ᵥ v := Matrix.toLin'_apply _ _
  refine ⟨E, ?_⟩; intro g v i; rw [act, act]
  change (∑ j, M (lines g i) j * v ((rep g).symm j)) = ∑ j, M i j * v j
  symm; apply Fintype.sum_equiv (rep g); intro x; rw [Equiv.symm_apply_apply]
  have eq : incidence (lines g i) (rep g x) = incidence i x := by
    simp only [incidence, weights, preservation]
  exact congrArg (fun z : ℤ => (z : ℚ) * v x) eq.symm

private lemma distinct (g : G) :
    (st rep 0).map (MulAut.conj g).toMonoidHom ≠ st lines 0 := by
  intro eq; obtain ⟨t, fix, moved⟩ := separates (rep g 0) 0; apply moved
  apply (mSt lines 0 t).mp; rw [← eq]
  have h : g⁻¹ * t * g ∈ st rep 0 := by
    change rep (g⁻¹ * t * g) 0 = 0
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, fix, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  exact ⟨_, h, by change g * (g⁻¹ * t * g) * g⁻¹ = t; group⟩

/-- **Equal prime splittings and the sharp point–line lattice index.**
In the Fano plane the seven points and seven lines have identical cycle lengths under
every invertible binary matrix. Their stabilizers are not conjugate. In a number-field
Galois realization the two fixed fields both have degree seven, are not isomorphic over
the base, and have matching residue degrees at every unramified finite prime.
The rational permutation representations are equivalent. An integral equivariant matrix
has entries a on incidences and b elsewhere, with absolute determinant
8 |a−b|⁶ |3a+4b|. If its image has finite index, that determinant is the index.
The minimum is 24, attained exactly by the incidence map and its negative.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 8.40(c), p. 150, with the orbit description of prime splitting on pp. 144–145.
The explicit point–line example and the integral index calculation are deductions;
no particular Galois realization is asserted. -/
public theorem fano_point_line_splitting_lattice_index :
    let G := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)
    let V (i : Fin 7) (j : Fin 3) : ZMod 2 := ((i.val + 1) / 2 ^ j.val : ℕ)
    let I (x y : Fin 7) := V x ⬝ᵥ V y = 0
    let N (a b : ℤ) : Matrix (Fin 7) (Fin 7) ℤ := fun y x => if I x y then a else b
    ∃ r l : G →* Equiv.Perm (Fin 7),
      (∀ g x, V (r g x) = g.val *ᵥ V x ∧ V (l g x) = g.inv.transpose *ᵥ V x) ∧
        (∀ g, (r g).cycleType = (l g).cycleType) ∧
          (∀ g : G,
              ((MulAction.stabilizer (Equiv.Perm (Fin 7)) (0 : Fin 7)).comap r).map
                  (MulAut.conj g).toMonoidHom ≠
                (MulAction.stabilizer (Equiv.Perm (Fin 7)) (0 : Fin 7)).comap l) ∧
            (∀ M : Matrix (Fin 7) (Fin 7) ℤ,
                (∀ g x y, M (l g y) (r g x) = M y x) ↔ ∃ a b, M = N a b) ∧
              (∀ a b : ℤ,
                  (N a b).det.natAbs = 8 * (a - b).natAbs ^ 6 * (3 * a + 4 * b).natAbs ∧
                    (Finite ((Fin 7 → ℤ) ⧸ (Matrix.toLin' (N a b)).range) ↔ (N a b).det ≠ 0) ∧
                      ((N a b).det ≠ 0 →
                        Nat.card ((Fin 7 → ℤ) ⧸ (Matrix.toLin' (N a b)).range) =
                            (N a b).det.natAbs ∧
                          24 ≤ (N a b).det.natAbs ∧
                            ((N a b).det.natAbs = 24 ↔
                              (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0)))) ∧
                (∃ T : (Fin 7 → ℚ) ≃ₗ[ℚ] (Fin 7 → ℚ),
                    ∀ g v i, T (v ∘ (r g).symm) (l g i) = T v i) ∧
                  (∀ (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
                    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
                    (e : Gal(L/K) ≃* G),
                    let E :=
                      IntermediateField.fixedField
                        ((MulAction.stabilizer (Equiv.Perm (Fin 7)) (0 : Fin 7)).comap
                          (r.comp e.toMonoidHom))
                    let F :=
                      IntermediateField.fixedField
                        ((MulAction.stabilizer (Equiv.Perm (Fin 7)) (0 : Fin 7)).comap
                          (l.comp e.toMonoidHom))
                    Module.finrank K E = 7 ∧
                      Module.finrank K F = 7 ∧
                        ¬Nonempty (E ≃ₐ[K] F) ∧
                          ∀ p : Ideal (𝓞 K),
                            ∀ [_fanoPrimeMax : p.IsMaximal],
                              p ≠ ⊥ →
                                p.ramificationIdxIn (𝓞 L) = 1 →
                                  ∃ b : p.primesOver (𝓞 E) ≃ p.primesOver (𝓞 F),
                                    ∀ z,
                                      z.val.inertiaDeg (𝓞 K) =
                                        (b z).val.inertiaDeg (𝓞 K)) := by
  intro G V I N
  refine
    ⟨rep, lines, fun g x =>
      ⟨encoding.1 _ (nonzero g x), encoding.1 _ (nonzero (dual g) x)⟩, cycles, distinct,
      classification, ?_, rational, ?_⟩
  · intro a b
    refine
      ⟨determinant a b,
        ⟨finiteIndex, fun h =>
          (Nat.card_pos_iff.mp ((latticeIndex _ h).symm ▸ Int.natAbs_pos.mpr h)).2⟩,
        fun h => ⟨latticeIndex _ h, sharp a b h⟩⟩
  · intro K L _ _ _ _ _ _ _ e E F; obtain ⟨ef, ff, n⟩ := fields e
    exact ⟨ef, ff, n, fun p _ nz un => primeSplitting e p nz un⟩


end Matrix.GeneralLinearGroup
