/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib

namespace MetaMathlibExt

open Matrix
open scoped commutatorElement

private abbrev K := ZMod 3
private abbrev G := Matrix.SpecialLinearGroup (Fin 2) K
private abbrev R := K × K × K × K

private def raw (g : G) : R := (g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1)

private def val : Fin 24 → R := ![(0, 1, 2, 0),
    (0, 1, 2, 1),
    (0, 1, 2, 2),
    (0, 2, 1, 0),
    (0, 2, 1, 1),
    (0, 2, 1, 2),
    (1, 0, 0, 1),
    (1, 0, 1, 1),
    (1, 0, 2, 1),
    (1, 1, 0, 1),
    (1, 1, 1, 2),
    (1, 1, 2, 0),
    (1, 2, 0, 1),
    (1, 2, 1, 0),
    (1, 2, 2, 2),
    (2, 0, 0, 2),
    (2, 0, 1, 2),
    (2, 0, 2, 2),
    (2, 1, 0, 2),
    (2, 1, 1, 1),
    (2, 1, 2, 0),
    (2, 2, 0, 2),
    (2, 2, 1, 0),
    (2, 2, 2, 1)]

private def matrix (i : Fin 24) : G :=
  let t := val i
  ⟨!![t.1, t.2.1; t.2.2.1, t.2.2.2], by
    rw [Matrix.det_fin_two]
    exact (by decide +kernel : ∀ j,
      (val j).1 * (val j).2.2.2 - (val j).2.1 * (val j).2.2.1 = 1) i⟩

private theorem raw_matrix (i : Fin 24) : raw (matrix i) = val i := by rfl

private theorem raw_inj : Function.Injective raw := by
  intro x y h
  have a := congrArg Prod.fst h
  have b := congrArg (fun t : R ↦ t.2.1) h
  have c := congrArg (fun t : R ↦ t.2.2.1) h
  have d := congrArg (fun t : R ↦ t.2.2.2) h
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d

private theorem onto : Function.Surjective matrix := by
  intro g
  have h := g.prop
  rw [Matrix.det_fin_two] at h
  obtain ⟨i, hi⟩ := (by decide +kernel : ∀ a b c d : K,
    a * d - b * c = 1 → ∃ i, val i = (a, b, c, d)) _ _ _ _ h
  exact ⟨i, raw_inj ((raw_matrix i).trans hi)⟩

private noncomputable def enumG : Fin 24 ≃ G :=
  Equiv.ofBijective matrix ⟨fun i j h ↦
    (by decide +kernel : Function.Injective val) (congrArg raw h), onto⟩

private def prodR (x y : R) : R :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private theorem raw_mul (g h : G) : raw (g * h) = prodR (raw g) (raw h) := by
  simp [raw, prodR, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private def count (m : R) := (Finset.univ.filter fun z : Fin 24 × Fin 24 ↦
  prodR (val z.1) (val z.2) = prodR m (prodR (val z.2) (val z.1))).card

private def fibers (g : G) := {z : G × G // ⁅z.1, z.2⁆ = g}

private theorem card_fiber (g : G) : Nat.card (fibers g) = count (raw g) := by
  let e := enumG.prodCongr enumG
  let S := Finset.univ.filter fun z : Fin 24 × Fin 24 ↦
    prodR (val z.1) (val z.2) = prodR (raw g) (prodR (val z.2) (val z.1))
  have h (z : Fin 24 × Fin 24) : z ∈ S ↔ ⁅(e z).1, (e z).2⁆ = g := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ⁅matrix z.1, matrix z.2⁆ = g
    rw [show (⁅matrix z.1, matrix z.2⁆ = g) ↔ matrix z.1 * matrix z.2 =
        g * (matrix z.2 * matrix z.1) by
      change _ * _ * _⁻¹ * _⁻¹ = _ ↔ _
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]]
    rw [← raw_inj.eq_iff, raw_mul, raw_mul, raw_mul, raw_matrix, raw_matrix]
  let t : S ≃ fibers g := e.subtypeEquiv (p := fun z ↦ z ∈ S)
    (q := fun z : G × G ↦ ⁅z.1, z.2⁆ = g) h
  exact (Nat.card_congr t.symm).trans (Nat.card_eq_finsetCard S)

private def expected (v : R) : ℕ :=
  if v = (1, 0, 0, 1) then 168 else if v = (2, 0, 0, 2) then 24 else
    if v.1 + v.2.2.2 = 0 then 64 else 0

private theorem count_eq (g : G) : Nat.card (fibers g) = expected (raw g) := by
  obtain ⟨i, rfl⟩ := onto g
  rw [card_fiber, raw_matrix]
  exact (by decide +kernel : ∀ i, count (val i) = expected (val i)) i

private def qindex : QuaternionGroup 2 → Fin 24
  | .a i => ![6, 0, 15, 3] i
  | .xa i => ![10, 19, 23, 14] i

private def quat : QuaternionGroup 2 →* G where
  toFun q := matrix (qindex q)
  map_one' := raw_inj rfl
  map_mul' x y := by
    apply raw_inj
    rw [raw_mul, raw_matrix, raw_matrix, raw_matrix]
    exact (by decide +kernel : ∀ i j : QuaternionGroup 2,
      val (qindex (i * j)) = prodR (val (qindex i)) (val (qindex j))) x y

private theorem quat_mem (g : G) : g ∈ quat.range ↔ expected (raw g) ≠ 0 := by
  obtain ⟨i, rfl⟩ := onto g
  change (∃ q, matrix (qindex q) = matrix i) ↔ _
  simp only [← raw_inj.eq_iff, raw_matrix]
  exact (by decide +kernel : ∀ i, (∃ q, val (qindex q) = val i) ↔ expected (val i) ≠ 0) i

private theorem derived : commutator G = quat.range := by
  rw [commutator_eq_closure]
  have h : commutatorSet G = (quat.range : Set G) := by
    ext g
    rw [SetLike.mem_coe, quat_mem, ← count_eq]
    change (∃ a b, ⁅a, b⁆ = g) ↔ _
    have hh : Finite (fibers g) := by unfold fibers; infer_instance
    rw [← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨⟨⟨(a, b), h⟩⟩, hh⟩
    · rintro ⟨⟨⟨⟨a, b⟩, h⟩⟩, _⟩; exact ⟨a, b, h⟩
  rw [h, Subgroup.closure_eq]

/-- **Commutator fibers in the special linear group over three**

The determinant-one matrices of size two over the field of three elements form a group of order
24. Its derived subgroup is quaternion of order eight: it consists of the two scalar matrices
and the six matrices of trace zero. Its quotient has order three. The identity has 168 ordered
commutator representations, minus the identity has 24, and each trace-zero matrix has 64.
No other matrix is a commutator.

Source: Paul Garrett, [Representations of GL(2) and SL(2) over finite fields](https://www-users.cse.umn.edu/~garrett/m/v/toy_GL2.pdf#page=20),
§§6–7, pp. 20–22. The subgroup and the exact counts for the field of three elements are derived
here. -/
public theorem commutator_fibers_in_the_special_linear_group_over_three :
    let H := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    Nat.card H = 24 ∧ Nonempty (QuaternionGroup 2 ≃* commutator H) ∧
    Nat.card (H ⧸ commutator H) = 3 ∧ ∀ g : H,
      (g ∈ commutator H ↔ g = 1 ∨ g = -1 ∨ Matrix.trace g.1 = 0) ∧
      Nat.card {z : H × H // ⁅z.1, z.2⁆ = g} =
        (if g = 1 then 168 else if g = -1 then 24 else if Matrix.trace g.1 = 0 then 64 else 0) := by
  dsimp only
  have hg : Nat.card G = 24 :=
    (Nat.card_congr enumG.symm).trans (Nat.card_fin _)
  have inj : Function.Injective quat := fun x y h ↦
    (by decide +kernel : Function.Injective (fun q ↦ val (qindex q))) (congrArg raw h)
  have hq : Nonempty (QuaternionGroup 2 ≃* commutator G) := by
    rw [derived]; exact ⟨MonoidHom.ofInjective inj⟩
  have hi := (commutator G).index_mul_card
  have h8 : Nat.card (commutator G) = 8 := (Nat.card_congr hq.some.symm.toEquiv).trans
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  rw [h8, hg] at hi
  refine ⟨hg, hq, (show (commutator G).index = 3 by omega), ?_⟩
  intro g
  have h1 : raw g = (1, 0, 0, 1) ↔ g = 1 := by
    exact raw_inj.eq_iff (a := g) (b := 1)
  have hm : raw g = (2, 0, 0, 2) ↔ g = -1 := by
    exact raw_inj.eq_iff (a := g) (b := -1)
  have ht : (raw g).1 + (raw g).2.2.2 = Matrix.trace g.1 := by
    simp [raw, Matrix.trace, Fin.sum_univ_two]
  constructor
  · rw [derived, quat_mem]; simp only [expected, h1, hm, ht]; split_ifs <;> simp_all
  · change Nat.card (fibers g) = _
    rw [count_eq]; simp only [expected, h1, hm, ht]

end MetaMathlibExt
