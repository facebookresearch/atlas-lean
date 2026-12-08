/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Algebra

/-!
# Wiedemann towers of binary fields

Starting with `ZMod 2`, each stage adjoins a root of `X² + previous * X + 1`,
where `previous` is the preceding tower generator (`1` at height zero). This module
defines the stages (`WiedemannTower.Stage`, `WiedemannTower.stage`), the carrier
abbreviation `WiedemannTower.Tower`, the coefficient inclusions
`WiedemannTower.inclusion`, the transported generators `WiedemannTower.generator`
and their multilinear products `WiedemannTower.monomial`, and proves
`WiedemannTower.binaryFields`: every stage is a field with `2 ^ (2 ^ n)` elements,
each inclusion is injective, there are `2 ^ n` generator-index subsets, and the
monomials form a binary basis giving the canonical `2 ^ n`-bit representation.
The proof proceeds by simultaneous induction on the height, showing each stage is
a field and both the defining quadratic and the auxiliary `X² + X + p` family are
root-free, via descent lemmas that push a hypothetical root down the tower using
coordinates from the degree-two power basis; inverses come from an explicit norm
argument, and the basis by induction over the two kinds of index subsets.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988); Benjamin E. Diamond and Jim Posen, *Succinct Arguments over Towers of Binary Fields*,
EUROCRYPT (2025), IACR ePrint 2023/1784.
-/

@[expose] public section

namespace WiedemannTower

noncomputable section

/-- A commutative binary algebra with the preceding tower generator. -/
structure Stage where
  Carrier : Type
  [commRing : CommRing Carrier]
  [algebra : Algebra (ZMod 2) Carrier]
  previous : Carrier

attribute [instance] Stage.commRing Stage.algebra

/-- The polynomial X² + p·X + 1 over a stage, where p is the stage's preceding generator; the
next stage is the quotient by it. -/
def quadratic (s : Stage) : Polynomial s.Carrier :=
  Polynomial.X ^ 2 + Polynomial.C s.previous * Polynomial.X + 1

/-- The base stage: the two-element field F₂, with preceding generator 1. -/
def base : Stage where
  Carrier := ZMod 2
  commRing := inferInstance
  algebra := inferInstance
  previous := 1

/-- The next stage: the quotient s[X]/(X² + p·X + 1) of the polynomial ring over the stage s,
where p is the preceding generator of s; its preceding generator is the class of X. -/
def next (s : Stage) : Stage where
  Carrier := AdjoinRoot (quadratic s)
  commRing := inferInstance
  algebra := inferInstance
  previous := AdjoinRoot.root (quadratic s)

/-- The stages of the tower: stage 0 is the base stage F₂, and stage n + 1 is the next stage of
stage n. -/
def stage : ℕ → Stage
  | 0 => base
  | n + 1 => next (stage n)

/-- The carrier of the stage of height `n`. -/
abbrev Tower (n : ℕ) : Type := (stage n).Carrier

/-- The natural coefficient homomorphism into the next polynomial quotient. -/
def inclusion (n : ℕ) : Tower n →+* Tower (n + 1) :=
  AdjoinRoot.of (quadratic (stage n))

/-- All preceding generators transported to a common stage. -/
def generator : (n : ℕ) → Fin n → Tower n
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (stage (n + 1)).previous
      (fun j => inclusion n (generator n j))

/-- The multilinear product associated to a subset of generator indices. -/
def monomial (n : ℕ) (S : Finset (Fin n)) : Tower n :=
  ∏ j ∈ S, generator n j

section Basic

/-- The non-leading part of `quadratic (stage n)` has degree below two. -/
private theorem quadratic_low_degree (n : ℕ) [Nontrivial (Tower n)] :
    (Polynomial.C (stage n).previous * Polynomial.X + 1 :
      Polynomial (Tower n)).degree < 2 := by
  have hmul : (Polynomial.C (stage n).previous * Polynomial.X :
      Polynomial (Tower n)).degree ≤ 1 := by
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    refine le_trans (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) ?_
    decide
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
  rw [Polynomial.degree_one]
  refine lt_of_le_of_lt (max_le_max hmul le_rfl) ?_
  decide

/-- `quadratic (stage n)` is monic. -/
private theorem quadratic_monic (n : ℕ) [Nontrivial (Tower n)] :
    (quadratic (stage n)).Monic := by
  unfold quadratic
  rw [add_assoc]
  exact Polynomial.monic_X_pow_add (quadratic_low_degree n)

/-- `quadratic (stage n)` has degree two. -/
private theorem quadratic_degree (n : ℕ) [Nontrivial (Tower n)] :
    (quadratic (stage n)).degree = 2 := by
  have hlow := quadratic_low_degree n
  have hX : (Polynomial.X ^ 2 : Polynomial (Tower n)).degree = 2 := Polynomial.degree_X_pow 2
  have hform : quadratic (stage n)
      = Polynomial.X ^ 2 + (Polynomial.C (stage n).previous * Polynomial.X + 1) := by
    unfold quadratic
    rw [add_assoc]
  rw [hform, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact hX
  · rw [hX]
    exact hlow

/-- `quadratic (stage n)` has positive degree. -/
private theorem quadratic_degree_pos (n : ℕ) [Nontrivial (Tower n)] :
    0 < (quadratic (stage n)).degree := by
  rw [quadratic_degree n]
  decide

/-- `quadratic (stage n)` has natural degree two. -/
private theorem quadratic_natDegree (n : ℕ) [Nontrivial (Tower n)] :
    (quadratic (stage n)).natDegree = 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (quadratic_degree n)

/-- The inclusion into the next stage is injective. -/
private theorem inclusion_injective (n : ℕ) [Nontrivial (Tower n)] :
    Function.Injective (inclusion n) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (quadratic_monic n)
    (quadratic_degree_pos n)

/-- Every stage is nontrivial. -/
private instance nontrivial_tower (n : ℕ) : Nontrivial (Tower n) := by
  induction n with
  | zero =>
      change Nontrivial (ZMod 2)
      exact ⟨0, 1, by decide⟩
  | succ n ih =>
      have hinj : Function.Injective (inclusion n) :=
        @inclusion_injective n ih
      obtain ⟨a, b, hab⟩ := ih
      exact ⟨inclusion n a, inclusion n b, fun h => hab (hinj h)⟩

/-- Every stage has characteristic two. -/
private instance charP_tower (n : ℕ) : CharP (Tower n) 2 := by
  induction n with
  | zero =>
      change CharP (ZMod 2) 2
      infer_instance
  | succ n ih =>
      exact @charP_of_injective_ringHom _ _ _ _ _ (inclusion_injective n) 2 ih

end Basic

section PowerBasis

/-- The power basis of each stage over the previous one. -/
private noncomputable def towerPowerBasis (n : ℕ) :
    PowerBasis (Tower n) (AdjoinRoot (quadratic (stage n))) :=
  AdjoinRoot.powerBasis' (quadratic_monic n)

/-- The power basis has dimension two. -/
private theorem towerPowerBasis_dim (n : ℕ) : (towerPowerBasis n).dim = 2 := by
  unfold towerPowerBasis
  rw [AdjoinRoot.powerBasis'_dim, quadratic_natDegree n]

/-- The power basis generator is the new root. -/
private theorem towerPowerBasis_gen (n : ℕ) :
    (towerPowerBasis n).gen = AdjoinRoot.root (quadratic (stage n)) :=
  AdjoinRoot.powerBasis'_gen _

/-- The dimension-two basis over `Fin 2`. -/
private noncomputable def towerBasis (n : ℕ) :
    Module.Basis (Fin 2) (Tower n) (AdjoinRoot (quadratic (stage n))) :=
  Module.Basis.reindex (towerPowerBasis n).basis (finCongr (towerPowerBasis_dim n))

/-- The basis value at `0` is one. -/
private theorem towerBasis_zero (n : ℕ) : towerBasis n 0 = 1 := by
  have h0 : ((finCongr (towerPowerBasis_dim n)).symm 0).val = 0 := rfl
  unfold towerBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, h0, pow_zero]

/-- The basis value at `1` is the new root. -/
private theorem towerBasis_one (n : ℕ) :
    towerBasis n 1 = AdjoinRoot.root (quadratic (stage n)) := by
  have h1 : ((finCongr (towerPowerBasis_dim n)).symm 1).val = 1 := rfl
  unfold towerBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, h1, pow_one,
    towerPowerBasis_gen]

/-- The scalar action unfolds to inclusion times the element. -/
private theorem tower_smul_def (n : ℕ) (a : Tower n)
    (x : AdjoinRoot (quadratic (stage n))) :
    a • x = AdjoinRoot.of (quadratic (stage n)) a * x := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- Every element of the next stage has coordinates over the previous stage. -/
private theorem tower_exists_coords_aux (n : ℕ) (r : AdjoinRoot (quadratic (stage n))) :
    ∃ a b : Tower n,
      r = AdjoinRoot.of (quadratic (stage n)) a
        + AdjoinRoot.of (quadratic (stage n)) b * AdjoinRoot.root (quadratic (stage n)) := by
  have hsum := Module.Basis.sum_repr (towerBasis n) r
  rw [Fin.sum_univ_two] at hsum
  set a := (towerBasis n).repr r 0 with ha
  set b := (towerBasis n).repr r 1 with hb
  refine ⟨a, b, ?_⟩
  rw [← hsum, towerBasis_zero, towerBasis_one, tower_smul_def, tower_smul_def, mul_one]

/-- Coordinates over the previous stage, in tower notation. -/
private theorem tower_exists_coords (n : ℕ) (r : Tower (n + 1)) :
    ∃ a b : Tower n,
      r = inclusion n a + inclusion n b * (stage (n + 1)).previous :=
  tower_exists_coords_aux n r

/-- The basis representation of an explicit combination. -/
private theorem tower_repr_form (n : ℕ) (a b : Tower n) :
    (towerBasis n).repr (AdjoinRoot.of (quadratic (stage n)) a
        + AdjoinRoot.of (quadratic (stage n)) b * AdjoinRoot.root (quadratic (stage n)))
      = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e0 : AdjoinRoot.of (quadratic (stage n)) a = a • towerBasis n 0 := by
    rw [towerBasis_zero, tower_smul_def, mul_one]
  have e1 : AdjoinRoot.of (quadratic (stage n)) b * AdjoinRoot.root (quadratic (stage n))
      = b • towerBasis n 1 := by
    rw [towerBasis_one, tower_smul_def]
  simp only [e0, e1, map_add, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- Coordinates over the previous stage are unique. -/
private theorem tower_coords_unique_aux (n : ℕ) (a b c d : Tower n)
    (h : AdjoinRoot.of (quadratic (stage n)) a
          + AdjoinRoot.of (quadratic (stage n)) b * AdjoinRoot.root (quadratic (stage n))
        = AdjoinRoot.of (quadratic (stage n)) c
          + AdjoinRoot.of (quadratic (stage n)) d * AdjoinRoot.root (quadratic (stage n))) :
    a = c ∧ b = d := by
  have hrepr := congrArg (towerBasis n).repr h
  rw [tower_repr_form, tower_repr_form] at hrepr
  have h0 := congrArg (fun l : Fin 2 →₀ Tower n => l 0) hrepr
  have h1 := congrArg (fun l : Fin 2 →₀ Tower n => l 1) hrepr
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- Coordinate uniqueness, in tower notation. -/
private theorem tower_coords_unique (n : ℕ) (a b c d : Tower n)
    (h : inclusion n a + inclusion n b * (stage (n + 1)).previous
        = inclusion n c + inclusion n d * (stage (n + 1)).previous) :
    a = c ∧ b = d :=
  tower_coords_unique_aux n a b c d h

/-- The defining relation of the new generator. -/
private theorem tower_root_rel (n : ℕ) :
    (stage (n + 1)).previous ^ 2
      + inclusion n (stage n).previous * (stage (n + 1)).previous + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (quadratic (stage n))
  unfold quadratic at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  exact h

/-- The squared generator in terms of lower-degree terms. -/
private theorem tower_root_sq (n : ℕ) :
    (stage (n + 1)).previous ^ 2
      = inclusion n (stage n).previous * (stage (n + 1)).previous + 1 := by
  have h := tower_root_rel n
  rw [add_assoc] at h
  have hneg := eq_neg_of_add_eq_zero_left h
  rw [CharTwo.neg_eq] at hneg
  exact hneg

end PowerBasis

section Descent

/-- The auxiliary polynomial X² + X + p over a stage. -/
private def aux (s : Stage) : Polynomial s.Carrier :=
  Polynomial.X ^ 2 + Polynomial.X + Polynomial.C s.previous

/-- Over a field stage, a root of the next quadratic forces a root of the auxiliary
polynomial below. -/
private theorem descent_quad_aux (n : ℕ) (hF : IsField (Tower n))
    (hA : ∀ r : Tower n, (aux (stage n)).eval r ≠ 0) (r : Tower (n + 1))
    (hr : (quadratic (stage (n + 1))).eval r = 0) : False := by
  obtain ⟨a, b, rfl⟩ := tower_exists_coords n r
  simp only [quadratic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hr
  rw [CharTwo.add_sq, mul_pow] at hr
  ring_nf at hr
  rw [tower_root_sq] at hr
  ring_nf at hr
  have key : inclusion n (a ^ 2 + b ^ 2 + b + 1)
      + inclusion n (b ^ 2 * (stage n).previous + a + b * (stage n).previous)
        * (stage (n + 1)).previous = 0 := by
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination hr
  have hcoords := tower_coords_unique n _ _ 0 0 (by
    simp only [map_zero, zero_mul, add_zero]
    exact key)
  obtain ⟨hC1, hC2⟩ := hcoords
  have hpt : (stage n).previous ^ 2 * (b ^ 2 + b) ^ 2 + (b ^ 2 + b) + 1 = 0 := by
    linear_combination hC1 + ((stage n).previous * (b ^ 2 + b) - a) * hC2
  have ht0 : b ^ 2 + b ≠ 0 := by
    intro ht0
    rw [ht0] at hpt
    simp at hpt
  obtain ⟨u, hut⟩ := IsField.mul_inv_cancel hF ht0
  have h2n : (2 : Tower n) = 0 := CharTwo.two_eq_zero
  have haux0 : (aux (stage n)).eval (u + (stage n).previous) = 0 := by
    simp only [aux, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [CharTwo.add_sq]
    linear_combination u ^ 2 * hpt
      - ((stage n).previous ^ 2 * (1 + (b ^ 2 + b) * u) + u) * hut
      + (stage n).previous * h2n
  exact hA _ haux0

/-- A root of the next auxiliary polynomial forces a root of the one below. -/
private theorem descent_aux_aux (n : ℕ)
    (hA : ∀ r : Tower n, (aux (stage n)).eval r ≠ 0) (w : Tower (n + 1))
    (hw : (aux (stage (n + 1))).eval w = 0) : False := by
  obtain ⟨c, d, rfl⟩ := tower_exists_coords n w
  simp only [aux, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hw
  rw [CharTwo.add_sq, mul_pow] at hw
  ring_nf at hw
  rw [tower_root_sq] at hw
  ring_nf at hw
  have key : inclusion n (c ^ 2 + d ^ 2 + c)
      + inclusion n (d ^ 2 * (stage n).previous + d + 1)
        * (stage (n + 1)).previous = 0 := by
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination hw
  have hcoords := tower_coords_unique n _ _ 0 0 (by
    simp only [map_zero, zero_mul, add_zero]
    exact key)
  obtain ⟨hC3, hC4⟩ := hcoords
  have haux0 : (aux (stage n)).eval ((stage n).previous * d) = 0 := by
    simp only [aux, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (stage n).previous * hC4
  exact hA _ haux0

/-- Each stage over a field stage is itself a field, given no roots below. -/
private theorem isField_succ (n : ℕ) (hF : IsField (Tower n))
    (hQ : ∀ r : Tower n, (quadratic (stage n)).eval r ≠ 0) :
    IsField (Tower (n + 1)) := by
  refine IsField.mk ⟨0, 1, zero_ne_one⟩ mul_comm ?_
  intro r hr
  obtain ⟨a, b, rfl⟩ := tower_exists_coords n r
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp at hr
  have hN : a ^ 2 + a * b * (stage n).previous + b ^ 2 ≠ 0 := by
    intro hN
    by_cases hb : b = 0
    · subst hb
      simp only [mul_zero, zero_mul, pow_two, add_zero] at hN
      let _ : Field (Tower n) := hF.toField
      rcases mul_eq_zero.mp hN with ha | ha
      · exact hab ⟨ha, rfl⟩
      · exact hab ⟨ha, rfl⟩
    · obtain ⟨u, hut⟩ := IsField.mul_inv_cancel hF hb
      have hroot : (quadratic (stage n)).eval (a * u) = 0 := by
        simp only [quadratic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        linear_combination u ^ 2 * hN - (a * u * (stage n).previous + 1 + b * u) * hut
      exact hQ _ hroot
  obtain ⟨M, hM⟩ := IsField.mul_inv_cancel hF hN
  refine ⟨(inclusion n a + inclusion n b
    * ((stage (n + 1)).previous + inclusion n (stage n).previous)) * inclusion n M, ?_⟩
  have hM' : inclusion n (a ^ 2 + a * b * (stage n).previous + b ^ 2)
      * inclusion n M = 1 := by
    have h := congrArg (inclusion n) hM
    simp only [map_mul, map_one] at h
    exact h
  have hrc : (inclusion n a + inclusion n b * (stage (n + 1)).previous)
      * (inclusion n a + inclusion n b
        * ((stage (n + 1)).previous + inclusion n (stage n).previous))
      = inclusion n (a ^ 2 + a * b * (stage n).previous + b ^ 2) := by
    simp only [map_add, map_mul, map_pow]
    linear_combination (inclusion n b ^ 2) * tower_root_rel n
      + (inclusion n a * inclusion n b * (stage (n + 1)).previous - inclusion n b ^ 2)
        * (CharTwo.two_eq_zero (R := Tower (n + 1)))
  rw [← mul_assoc, hrc]
  exact hM'

/-- Every stage is a field, and both polynomial families are root-free over their stage. -/
private theorem tower_field_aux : ∀ n : ℕ,
    IsField (Tower n)
      ∧ (∀ r : Tower n, (quadratic (stage n)).eval r ≠ 0)
      ∧ (∀ r : Tower n, (aux (stage n)).eval r ≠ 0) := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have h : IsField (ZMod 2) := by
          refine IsField.mk ⟨0, 1, by decide⟩ mul_comm ?_
          intro a ha
          have hall : ∀ a : ZMod 2, a ≠ 0 → ∃ b, a * b = 1 := by decide
          exact hall a ha
        exact h
      · have key : ∀ r : ZMod 2, r ^ 2 + r + 1 ≠ 0 := by decide
        have h' : ∀ r : base.Carrier, (quadratic base).eval r ≠ 0 := by
          intro r
          have hp : base.previous = 1 := rfl
          have heval : (quadratic base).eval r = r ^ 2 + r + 1 := by
            simp only [quadratic, hp, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
              one_mul]
          rw [heval]
          exact key r
        exact h'
      · have key : ∀ r : ZMod 2, r ^ 2 + r + 1 ≠ 0 := by decide
        have h' : ∀ r : base.Carrier, (aux base).eval r ≠ 0 := by
          intro r
          have hp : base.previous = 1 := rfl
          have heval : (aux base).eval r = r ^ 2 + r + 1 := by
            simp only [aux, hp, Polynomial.eval_add, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]
          rw [heval]
          exact key r
        exact h'
  | succ n ih =>
      obtain ⟨hF, hQ, hA⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · exact isField_succ n hF hQ
      · intro r hr
        exact descent_quad_aux n hF hA r hr
      · intro r hr
        exact descent_aux_aux n hA r hr

end Descent

section Cardinality

/-- Every stage is a field. -/
private theorem tower_isField (n : ℕ) : IsField (Tower n) := (tower_field_aux n).1

/-- Every stage is finite. -/
private instance towerFintype : ∀ n, Fintype (Tower n) := by
  intro n
  induction n with
  | zero =>
      change Fintype (ZMod 2)
      infer_instance
  | succ n ih =>
      exact @Fintype.ofEquiv (Tower (n + 1)) (Fin 2 →₀ Tower n)
        (@Finsupp.fintype (Fin 2) (Tower n) inferInstance inferInstance inferInstance ih)
        (towerBasis n).repr.toEquiv.symm

/-- The next stage squares the element count. -/
private theorem tower_card_succ (n : ℕ) :
    Fintype.card (Tower (n + 1)) = Fintype.card (Tower n) ^ 2 := by
  have e : Tower (n + 1) ≃ (Fin 2 →₀ Tower n) := (towerBasis n).repr.toEquiv
  rw [Fintype.card_congr e,
    Fintype.card_congr (Finsupp.equivFunOnFinite),
    Fintype.card_congr (finTwoArrowEquiv (Tower n)), Fintype.card_prod, pow_two]

/-- Every stage has `2 ^ (2 ^ n)` elements. -/
private theorem tower_nat_card (n : ℕ) : Nat.card (Tower n) = 2 ^ (2 ^ n) := by
  induction n with
  | zero =>
      rw [Nat.card_eq_fintype_card]
      have h2 : Fintype.card (Tower 0) = 2 := ZMod.card 2
      rw [h2]
      norm_num
  | succ n ih =>
      rw [Nat.card_eq_fintype_card, tower_card_succ, ← Nat.card_eq_fintype_card, ih,
        ← pow_mul]
      congr 1

/-- There are `2 ^ n` subsets of generator indices. -/
private theorem tower_finset_card (n : ℕ) :
    Fintype.card (Finset (Fin n)) = 2 ^ n := by
  rw [Fintype.card_finset, Fintype.card_fin]

end Cardinality

section Generators

/-- The last generator is the new previous element. -/
private theorem generator_last (n : ℕ) :
    generator (n + 1) (Fin.last n) = (stage (n + 1)).previous := by
  simp only [generator, Fin.lastCases_last]

/-- The non-last generators are transported from below. -/
private theorem generator_castSucc (n : ℕ) (i : Fin n) :
    generator (n + 1) i.castSucc = inclusion n (generator n i) := by
  simp only [generator, Fin.lastCases_castSucc]

/-- The last index is never in a transported subset. -/
private theorem last_not_mem_map (n : ℕ) (T : Finset (Fin n)) :
    Fin.last n ∉ Finset.map Fin.castSuccEmb T := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  have hi' : i.castSucc = Fin.last n := hi
  exact Fin.castSucc_ne_last i hi'

/-- Monomials over transported subsets come from below. -/
private theorem monomial_map_castSucc (n : ℕ) (T : Finset (Fin n)) :
    monomial (n + 1) (Finset.map Fin.castSuccEmb T) = inclusion n (monomial n T) := by
  unfold monomial
  rw [Finset.prod_map, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact generator_castSucc n i

/-- Monomials over subsets containing the last index pick up the new generator. -/
private theorem monomial_insert_last (n : ℕ) (T : Finset (Fin n)) :
    monomial (n + 1) (insert (Fin.last n) (Finset.map Fin.castSuccEmb T))
      = (stage (n + 1)).previous * inclusion n (monomial n T) := by
  have hmap : (∏ x ∈ Finset.map Fin.castSuccEmb T, generator (n + 1) x)
      = inclusion n (∏ j ∈ T, generator n j) := monomial_map_castSucc n T
  unfold monomial
  rw [Finset.prod_insert (last_not_mem_map n T), generator_last, hmap]

/-- Restriction of an index subset to the previous stage. -/
private def downFinset (n : ℕ) (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.castSucc ∈ S)

/-- Membership in a restricted transported subset. -/
private theorem mem_map_down (n : ℕ) (S : Finset (Fin (n + 1))) (i : Fin n) :
    i.castSucc ∈ Finset.map Fin.castSuccEmb (downFinset n S) ↔ i.castSucc ∈ S := by
  simp only [downFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', hi', heq⟩
    have heq' : i'.castSucc = i.castSucc := heq
    have hii : i' = i := Fin.castSucc_inj.mp heq'
    rw [hii] at hi'
    exact hi'
  · intro h
    exact ⟨i, h, rfl⟩

/-- Every index subset either avoids the last index or inserts it over a restriction. -/
private theorem finset_classify (n : ℕ) (S : Finset (Fin (n + 1))) :
    (Fin.last n ∉ S ∧ S = Finset.map Fin.castSuccEmb (downFinset n S))
      ∨ (Fin.last n ∈ S
        ∧ S = insert (Fin.last n) (Finset.map Fin.castSuccEmb (downFinset n S))) := by
  by_cases hL : Fin.last n ∈ S
  · refine Or.inr ⟨hL, ?_⟩
    ext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [Finset.mem_insert, mem_map_down n S i]
      simp [Fin.castSucc_ne_last i]
    · simp [hL]
  · refine Or.inl ⟨hL, ?_⟩
    ext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact (mem_map_down n S i).symm
    · have hR := last_not_mem_map n (downFinset n S)
      simp [hL, hR]

/-- The `ZMod 2` algebra map commutes with inclusion. -/
private theorem tower_zmod_algebraMap (n : ℕ) (c : ZMod 2) :
    algebraMap (ZMod 2) (Tower (n + 1)) c
      = inclusion n (algebraMap (ZMod 2) (Tower n) c) := by
  change algebraMap (ZMod 2) (AdjoinRoot (quadratic (stage n))) c = _
  rw [AdjoinRoot.algebraMap_eq']
  rfl

/-- A `ZMod 2` scalar on `x * inclusion n y` moves onto `y`. -/
private theorem tower_zmod_smul_mul (n : ℕ) (c : ZMod 2) (y : Tower n) (x : Tower (n + 1)) :
    c • (x * inclusion n y) = x * inclusion n (c • y) := by
  simp only [Algebra.smul_def, tower_zmod_algebraMap, map_mul]
  ring

end Generators

section Basis

/-- Restriction undoes transporting a subset. -/
private theorem downFinset_map (n : ℕ) (T : Finset (Fin n)) :
    downFinset n (Finset.map Fin.castSuccEmb T) = T := by
  ext i
  simp only [downFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨i', hi', heq⟩
    have heq' : i'.castSucc = i.castSucc := heq
    have hii : i' = i := Fin.castSucc_inj.mp heq'
    rw [hii] at hi'
    exact hi'
  · intro h
    exact ⟨i, h, rfl⟩

/-- Restriction ignores an inserted last index. -/
private theorem downFinset_insert (n : ℕ) (T : Finset (Fin n)) :
    downFinset n (insert (Fin.last n) (Finset.map Fin.castSuccEmb T)) = T := by
  ext i
  simp only [downFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map]
  constructor
  · rintro (hEq | ⟨i', hi', heq⟩)
    · exact absurd hEq (Fin.castSucc_ne_last i)
    · have heq' : i'.castSucc = i.castSucc := heq
      have hii : i' = i := Fin.castSucc_inj.mp heq'
      rw [hii] at hi'
      exact hi'
  · intro h
    exact Or.inr ⟨i, h, rfl⟩

/-- Index subsets above correspond to a subset below with a last-index bit. -/
private def finsetSuccEquiv (n : ℕ) : Finset (Fin n) × Fin 2 ≃ Finset (Fin (n + 1)) where
  toFun p :=
    if p.2 = 0 then Finset.map Fin.castSuccEmb p.1
    else insert (Fin.last n) (Finset.map Fin.castSuccEmb p.1)
  invFun S := (downFinset n S, if Fin.last n ∈ S then 1 else 0)
  left_inv := by
    rintro ⟨T, i⟩
    by_cases hi : i = 0
    · subst hi
      simp [downFinset_map]
    · have h1 : i = 1 := Fin.eq_one_of_ne_zero i hi
      subst h1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [downFinset_insert, hne]
  right_inv := by
    intro S
    by_cases hL : Fin.last n ∈ S
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hL, ↓reduceIte, Fin.isValue, hne]
      rcases finset_classify n S with ⟨hL', _⟩ | ⟨_, hS⟩
      · exact absurd hL hL'
      · exact hS.symm
    · simp only [hL, ↓reduceIte, Fin.isValue]
      rcases finset_classify n S with ⟨_, hS⟩ | ⟨hL', _⟩
      · exact hS.symm
      · exact absurd hL' hL

/-- Given a monomial basis below, the smulTower basis at `(T, 0)` is the transported monomial. -/
private theorem smulTower_succ_zero (n : ℕ)
    (b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n))
    (hb : ∀ S, b S = monomial n S) (T : Finset (Fin n)) :
    (b.smulTower (towerBasis n)) (T, 0)
      = monomial (n + 1) (Finset.map Fin.castSuccEmb T) := by
  rw [Module.Basis.smulTower_apply, towerBasis_zero, hb]
  have hsmul : monomial n T • (1 : AdjoinRoot (quadratic (stage n)))
      = AdjoinRoot.of (quadratic (stage n)) (monomial n T) := by
    rw [tower_smul_def, mul_one]
  rw [hsmul]
  exact (monomial_map_castSucc n T).symm

/-- Given a monomial basis below, the smulTower basis at `(T, 1)` picks up the new generator. -/
private theorem smulTower_succ_one (n : ℕ)
    (b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n))
    (hb : ∀ S, b S = monomial n S) (T : Finset (Fin n)) :
    (b.smulTower (towerBasis n)) (T, 1)
      = monomial (n + 1) (insert (Fin.last n) (Finset.map Fin.castSuccEmb T)) := by
  rw [Module.Basis.smulTower_apply, towerBasis_one, hb]
  have hsmul : monomial n T • AdjoinRoot.root (quadratic (stage n))
      = AdjoinRoot.root (quadratic (stage n))
        * AdjoinRoot.of (quadratic (stage n)) (monomial n T) := by
    rw [tower_smul_def, mul_comm]
  rw [hsmul]
  exact (monomial_insert_last n T).symm

/-- Given a monomial basis below, the reindexed smulTower basis takes monomial values. -/
private theorem reindex_smulTower_eq_monomial (n : ℕ)
    (b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n))
    (hb : ∀ S, b S = monomial n S) (S : Finset (Fin (n + 1))) :
    ((b.smulTower (towerBasis n)).reindex (finsetSuccEquiv n)) S
      = monomial (n + 1) S := by
  have key : ∀ p : Finset (Fin n) × Fin 2,
      ((b.smulTower (towerBasis n)).reindex (finsetSuccEquiv n)) ((finsetSuccEquiv n) p)
        = monomial (n + 1) ((finsetSuccEquiv n) p) := by
    rintro ⟨T, i⟩
    rw [Module.Basis.reindex_apply]
    have hsymm : (finsetSuccEquiv n).symm ((finsetSuccEquiv n) (T, i)) = (T, i) :=
      (finsetSuccEquiv n).symm_apply_apply (T, i)
    rw [hsymm]
    by_cases hi : i = 0
    · subst hi
      have he : (finsetSuccEquiv n) (T, 0) = Finset.map Fin.castSuccEmb T := rfl
      rw [he]
      exact smulTower_succ_zero n b hb T
    · have h1 : i = 1 := Fin.eq_one_of_ne_zero i hi
      subst h1
      have he : (finsetSuccEquiv n) (T, 1)
          = insert (Fin.last n) (Finset.map Fin.castSuccEmb T) := rfl
      rw [he]
      exact smulTower_succ_one n b hb T
  have hS : S = (finsetSuccEquiv n) ((finsetSuccEquiv n).symm S) :=
    ((finsetSuccEquiv n).apply_symm_apply S).symm
  rw [hS]
  exact key _

/-- The empty index type has a unique subset. -/
private instance uniqueFinsetFinZero : Unique (Finset (Fin 0)) where
  default := ∅
  uniq := fun _ => Finset.eq_empty_iff_forall_notMem.mpr (fun j _ => Fin.elim0 j)

/-- Monomials at height zero are trivial. -/
private theorem monomial_zero_eq_one (S : Finset (Fin 0)) : monomial 0 S = 1 := by
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j _ => Fin.elim0 j)
  rw [hS]
  exact Finset.prod_empty

/-- The multilinear monomials form a binary basis at every stage. -/
private theorem tower_basis_exists (n : ℕ) :
    ∃ b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n),
      ∀ S, b S = monomial n S := by
  induction n with
  | zero =>
      refine ⟨Module.Basis.singleton (Finset (Fin 0)) (Tower 0), fun S => ?_⟩
      have h1 : (Module.Basis.singleton (Finset (Fin 0)) (Tower 0)) S = 1 :=
        Module.Basis.singleton_apply _ _ _
      have h2 : monomial 0 S = 1 := monomial_zero_eq_one S
      exact h1.trans h2.symm
  | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨(b.smulTower (towerBasis n)).reindex (finsetSuccEquiv n),
        reindex_smulTower_eq_monomial n b hb⟩

/-- **Wiedemann towers of binary fields.** Starting with `ZMod 2`, successively quotient by
`X² + previous * X + 1`, where the preceding generator at height zero is one.
Each stage is a field with `2^(2^n)` elements, and the natural coefficient map embeds it
as a subfield of the next stage. Products of the transported generators over subsets of
`Fin n` form a binary basis. The unique coefficients, indexed by these `2^n` subsets,
give the canonical `2^n`-bit representation.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988); Benjamin E. Diamond and Jim Posen, *Succinct Arguments over Towers of Binary Fields*,
EUROCRYPT (2025), IACR ePrint 2023/1784. -/
public theorem binaryFields (n : ℕ) :
    IsField (Tower n) ∧
    Nat.card (Tower n) = 2 ^ (2 ^ n) ∧
    Function.Injective (inclusion n) ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    ∃ b : Module.Basis (Finset (Fin n)) (ZMod 2) (Tower n),
      (∀ S, b S = monomial n S) ∧
      ∀ x : Tower n, ∃! c : Finset (Fin n) → ZMod 2, x = ∑ S, c S • b S := by
  obtain ⟨b, hb⟩ := tower_basis_exists n
  refine ⟨tower_isField n, tower_nat_card n, inclusion_injective n, tower_finset_card n,
    b, hb, fun x => ?_⟩
  simpa [Module.Basis.equivFun_symm_apply, eq_comm] using
    b.equivFun.symm.bijective.existsUnique x

end Basis

end

end WiedemannTower

end
