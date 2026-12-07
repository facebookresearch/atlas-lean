/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRTBlocks
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
The blocks of moduli `(8,12)` and `(40)` recombine modulo 24 and 40, and their
compatibility is tested modulo 8. The flattened and grouped moduli are both 120.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleFiniteNoncoprimeCRTBlocksTests

open HigherTupleFiniteNoncoprimeCRTTests (point point_read)

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev T := 𝟙_ Type
private abbrev J (i : Bool) := Fin (if i then 1 else 2)
private def M (ij : Sigma J) : ℕ := if ij.1 then 40 else if ij.2.val = 0 then 8 else 12
private abbrev inBlock (i : Bool) (j : J i) := M ⟨i, j⟩
private abbrev blockM (i : Bool) := Finset.univ.lcm (inBlock i)
private abbrev model (q : ℕ) : CommRingObj (C := Type) (ZMod q) :=
  PointwiseRingTest.typeCommRingObj (ZMod q)
private abbrev ringCasts (a b : ℕ) (h : a ∣ b) :
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a) := inferInstance

local notation "LCM[" m "]" => (Finset.univ.lcm m : ℕ)
local notation "D[" q "]" => higherInfinitesimalsTuple (ZMod q) 2 2
local notation "ring[" a "," b "," h "]" =>
  (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))

private theorem nonzero : ∀ i, M i ≠ 0 := by decide
private theorem blockNonzero (i : Bool) : blockM i ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun j _ ↦ nonzero ⟨i, j⟩
private abbrev flat := finiteNoncoprimeCRTTupleEquiv (T := T) M 2 2 nonzero
private abbrev inner (i : Bool) :=
  finiteNoncoprimeCRTTupleEquiv (T := T) (inBlock i) 2 2 (fun j ↦ nonzero ⟨i, j⟩)
private abbrev outer := finiteNoncoprimeCRTTupleEquiv (T := T) blockM 2 2 blockNonzero

private def values (ij : Sigma J) : Fin 2 → ZMod (M ij) :=
  if ij.1 then ![30, 10] else if ij.2.val = 0 then ![6, 2] else ![6, 6]
private theorem words : ∀ i a b c, values i a * values i b * values i c = 0 := by decide
private abbrev gl (i j : Sigma J) :=
  ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) (ZMod (Nat.gcd (M i) (M j)))
private abbrev gr (i j : Sigma J) :=
  ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) (ZMod (Nat.gcd (M i) (M j)))
private theorem residueAgreement : ∀ i j c, gl i j (values i c) = gr i j (values j c) :=
  by decide

private def inputs : FiniteCRTTupleFamily M 2 2 T := by
  refine ⟨fun i ↦ point (values i) (words i), ?_⟩
  intro i j
  apply hom_ext (ZMod (Nat.gcd (M i) (M j))) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  rw [Category.assoc, Category.assoc, map_coord, map_coord]
  change gl i j
      ((point (values i) (words i) ≫ coord (ZMod (M i)) 2 2 c) PUnit.unit) =
    gr i j
      ((point (values j) (words j) ≫ coord (ZMod (M j)) 2 2 c) PUnit.unit)
  rw [point_read, point_read]
  exact residueAgreement i j c

private abbrev grouped := finiteNoncoprimeCRTTupleBlocks M model ringCasts 2 2 nonzero inputs
private abbrev innerInputs (i : Bool) : FiniteCRTTupleFamily (inBlock i) 2 2 T :=
  ⟨fun j ↦ inputs.val ⟨i, j⟩, fun j l ↦ inputs.property ⟨i, j⟩ ⟨i, l⟩⟩

private abbrev read {q : ℕ} (z : T ⟶ D[q]) (c : Fin 2) :=
  (z ≫ coord (ZMod q) 2 2 c) PUnit.unit

private theorem invResidue {S : Type} [Fintype S] (m : S → ℕ) (hm : ∀ j, m j ≠ 0)
    (x : FiniteCRTTupleFamily m 2 2 T) (j : S) (c : Fin 2) :
    ZMod.castHom (Finset.dvd_lcm (f := m) (Finset.mem_univ j)) _
        (read ((finiteNoncoprimeCRTTupleEquiv m 2 2 hm).symm x) c) = read (x.val j) c := by
  let e := finiteNoncoprimeCRTTupleEquiv (T := T) m 2 2 hm
  have h := congrArg (fun a : FiniteCRTTupleFamily m 2 2 T ↦ a.val j) (e.apply_symm_apply x)
  let dvd : m j ∣ LCM[m] := Finset.dvd_lcm (Finset.mem_univ j)
  change e.symm x ≫ map 2 2 ring[m j,LCM[m],dvd] = x.val j at h
  have h' := congrArg (fun a : T ⟶ D[m j] ↦ a ≫ coord (ZMod (m j)) 2 2 c) h
  rw [Category.assoc, map_coord] at h'
  exact ConcreteCategory.congr_hom h' PUnit.unit

private def answer (q : ℕ) (c : Fin 2) : ZMod q := if c = 0 then 30 else 90

private theorem innerRead (i : Bool) (c : Fin 2) :
    read (grouped.val i) c = answer (blockM i) c := by
  change read ((inner i).symm (innerInputs i)) c = _
  apply finite_residue_ext (inBlock i) (fun j ↦ nonzero ⟨i,j⟩)
  intro j
  rw [invResidue]
  change read (point (values ⟨i,j⟩) (words ⟨i,j⟩)) c = _
  refine (point_read _ _ _).trans ?_
  have h : ∀ (ij : Sigma J) c,
      values ij c = ZMod.castHom
        (Finset.dvd_lcm (f := inBlock ij.1) (Finset.mem_univ ij.2)) _ (answer (blockM ij.1) c) :=
    by decide
  exact h ⟨i,j⟩ c

private theorem flatRead (c : Fin 2) : read (flat.symm inputs) c = answer LCM[M] c := by
  apply finite_residue_ext M nonzero
  intro j
  rw [invResidue]
  change read (point (values j) (words j)) c = _
  refine (point_read _ _ _).trans ?_
  exact (by decide : ∀ j c, values j c = ZMod.castHom
    (Finset.dvd_lcm (f := M) (Finset.mem_univ j)) _ (answer LCM[M] c)) j c

private theorem groupedRead (c : Fin 2) :
    read (outer.symm grouped) c = answer LCM[blockM] c := by
  apply finite_residue_ext blockM blockNonzero
  intro i
  rw [invResidue, innerRead]
  exact (by decide : ∀ (i : Bool) c, answer (blockM i) c =
    ZMod.castHom (Finset.dvd_lcm (f := blockM) (Finset.mem_univ i)) _ (answer LCM[blockM] c)) i c

example : read (grouped.val false) 0 = 6 ∧ read (grouped.val false) 1 = 18 ∧
    read (grouped.val true) 0 = 30 ∧ read (grouped.val true) 1 = 10 := by
  rw [innerRead, innerRead, innerRead, innerRead]
  decide

private theorem flatDvd : LCM[M] ∣ LCM[blockM] := by decide

private abbrev flatten : CommRingObjCat.mk (ZMod LCM[blockM]) ⟶ CommRingObjCat.mk (ZMod LCM[M]) :=
  ring[LCM[M],LCM[blockM],flatDvd]

private def iterated : T ⟶ D[LCM[M]] := outer.symm grouped ≫ map 2 2 flatten

private theorem iteratedRead (c : Fin 2) : read iterated c = answer LCM[M] c := by
  unfold iterated read
  rw [Category.assoc, map_coord, ← Category.assoc]
  change ZMod.castHom flatDvd (ZMod LCM[M]) (read (outer.symm grouped) c) = _
  rw [groupedRead]
  exact (by decide : ∀ c, ZMod.castHom flatDvd (ZMod LCM[M])
    (answer LCM[blockM] c) = answer LCM[M] c) c

example : read iterated 0 = 30 ∧ read iterated 1 = 90 ∧
    read (flat.symm inputs) 0 = 30 ∧ read (flat.symm inputs) 1 = 90 := by
  rw [iteratedRead, iteratedRead, flatRead, flatRead]
  decide

-- Replacing the second whole block by zero keeps its internal equations but loses agreement.
private abbrev zeroTuple : T ⟶ D[blockM true] :=
  point (fun _ ↦ 0) (by intro a b c; simp)

example : ¬ ∃ z : FiniteCRTTupleFamily blockM 2 2 T,
    z.val false = grouped.val false ∧ z.val true = zeroTuple := by
  rintro ⟨z, h₀, h₁⟩
  have h := z.property false true
  rw [h₀, h₁] at h
  have h' := congrArg (fun t : T ⟶ D[Nat.gcd (blockM false) (blockM true)] ↦
    t ≫ coord (ZMod (Nat.gcd (blockM false) (blockM true))) 2 2 0) h
  rw [Category.assoc, Category.assoc, map_coord, map_coord] at h'
  have h'' := ConcreteCategory.congr_hom h' PUnit.unit
  let q := ZMod (Nat.gcd (blockM false) (blockM true))
  let l := ZMod.castHom (Nat.gcd_dvd_left (blockM false) (blockM true)) q
  let r := ZMod.castHom (Nat.gcd_dvd_right (blockM false) (blockM true)) q
  change l (read (grouped.val false) 0) = r (read zeroTuple 0) at h''
  have hz : read zeroTuple 0 = 0 := point_read _ _ _
  rw [innerRead, hz, map_zero] at h''
  exact (by decide : l (answer (blockM false) 0) ≠ 0) h''

example : outer.symm grouped ≫ map 2 2 flatten = flat.symm inputs :=
  finiteNoncoprimeCRTTupleEquiv_symm_blocks (I := Bool) (J := J)
    M model ringCasts 2 2 nonzero inputs

end HigherTupleFiniteNoncoprimeCRTBlocksTests
