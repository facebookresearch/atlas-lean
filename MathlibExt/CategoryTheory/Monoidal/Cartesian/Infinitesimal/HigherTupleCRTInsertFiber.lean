/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRTRestriction
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
# The fiber of forgetting one modulus in finite higher-tuple CRT

A compatible family can be extended by one tuple exactly when the new tuple
agrees with its recombination modulo the gcd of the new modulus and the old
least common multiple. The prescribed family itself is not changed.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I : Type} [Fintype I] (M : I → ℕ) (m : ℕ) (k r : ℕ) {T : Type}
  (model : ∀ n : ℕ, CommRingObj (C := Type) (ZMod n))
  (ringCasts : letI := model; ∀ (a b : ℕ) (h : a ∣ b),
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a))

local notation "N[" M "]" => (Finset.univ.lcm M : ℕ)
local notation "G[" M "," m "]" => Nat.gcd m N[M]
local notation "D[" d "]" => higherInfinitesimalsTuple (ZMod d) k r
local notation "Cst[" a "," b "," h "]" =>
  map k r (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))
local notation "oldDvd[" i "]" => Finset.dvd_lcm (f := M) (Finset.mem_univ i)
local notation "dl" => Nat.gcd_dvd_left m N[M]
local notation "dr" => Nat.gcd_dvd_right m N[M]
local notation "addMod" => (fun i : Option I ↦ Option.rec m M i)
local notation "forget" =>
  finiteCRTTupleFamilyRestrict (I := Option I) (J := I)
    addMod Option.some model ringCasts k r (T := T)

private theorem tupleCast_comp {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c)
        : letI := model; letI := ringCasts; ∀ x : T ⟶ D[c],
      (x ≫ Cst[b,c,hbc]) ≫ Cst[a,b,hab] = x ≫ Cst[a,c,hab.trans hbc] := by
  let _ := model
  let _ := ringCasts
  intro x
  let u : CommRingObjCat.mk (ZMod c) ⟶ CommRingObjCat.mk (ZMod b) :=
    CommRingObjCat.Hom.mk (↾(ZMod.castHom hbc (ZMod b)))
  let v : CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a) :=
    CommRingObjCat.Hom.mk (↾(ZMod.castHom hab (ZMod a)))
  let w : CommRingObjCat.mk (ZMod c) ⟶ CommRingObjCat.mk (ZMod a) :=
    CommRingObjCat.Hom.mk (↾(ZMod.castHom (hab.trans hbc) (ZMod a)))
  have h : u ≫ v = w := by
    apply CommRingObjCat.hom_ext
    exact congrArg (fun f : ZMod c →+* ZMod a ↦ (↾f : ZMod c ⟶ ZMod a))
      (ZMod.castHom_comp hab hbc)
  change (x ≫ map k r u) ≫ map k r v = x ≫ map k r w
  rw [Category.assoc, ← map_comp, h]

private theorem gcd_tuple_ext (hM : ∀ i, M i ≠ 0) (hm : m ≠ 0)
    : letI := model; letI := ringCasts; ∀ {x y : T ⟶ D[G[M,m]]},
      (∀ i, x ≫ Cst[Nat.gcd (M i) m,G[M,m],Nat.dvd_gcd (Nat.gcd_dvd_right (M i) m)
          ((Nat.gcd_dvd_left (M i) m).trans oldDvd[i])] =
        y ≫ Cst[Nat.gcd (M i) m,G[M,m],Nat.dvd_gcd (Nat.gcd_dvd_right (M i) m)
          ((Nat.gcd_dvd_left (M i) m).trans oldDvd[i])]) → x = y := by
  let _ := model
  let _ := ringCasts
  intro x y h
  have : NeZero G[M,m] := ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)).ne'⟩
  apply hom_ext (ZMod G[M,m]) k r
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  let a := (x ≫ coord (ZMod G[M,m]) k r c) t
  let b := (y ≫ coord (ZMod G[M,m]) k r c) t
  have gcd_eq : G[M,m] = Finset.univ.lcm (fun i ↦ Nat.gcd (M i) m) :=
    (Nat.gcd_comm _ _).trans (gcd_finsetLcm M Finset.univ m hM hm)
  have hgcd : a.val ≡ b.val [MOD Finset.univ.lcm (fun i ↦ Nat.gcd (M i) m)] := by
    apply modEq_finsetLcm
    intro i _
    let hd : Nat.gcd (M i) m ∣ G[M,m] :=
      Nat.dvd_gcd (Nat.gcd_dvd_right (M i) m) ((Nat.gcd_dvd_left (M i) m).trans oldDvd[i])
    have e := congrArg (fun z : T ⟶ D[Nat.gcd (M i) m] ↦
      z ≫ coord (ZMod (Nat.gcd (M i) m)) k r c) (h i)
    change (x ≫ Cst[Nat.gcd (M i) m,G[M,m],hd]) ≫ coord (ZMod (Nat.gcd (M i) m)) k r c =
      (y ≫ Cst[Nat.gcd (M i) m,G[M,m],hd]) ≫ coord (ZMod (Nat.gcd (M i) m)) k r c at e
    rw [Category.assoc, Category.assoc, map_coord, ← Category.assoc, ← Category.assoc] at e
    have he : ZMod.castHom hd _ a = ZMod.castHom hd _ b := ConcreteCategory.congr_hom e t
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    let f := ZMod.castHom hd (ZMod (Nat.gcd (M i) m))
    rw [← map_natCast f, ← map_natCast f, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact he
  have hmod : a.val ≡ b.val [MOD G[M,m]] :=
    (congrArg (fun d : ℕ ↦ a.val ≡ b.val [MOD d]) gcd_eq).mpr hgcd
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff a.val b.val G[M,m]).mpr hmod

variable (hM : ∀ i, M i ≠ 0) (hm : m ≠ 0)
  (x : letI := model; letI := ringCasts; FiniteCRTTupleFamily M k r T)

local notation "z" => Equiv.symm (finiteNoncoprimeCRTTupleEquiv M k r hM) x

private theorem old_proj (i : I) : letI := model; letI := ringCasts
    z ≫ Cst[M i,N[M],oldDvd[i]] = x.val i := by
  let _ := model
  let _ := ringCasts
  exact congrArg (fun w : FiniteCRTTupleFamily M k r T ↦ w.val i)
    ((finiteNoncoprimeCRTTupleEquiv M k r hM).apply_symm_apply x)

private theorem casts_equation (i : I) {d : ℕ} (hl : d ∣ m) (hr : d ∣ M i) :
    letI := model; letI := ringCasts; ∀ v : T ⟶ D[m],
      ((v ≫ Cst[G[M,m],m,dl]) ≫ Cst[d,G[M,m],Nat.dvd_gcd hl (hr.trans oldDvd[i])]) =
        ((z ≫ Cst[G[M,m],N[M],dr]) ≫ Cst[d,G[M,m],Nat.dvd_gcd hl (hr.trans oldDvd[i])]) ↔
        v ≫ Cst[d,m,hl] = x.val i ≫ Cst[d,M i,hr] := by
  let _ := model
  let _ := ringCasts
  intro v
  rw [tupleCast_comp k r model ringCasts, ← old_proj M k r model ringCasts hM x i,
    tupleCast_comp k r model ringCasts, tupleCast_comp k r model ringCasts]

/-- The fiber of the original restriction forgetting one modulus is the fiber of
reduction of its extra tuple modulo the gcd with the old least common multiple.
The inverse leaves all the prescribed old residues literally unchanged. -/
def finiteCRTTupleInsertFiberEquiv (hm : m ≠ 0) : letI := model; letI := ringCasts
    let N₁ : Option I → ℕ := addMod
    let N₀ : I → ℕ := N₁ ∘ Option.some
    let F := @FiniteCRTTupleFamily (Option I) N₁ k r
      (fun i ↦ model (N₁ i)) (fun i j ↦ model (Nat.gcd (N₁ i) (N₁ j)))
      (fun i j ↦ ringCasts _ _ (Nat.gcd_dvd_left (N₁ i) (N₁ j)))
      (fun i j ↦ ringCasts _ _ (Nat.gcd_dvd_right (N₁ i) (N₁ j))) T
    let B := @FiniteCRTTupleFamily I N₀ k r
      (fun i ↦ model (N₀ i)) (fun i j ↦ model (Nat.gcd (N₀ i) (N₀ j)))
      (fun i j ↦ ringCasts _ _ (Nat.gcd_dvd_left (N₀ i) (N₀ j)))
      (fun i j ↦ ringCasts _ _ (Nat.gcd_dvd_right (N₀ i) (N₀ j))) T
    let restrict : F → B :=
      @finiteCRTTupleFamilyRestrict (Option I) I N₁ Option.some model ringCasts k r T
    ∀ x : B,
      {y : F // restrict y = x} ≃
        {v : T ⟶ D[m] // v ≫ Cst[G[M,m],m,dl] =
          (finiteNoncoprimeCRTTupleEquiv M k r hM).symm x ≫ Cst[G[M,m],N[M],dr]} := by
  let _ := model
  let _ := ringCasts
  dsimp only
  intro x
  refine
    { toFun := fun y ↦ ⟨y.val.val none, ?_⟩
      invFun := fun v ↦ ⟨⟨fun j ↦ Option.rec v.val x.val j, ?_⟩, Subtype.ext rfl⟩
      left_inv := ?_
      right_inv := fun v ↦ Subtype.ext rfl }
  · apply gcd_tuple_ext M m k r model ringCasts hM hm
    intro i
    apply (casts_equation M m k r model ringCasts hM x i
      (Nat.gcd_dvd_right (M i) m) (Nat.gcd_dvd_left (M i) m) (y.val.val none)).2
    have eq : y.val.val (some i) = x.val i :=
      congrArg (fun w : FiniteCRTTupleFamily M k r T ↦ w.val i) y.property
    exact (y.val.property (some i) none).symm.trans (congrArg (· ≫ _) eq)
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        apply (casts_equation M m k r model ringCasts hM x j
          (Nat.gcd_dvd_left m (M j)) (Nat.gcd_dvd_right m (M j)) v.val).1
        exact congrArg (· ≫ _) v.property
    | some i =>
      cases j with
      | none =>
        exact ((casts_equation M m k r model ringCasts hM x i
          (Nat.gcd_dvd_right (M i) m) (Nat.gcd_dvd_left (M i) m) v.val).1
            (congrArg (· ≫ _) v.property)).symm
      | some j => exact x.property i j
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j with
    | none => rfl
    | some i =>
      exact (congrArg (fun w : FiniteCRTTupleFamily M k r T ↦ w.val i) y.property).symm

end CategoryTheory.higherInfinitesimalsTuple
