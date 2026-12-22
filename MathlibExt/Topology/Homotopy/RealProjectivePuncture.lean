/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.Instances.RealProjectiveSpace
public import Mathlib.Topology.Homotopy.Equiv
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Tactic

/-! # Deleting one point from finite real projective space -/
noncomputable section
open Projectivization Set Function Topology
open scoped LinearAlgebra.Projectivization unitInterval
namespace RealProjectivePuncture

local notation "P" n => ℙ ℝ (Fin n → ℝ)
private def tail₁ (n : ℕ) : (Fin (n + 1) → ℝ) := Fin.snoc (fun _ ↦ 0) 1
private lemma last₁ (n : ℕ) : tail₁ n (Fin.last n) = 1 := Fin.snoc_last ..
private lemma nonzero (n : ℕ) : tail₁ n ≠ 0 :=
  fun e ↦ one_ne_zero ((last₁ n).symm.trans (congrFun e _))
public def pole (n : ℕ) : P (n + 1) := mk ℝ (tail₁ n) (nonzero n)
private lemma head_nz {n : ℕ} (v : (Fin (n + 1) → ℝ))
    (hv : v ≠ 0) : mk ℝ v hv ≠ pole n ↔ Fin.init v ≠ 0 := by
  apply not_congr; change mk ℝ v hv = mk ℝ _ _ ↔ _; rw [mk_eq_mk_iff']; constructor
  · rintro ⟨a, rfl⟩; funext i; simp [Fin.init, tail₁, Pi.smul_apply]
  · intro h; refine ⟨v (Fin.last n), ?_⟩; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Pi.smul_apply, last₁]
    · simpa [tail₁, Fin.init, Pi.smul_apply] using (congrFun h j).symm

private def raw {n : ℕ} : C({v : (Fin n → ℝ) // v ≠ 0}, P n) := ⟨mk' ℝ, continuous_mk'⟩
private def rest (n : ℕ) := (raw (n := n + 1)).restrictPreimage ({pole n}ᶜ)
private lemma restQ (n : ℕ) : IsQuotientMap (rest n) :=
  (show IsQuotientMap (raw (n :=
    n + 1)) from isQuotientMap_mk').restrictPreimage_isOpen isClosed_singleton.isOpen_compl
private def face (n : ℕ) (v : raw ⁻¹' ({pole n}ᶜ)) : (Fin n → ℝ) := Fin.init v.val.val
private lemma face_nz (n : ℕ) (v : raw ⁻¹' ({pole n}ᶜ)) : face n v ≠ 0 :=
  (head_nz ..).mp v.2
private lemma face_cont (n : ℕ) : Continuous (face n) :=
  continuous_pi fun i ↦ (continuous_apply i.castSucc).comp
    (continuous_subtype_val.comp continuous_subtype_val)
private def readRaw (n : ℕ) : C(raw ⁻¹' ({pole n}ᶜ), P n) :=
  ⟨fun v ↦ mk ℝ (face n v) (face_nz n v), continuous_mk (face_cont n) _⟩
private lemma read_ok (n) : FactorsThrough (readRaw n) (rest n) := by
  intro a b h; obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp (congrArg Subtype.val h)
  exact (mk_eq_mk_iff' ..).mpr ⟨r, congrArg Fin.init hr⟩
private def readHead (n : ℕ) := (restQ n).lift (readRaw n) (read_ok n)
private lemma read_at (n) (v) : readHead n (rest n v) = mk ℝ (face n v) (face_nz n v) :=
  DFunLike.congr_fun ((restQ n).lift_comp _ (read_ok n)) v
private def ext₀ (n : ℕ) : ((Fin n → ℝ)) →ₗ[ℝ] ((Fin (n + 1) → ℝ)) where
  toFun v := Fin.snoc v 0
  map_add' a b := by funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' a b := by funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
private lemma inj (n : ℕ) : Injective (ext₀ n) :=
  Fin.snoc_left_injective (α := fun _ : Fin (n + 1) ↦ ℝ) 0
public def includeLine (n : ℕ) : C(P n, P (n + 1)) :=
  ⟨map (ext₀ n) (inj n), continuous_map (inj n) ((ext₀ n).continuous_of_finiteDimensional)⟩
private lemma include_mk (n) (v : (Fin n → ℝ)) (h) : includeLine n (mk ℝ v h) =
    mk ℝ (ext₀ n v) (fun e ↦ h ((inj n) (e.trans (map_zero _).symm))) := map_mk (ext₀ n) (inj n) v h
private lemma include_ne (n : ℕ) (p : P n) : includeLine n p ≠ pole n := by
  induction p using Projectivization.ind with | h v hv =>
    rw [include_mk, head_nz]; change Fin.init (Fin.snoc v 0 : (Fin (n + 1) → ℝ)) ≠ 0
    rwa [Fin.init_snoc]
private def sectionMap (n : ℕ) : C(P n, ↥({pole n}ᶜ : Set (P (n + 1)))) :=
  ⟨fun z ↦ ⟨includeLine n z, include_ne n z⟩, (includeLine n).continuous.subtype_mk _⟩
private lemma left (n) (p : P n) : readHead n (sectionMap n p) = p := by
  induction p using Projectivization.ind with | h v hv =>
    let w := ext₀ n v
    have ne : w ≠ 0 := fun e ↦ hv ((inj n) (e.trans (map_zero _).symm))
    let c : raw ⁻¹' ({pole n}ᶜ) :=
      ⟨⟨w, ne⟩, (head_nz w ne).mpr (by change Fin.init (Fin.snoc v 0 : (Fin (n + 1) → ℝ)) ≠ 0; rwa
      [Fin.init_snoc])⟩
    change readHead n (rest n c) = _; rw [read_at]; apply (mk_eq_mk_iff' ..).mpr
    exact ⟨1, (one_smul ℝ v).trans (Fin.init_snoc (α := fun _ : Fin (n + 1) ↦ ℝ) 0 v).symm⟩

-- Off the removed line the initial coordinates do not all vanish, even when
-- the last coordinate is shrunk to zero.
private def values (n : ℕ) (p : I × ↥(raw ⁻¹' ({pole n}ᶜ))) : (Fin (n + 1) → ℝ) :=
  Fin.snoc (face n p.2) (p.1.val * p.2.val.val (Fin.last n))
private lemma val_ne (n) (p) : values n p ≠ 0 := by
  intro e; exact face_nz n p.2 ((Fin.init_snoc ..).symm.trans (congrArg Fin.init e))
private lemma val_cont (n : ℕ) : Continuous (values n) := by
  apply continuous_pi; intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [values, Fin.snoc_last]
    exact (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply (Fin.last n)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  · simp only [values, Fin.snoc_castSucc]
    exact (continuous_apply j).comp ((face_cont n).comp continuous_snd)
private def moving (n) : C(I × ↥(raw ⁻¹' ({pole n}ᶜ)), ↥({pole n}ᶜ : Set (P (n + 1)))) := by
  let m (p) := mk ℝ (values n p) (val_ne n p)
  have ok (p) : m p ≠ pole n := by
    apply (head_nz ..).mpr
    change Fin.init (Fin.snoc _ _) ≠ 0
    rw [Fin.init_snoc]; exact face_nz n p.2
  exact ⟨fun p ↦ ⟨m p, ok p⟩, (continuous_mk (val_cont n) _).subtype_mk _⟩
private def time (n) := (ContinuousMap.id I).prodMap (rest n)
private lemma timeQ (n) : IsQuotientMap (time n) := (restQ n).prodMap_right
private lemma invariant (n) : FactorsThrough (moving n) (time n) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h; obtain rfl : s = t := congrArg Prod.fst h
  obtain ⟨r, hr⟩ :=
    (mk_eq_mk_iff' ℝ _ _ _ _).mp (congrArg (fun p : I × ↥({pole n}ᶜ : Set (P (n + 1))) ↦ p.2.val) h)
  apply Subtype.ext; apply (mk_eq_mk_iff' ..).mpr; use r; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change r * values n (s, b) (Fin.last n) = values n (s, a) (Fin.last n)
    simp only [values, Fin.snoc_last]
    have e := congrFun hr (Fin.last n); change r * b.val.val _ = a.val.val _ at e; rw [← e]; ring
  · change r * values n (s, b) j.castSucc = values n (s, a) j.castSucc
    simpa only [values, Fin.snoc_castSucc, face, Fin.init, Pi.smul_apply, smul_eq_mul] using
      congrFun hr j.castSucc
private def motion (n) := (timeQ n).lift (moving n) (invariant n)
private lemma motion_at (n) (s : I) (v) : motion n (s, rest n v) = moving n (s, v) :=
  DFunLike.congr_fun ((timeQ n).lift_comp _ (invariant n)) (s, v)

/-- **A punctured real projective space retracts onto the opposite coordinate hyperplane.**
In real projective $n$-space, remove the last coordinate line. The inclusion of the
hyperplane with last coordinate zero into the punctured space is a homotopy equivalence.

Source: Derived for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156. -/
public def puncturedEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (P n) ↥({pole n}ᶜ : Set (P (n + 1))) where
  toFun := sectionMap n
  invFun := readHead n
  left_inv := by
    rw [show (readHead n).comp (sectionMap n) = ContinuousMap.id _ from ContinuousMap.ext (left n)]
  right_inv := ⟨{toFun := motion n, continuous_toFun := (motion n).continuous
                 map_zero_left := by
                   intro z; obtain ⟨v, rfl⟩ := (restQ n).surjective z; rw [motion_at]
                   apply Subtype.ext
                   change mk ℝ (values n (0, v)) _ = includeLine n (readHead n (rest n v))
                   rw [read_at, include_mk]; apply (mk_eq_mk_iff' ..).mpr
                   exact ⟨1, (one_smul ℝ _).trans (by simp [values, ext₀])⟩
                 map_one_left := by
                   intro z; obtain ⟨v, rfl⟩ := (restQ n).surjective z; rw [motion_at]
                   apply Subtype.ext
                   apply (mk_eq_mk_iff' ..).mpr; use 1; rw [one_smul]; unfold values
                   rw [show ((1 : I):ℝ) * v.val.val (Fin.last n) = v.val.val
                     (Fin.last n) from one_mul _]
                   exact (Fin.snoc_init_self _).symm}⟩

public theorem pole_eq (n : ℕ)
    (h : (Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) 1 : Fin (n + 1) → ℝ) ≠ 0) :
    pole n = mk ℝ (Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) 1) h := by unfold pole tail₁; rfl

public theorem includeLine_mk (n : ℕ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (hw : (Fin.snoc v 0 : Fin (n + 1) → ℝ) ≠ 0) :
    includeLine n (mk ℝ v hv) = mk ℝ (Fin.snoc v 0) hw := include_mk n v hv

public theorem puncturedEquiv_val (n : ℕ) (p : P n) :
    ((puncturedEquiv n) p).val = includeLine n p := by unfold puncturedEquiv sectionMap; rfl

public theorem puncturedEquiv_left (n : ℕ) : LeftInverse (puncturedEquiv n).invFun
    (puncturedEquiv n) := left n

end RealProjectivePuncture
end
