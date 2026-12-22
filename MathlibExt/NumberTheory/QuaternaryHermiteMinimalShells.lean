/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Matrix

/-- The forms $f_1$ (all cross terms) and $f_2$ (signed) in Clark's quaternary comparison. -/
public def clarkFourForm (signed : Bool) (v : Fin 4 → ℤ) : ℤ :=
  let x := v 0; let y := v 1; let z := v 2; let w := v 3
  if signed then x^2 + y^2 + z^2 + w^2 + x*z - y*z - z*w
  else x^2 + y^2 + z^2 + w^2 + x*y + x*z + x*w + y*z + y*w + z*w

private def aCoords (v : Fin 4 → ℤ) : Fin 5 → ℤ := ![v 0,v 1,v 2,v 3,-(v 0+v 1+v 2+v 3)]
private def dCoords (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![-v 0,v 0+v 2,v 1-v 2+v 3,-v 1+v 3]
private def dBack (u : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![-u 0,(u 0+u 1+u 2-u 3)/2,u 0+u 1,(u 0+u 1+u 2+u 3)/2]

private def aEquiv : (Fin 4 → ℤ) ≃ {u : Fin 5 → ℤ // ∑ i, u i = 0} where
  toFun v := ⟨aCoords v,by simp [aCoords,Fin.sum_univ_succ]⟩
  invFun u := ![u.1 0,u.1 1,u.1 2,u.1 3]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv u := by
    apply Subtype.ext; funext i; have h := u.2
    simp only [Fin.sum_univ_five] at h
    fin_cases i <;> first | rfl | change -(u.1 0+u.1 1+u.1 2+u.1 3) = u.1 4; omega

private def dEquiv : (Fin 4 → ℤ) ≃ {u : Fin 4 → ℤ // Even (∑ i, u i)} where
  toFun v := ⟨dCoords v,⟨v 3,by simp [dCoords,Fin.sum_univ_succ]; ring⟩⟩
  invFun u := dBack u.1
  left_inv v := by funext i; fin_cases i <;> simp [dCoords,dBack] <;> omega
  right_inv u := by
    obtain ⟨k,hk⟩ := u.2; rw [Fin.sum_univ_four] at hk
    apply Subtype.ext; funext i; fin_cases i <;> simp [dCoords,dBack] <;> omega

private lemma normA (v : Fin 4 → ℤ) : ∑ i, (aCoords v i)^2 = 2 * clarkFourForm false v := by
  simp [aCoords,clarkFourForm,Fin.sum_univ_succ]; ring
private lemma normD (v : Fin 4 → ℤ) : ∑ i, (dCoords v i)^2 = 2 * clarkFourForm true v := by
  simp [dCoords,clarkFourForm,Fin.sum_univ_succ]; ring

private lemma minimum {n : ℕ} (e : (Fin 4 → ℤ) → Fin n → ℤ) (b : Bool)
    (he : Function.Injective e) (h0 : e 0 = 0) (sq : ∀ v, ∑ i, (e v i) ^ 2 = 2 * clarkFourForm b v)
    (v : Fin 4 → ℤ) (hv : v ≠ 0) : 1 ≤ clarkFourForm b v := by
  have hn : e v ≠ 0 := h0 ▸ he.ne hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hpos : 0 < ∑ j, (e v j)^2 := Finset.sum_pos' (by intros; positivity)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  rw [sq] at hpos; omega

-- For a vector of squared length two each coordinate is -1, 0 or 1. This bounds the
-- complete shell, not just a search window in the original quaternary coordinates.
private def small (t : Fin 3) : ℤ := (t.val : ℤ)-1
private def encoded {n : ℕ} (P : (Fin n → ℤ) → Prop)
    (hP : ∀ u, P u → ∑ i, (u i) ^ 2 = 2) :
    {u // P u} ≃ {v : Fin n → Fin 3 // P (small ∘ v)} := by
  let f (v : {v : Fin n → Fin 3 // P (small ∘ v)}) : {u // P u} := ⟨_,v.2⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro u v eq; apply Subtype.ext; funext i; apply Fin.ext
    have h := congrFun (congrArg Subtype.val eq) i
    change ((u.1 i).val : ℤ)-1=((v.1 i).val : ℤ)-1 at h; omega
  · rintro ⟨u,h⟩; have h2 := hP u h
    have bounds (i : Fin n) : -1 ≤ u i ∧ u i ≤ 1 := by
      have le := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ (u j)^2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [h2] at le
      constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (u i-2),sq_nonneg (u i+2)]
    let v (i : Fin n) : Fin 3 := ⟨(u i+1).toNat,by have := bounds i; omega⟩
    have e : small ∘ v=u := by funext i; change ((u i+1).toNat : ℤ)-1=u i; have := bounds i; omega
    exact ⟨⟨v,e ▸ h⟩,Subtype.ext e⟩

private lemma shell {n : ℕ} {P : (Fin n → ℤ) → Prop} (b : Bool)
    (e : (Fin 4 → ℤ) ≃ {u // P u}) (sq : ∀ v, ∑ i, ((e v).1 i) ^ 2 = 2 * clarkFourForm b v) :
    Nat.card {v // clarkFourForm b v=1} =
      Nat.card {v : Fin n → Fin 3 // P (small ∘ v) ∧ ∑ i, (small (v i)) ^ 2 = 2} := by
  let E : {v // clarkFourForm b v=1} ≃ {u : Fin n → ℤ // P u ∧ ∑ i, (u i) ^ 2 = 2} :=
    { toFun := fun v ↦ ⟨(e v.1).1,(e v.1).2,by rw [sq,v.2]; decide⟩
      invFun := fun u ↦ ⟨e.symm ⟨u.1,u.2.1⟩,by
        have h := sq (e.symm ⟨u.1,u.2.1⟩); rw [e.apply_symm_apply] at h
        change (∑ i, (u.1 i)^2) = 2 * clarkFourForm b _ at h
        have k := u.2.2; omega⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun u ↦ Subtype.ext (congrArg (fun a : {u // P u} ↦ a.val)
        (e.apply_symm_apply ⟨u.1,u.2.1⟩)) }
  exact Nat.card_congr (E.trans (encoded _ (fun _ h ↦ h.2)))

/-- **Two quaternary forms with minimum one have respectively twenty and twenty-four minimizers.**
Let $f_1=x^2+y^2+z^2+w^2+xy+xz+xw+yz+yw+zw$ and $f_2=x^2+y^2+z^2+w^2+xz-yz-zw$. Both have
minimum one on nonzero integer vectors, with twenty and twenty-four minimizers respectively.
Their Gram matrices are the two displayed rational matrices, of determinants $5/16$ and $1/4$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §9.4,
worked dimension-four comparison, p. 46 (not read; unverified). The complete shells are derived
from the two printed forms. -/
public theorem quaternary_hermite_minimal_shells :
    (∀ b v, v ≠ 0 → 1 ≤ clarkFourForm b v) ∧
    Nat.card {v // clarkFourForm false v=1} = 20 ∧ Nat.card {v // clarkFourForm true v=1} = 24 ∧
    (∀ v : Fin 4 → ℤ, (clarkFourForm false v : ℚ) = ∑ i, ∑ j,
      (!![1,1/2,1/2,1/2;1/2,1,1/2,1/2;1/2,1/2,1,1/2;1/2,1/2,1/2,1] : Matrix (Fin 4) (Fin 4) ℚ) i j *
        v i * v j) ∧
    (∀ v : Fin 4 → ℤ, (clarkFourForm true v : ℚ) = ∑ i, ∑ j,
      (!![1,0,1/2,0;0,1,-1/2,0;1/2,-1/2,1,-1/2;0,0,-1/2,1] : Matrix (Fin 4) (Fin 4) ℚ) i j *
        v i * v j) ∧
    (det (!![1,1/2,1/2,1/2;1/2,1,1/2,1/2;1/2,1/2,1,1/2;1/2,1/2,1/2,1] : Matrix _ _ ℚ))=5/16 ∧
    (det (!![1,0,1/2,0;0,1,-1/2,0;1/2,-1/2,1,-1/2;0,0,-1/2,1] : Matrix _ _ ℚ))=1/4 := by
  refine ⟨?_,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  rotate_left 3
  · intro v; simp [clarkFourForm, Fin.sum_univ_four]; ring
  · intro v; simp [clarkFourForm, Fin.sum_univ_four]; ring
  · rintro (_|_) v hv
    · exact minimum _ _ (Subtype.val_injective.comp aEquiv.injective) (by decide +kernel) normA v hv
    · exact minimum _ _ (Subtype.val_injective.comp dEquiv.injective) (by decide +kernel) normD v hv
  · rw [shell false aEquiv normA,Nat.card_eq_fintype_card]; decide +kernel
  · rw [shell true dEquiv normD,Nat.card_eq_fintype_card]; decide +kernel

end
end MetaMathlibExt
