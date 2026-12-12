/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.StickelbergerDiscriminant
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open NumberField NumberField.InfinitePlace

/-- The rounded Minkowski bounds, with rows indexed by the degree minus two and columns by the
number of complex places. Entries outside the signature range are zero. -/
public def signatureMinkowskiCeil : Fin 6 → Fin 4 → ℤ :=
  ![![4,3,0,0],![21,13,0,0],![114,71,44,0],![679,419,259,0],
    ![4200,2591,1598,986],![26701,16470,10160,6267]]

/-- The first admissible absolute discriminant after imposing the signed congruence. -/
public def signatureMinkowskiResidue : Fin 6 → Fin 4 → ℤ :=
  ![![4,3,0,0],![21,15,0,0],![116,71,44,0],![680,419,260,0],
    ![4200,2591,1600,987],![26701,16471,10160,6267]]

private def bound (x : ℝ) (n s : ℕ) := ((n:ℝ)^n/n.factorial)^2*(x/4)^(2*s)
private lemma table (i : Fin 6) (j : Fin 4) (h : 2 * j.val ≤ i.val + 2) :
    ⌈bound Real.pi (i.val + 2) j.val⌉ = signatureMinkowskiCeil i j := by
  have mono {x y : ℝ} (hx : 0≤x) (xy : x≤y) :
      bound x (i.val + 2) j.val ≤ bound y (i.val + 2) j.val := by
    dsimp [bound]; gcongr
  have lower := mono (show (0:ℝ)≤3.141592 by norm_num) Real.pi_gt_d6.le
  have upper := mono Real.pi_pos.le Real.pi_lt_d6.le
  apply Int.ceil_eq_iff.mpr
  refine ⟨lt_of_lt_of_le ?_ lower,le_trans upper ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> norm_num at h <;>
      norm_num [signatureMinkowskiCeil, bound, Nat.factorial]

private lemma bounds (i : Fin 6) (j : Fin 4) (h : 2 * j.val ≤ i.val + 2) :
    (∀ b : ℤ, signatureMinkowskiResidue i j ≤ b ↔
      ∃ z : ℤ, signatureMinkowskiCeil i j ≤ z ∧ z ≤ b ∧
      (((-1:ℤ)^j.val*z)%4=0 ∨ ((-1:ℤ)^j.val*z)%4=1)) ∧
    ![3,13,44,259,986,6267] i ≤ signatureMinkowskiCeil i j ∧
    ![3,15,44,260,987,6267] i ≤ signatureMinkowskiResidue i j := by
  constructor
  · intro b; constructor
    · intro hb; refine ⟨signatureMinkowskiResidue i j,?_,hb,?_⟩ <;>
        fin_cases i <;> fin_cases j <;> norm_num at h <;>
          norm_num [signatureMinkowskiCeil, signatureMinkowskiResidue]
    · rintro ⟨z,lo,hi,c⟩; fin_cases i <;> fin_cases j <;>
        norm_num at h <;>
          norm_num [signatureMinkowskiCeil, signatureMinkowskiResidue] at c lo ⊢ <;> omega
  · fin_cases i <;> fin_cases j <;> norm_num at h <;> decide

/-- **Minkowski bounds by degree and signature, with the discriminant congruence imposed.**
For a number field of degree $n$ with $s$ complex places, $|d|\ge(\pi/4)^{2s}(n^n/n!)^2$; in degrees
two through seven the least rounded bounds over all signatures are 3, 13, 44, 259, 986 and 6267.
Requiring also $(-1)^s|d|\equiv0,1\pmod4$ gives 3, 15, 44, 260, 987 and 6267. These are lower
bounds, not necessarily discriminants of fields. The general inequalities are taken as known.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 14, Corollary 14.26 and its table,
pp. 8–9, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf#page=9>. The signature
table and the congruence refinement of the printed row are derived here. -/
public theorem small_degree_signature_discriminant_bounds (K : Type*) [Field K] [NumberField K]
    (i : Fin 6) (hn : Module.finrank ℚ K = i.val + 2) :
    ∃ j : Fin 4, j.val = nrComplexPlaces K ∧
      ⌈(((i.val + 2:ℕ):ℝ)^(i.val + 2)/(i.val + 2).factorial)^2*(Real.pi/4)^(2 * j.val)⌉ =
        signatureMinkowskiCeil i j ∧
      IsLeast {b : ℤ | signatureMinkowskiCeil i j ≤ b ∧
        (((-1:ℤ)^j.val*b)%4=0 ∨ ((-1:ℤ)^j.val*b)%4=1)} (signatureMinkowskiResidue i j) ∧
      signatureMinkowskiResidue i j ≤ |discr K| ∧ ![3,13,44,259,986,6267] i ≤ |discr K| ∧
      ![3,15,44,260,987,6267] i ≤ |discr K| := by
  have s := card_add_two_mul_card_eq_rank K; rw [hn] at s
  let j : Fin 4 := ⟨nrComplexPlaces K,by have := i.isLt; omega⟩
  have sig : 2 * (j.val : ℕ) ≤ i.val + 2 := by dsimp [j]; omega
  have tb := table i j sig; have ⟨bnd,c,r⟩ := bounds i j sig
  have lo := NumberField.abs_discr_ge' K
  have conv : bound Real.pi (i.val + 2) j.val ≤ (|discr K|:ℤ) := by
    rw [hn] at lo; convert lo using 1
    have E (a b x : ℝ) : (a/b)^2*x = a^2/(x⁻¹*b^2) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
    unfold bound; rw [E,← pow_mul,Nat.mul_comm (i.val + 2) 2,← inv_pow,inv_div]
  have z : signatureMinkowskiCeil i j ≤ |discr K| := tb ▸ Int.ceil_le.mpr conv
  have mod4 := NumberField.discr_emod_four_eq_zero_or_one K
  have sign : (-1:ℤ)^j.val * |discr K| = discr K := by
    rw [← show (discr K).sign=(-1:ℤ)^j.val from NumberField.sign_discr K,Int.sign_mul_abs]
  have lower := (bnd |discr K|).mpr ⟨_,z,le_rfl,by rwa [sign]⟩
  obtain ⟨b,hb,hh,hc⟩ := (bnd _).mp le_rfl
  have eq : signatureMinkowskiResidue i j=b := le_antisymm ((bnd _).mpr ⟨_,hb,le_rfl,hc⟩) hh
  exact ⟨j,rfl,tb,⟨eq ▸ ⟨hb,hc⟩,fun b ⟨u,v⟩ ↦ (bnd b).mpr ⟨b,u,le_rfl,v⟩⟩,
    lower,c.trans z,r.trans lower⟩

end
end MetaMathlibExt
