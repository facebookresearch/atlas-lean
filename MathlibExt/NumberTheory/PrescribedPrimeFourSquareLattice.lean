/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The shortest vector in a four-square congruence lattice

The two congruences define the kernel of a surjection to two residue coordinates. Their
triangular parametrization gives the determinant needed for the open four-ball argument.
-/

namespace MetaMathlibExt
open MeasureTheory Metric Set Module Matrix
open scoped Real

private def residues (p : ℕ) (r s : ℤ) : (Fin 4 → ℤ) →+ ZMod p × ZMod p where
  toFun x := (x 0-r*x 2-s*x 3,x 1-s*x 2+r*x 3)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring

/-- **The prescribed four-square lattice has index squared prime and minimum norm squared prime.**
Let $p$ be an odd prime and $r,s$ integers with $p\mid r^2+s^2+1$. The lattice of $x\in\mathbb Z^4$
with $x_1\equiv rx_3+sx_4$ and $x_2\equiv sx_3-rx_4\pmod p$ has index $p^2$, and the least value of
$x_1^2+x_2^2+x_3^2+x_4^2$ on its nonzero vectors is exactly $p$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §15.5,
proof of Theorem 15.18, p. 87,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>.
The minimum reformulates the divisibility and the short-vector witness in that proof. -/
public theorem prescribed_four_square_congruence_lattice_has_minimum_prime
    (p : ℕ) (hp : p.Prime) (_hodd : 2 < p) (r s : ℤ) (hrs : (p : ℤ) ∣ r ^ 2 + s ^ 2 + 1) :
    ∃ H : AddSubgroup (Fin 4 → ℤ), H.index = p ^ 2 ∧
      (∀ x, x ∈ H ↔ x 0 ≡ r * x 2 + s * x 3 [ZMOD p] ∧ x 1 ≡ s * x 2 - r * x 3 [ZMOD p]) ∧
      IsLeast {m : ℤ | ∃ x ∈ H, x ≠ 0 ∧ ∑ i, x i ^ 2 = m} (p : ℤ) := by
  classical
  let f := residues p r s
  have sur : Function.Surjective f := by
    rintro ⟨a,b⟩; obtain ⟨i,hi⟩ := ZMod.intCast_surjective a
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective b
    exact ⟨![i,j,0,0],by simp [f,residues,hi,hj]⟩
  have mem (x : Fin 4 → ℤ) : x ∈ f.ker ↔
      x 0 ≡ r * x 2 + s * x 3 [ZMOD p] ∧ x 1 ≡ s * x 2 - r * x 3 [ZMOD p] := by
    simp only [AddMonoidHom.mem_ker,Prod.ext_iff,←ZMod.intCast_eq_intCast_iff,Int.cast_add,
      Int.cast_sub,Int.cast_mul,f,residues,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    change (_=0 ∧ _=0) ↔ _; constructor <;> rintro ⟨a,b⟩ <;>
      constructor <;> first | linear_combination a | linear_combination b
  have dvd (x : Fin 4 → ℤ) (hx : x∈f.ker) : (p:ℤ) ∣ ∑ i, x i^2 := by
    obtain ⟨a,b⟩ := (mem x).mp hx
    have hh := (a.pow 2).add (b.pow 2)
    rw [Fin.sum_univ_four]
    apply Int.modEq_zero_iff_dvd.mp
    calc x 0^2+x 1^2+x 2^2+x 3^2 ≡ _ [ZMOD (p:ℤ)] := (hh.add_right _).add_right _
         _ = (r^2+s^2+1)*(x 2^2+x 3^2) := by ring
         _ ≡ 0 [ZMOD (p:ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hrs _)
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![p,0,r,s;0,p,s,-r;0,0,1,0;0,0,0,1]
  have det : A.det=(p:ℝ)^2 := by simp [A, Matrix.det_succ_row_zero,Fin.sum_univ_succ]; ring
  let F := A.toLin'
  let rad := Real.sqrt (2*p)
  let B := (WithLp.toLp 2) ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) rad
  have volB : volume B=ENNReal.ofReal ((2:ℝ)*Real.pi^2*p^2) := by
    rw [show volume B=volume (ball (0 : EuclideanSpace ℝ (Fin 4)) rad) from
      (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage measurableSet_ball.nullMeasurableSet,
      InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp)]
    rw [show finrank ℝ (EuclideanSpace ℝ (Fin 4))=4 by simp]
    rw [← ENNReal.ofReal_pow (show 0 ≤ rad from Real.sqrt_nonneg _) 4,
      ← ENNReal.ofReal_mul (show 0 ≤ rad^4 by positivity)]
    congr 1; dsimp [rad]; rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
    ring
  have df : LinearMap.det F=(p:ℝ)^2 := by simpa [F] using det
  have cv : Convex ℝ (F ⁻¹' B) := ((convex_ball ..).linear_preimage
    ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap)).linear_preimage F
  have sy : ∀ x ∈ F ⁻¹' B, -x ∈ F ⁻¹' B := by
    intro x hx; simpa [B,mem_ball_zero_iff] using hx
  let b := Pi.basisFun ℝ (Fin 4)
  have count : Countable (Submodule.span ℤ (range b)).toAddSubgroup := by
    apply Set.Countable.to_subtype
    apply (Set.countable_range (fun z : Fin 4 → ℤ ↦ (fun i ↦ (z i:ℝ)))).mono
    intro x hx; choose k hk using (b.mem_span_iff_repr_mem ℤ _).mp hx; exact ⟨k,funext hk⟩
  have big : volume (ZSpan.fundamentalDomain b)*2^finrank ℝ (Fin 4 → ℝ)<volume (F ⁻¹' B) := by
    have meas : MeasurableSet B := measurableSet_ball.preimage (by fun_prop)
    rw [←Measure.map_apply (LinearMap.continuous_of_finiteDimensional F).measurable meas,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [df]; positivity),df,
      smul_apply,smul_eq_mul,volB,ZSpan.fundamentalDomain_pi_basisFun,volume_pi_pi]
    simp only [Real.volume_Ico,sub_zero,ENNReal.ofReal_one,Finset.prod_const_one,one_mul,
      Module.finrank_pi,Fintype.card_fin,abs_of_pos (inv_pos.mpr (sq_pos_of_pos pp))]
    norm_num only [Nat.reducePow,ENNReal.ofReal_inv_of_pos (sq_pos_of_pos pp)]
    norm_num only [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos pp)]
    have eq : ((p:ℝ)^2)⁻¹*(2*Real.pi^2*p^2)=2*Real.pi^2 := by field_simp
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),eq]
    have hπ : (16:ℝ)<2*Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3),Real.pi_gt_three]
    have H := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤16)).mpr hπ
    simpa using H
  obtain ⟨y,hy,hB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) sy cv big
  choose k hk using (b.mem_span_iff_repr_mem ℤ _).mp y.2
  let x : Fin 4 → ℤ := ![p*k 0+r*k 2+s*k 3,p*k 1+s*k 2-r*k 3,k 2,k 3]
  have xmem : x ∈ f.ker := by change f x=0; simp [f,residues,x]
  have xy : F (y : Fin 4 → ℝ)=fun i ↦ (x i:ℝ) := by
    have z : (y : Fin 4 → ℝ)=fun i ↦ (k i:ℝ) := funext fun i ↦ (hk i).symm
    rw [z]; ext i; fin_cases i <;> simp [F,A,x,Matrix.mulVec,dotProduct,Fin.sum_univ_four]; ring
  have neq : x≠0 := by
    intro h; have z : F (y:Fin 4→ℝ)=0 := by rw [xy,h]; ext; simp
    have inj := Matrix.mulVec_injective_of_det_ne_zero (M := A) (by rw [det]; positivity)
    exact hy (Subtype.ext (inj (z.trans (map_zero F).symm)))
  have pos (v : Fin 4 → ℤ) (hv : v≠0) : 0<∑ i, v i^2 := by
    obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by simpa [funext_iff] using hv
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have lt : ∑ i, x i^2 < 2*(p:ℤ) := by
    change WithLp.toLp 2 (F (y : Fin 4→ℝ)) ∈ ball 0 rad at hB
    rw [mem_ball_zero_iff,xy] at hB
    have H := (Real.lt_sqrt (norm_nonneg _)).mp hB
    rw [EuclideanSpace.norm_sq_eq] at H; simp only [Real.norm_eq_abs,sq_abs] at H; exact_mod_cast H
  refine ⟨f.ker,?_,mem,⟨⟨x,xmem,neq,?_⟩,?_⟩⟩
  · rw [AddSubgroup.index_ker,f.range_eq_top_of_surjective sur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv,
      Nat.card_prod,Nat.card_zmod]; ring
  · obtain ⟨j,hj⟩ := dvd x xmem; have hpos := pos x neq
    have jp : 0<j := pos_of_mul_pos_right (hj ▸ hpos) (by positivity)
    have j2 : j<2 := by
      rw [hj,mul_comm 2] at lt
      exact (mul_lt_mul_iff_right₀ (show (0:ℤ)<p by exact_mod_cast hp.pos)).mp lt
    rw [hj,show j=1 by omega,mul_one]
  · rintro _ ⟨v,hm,hv,rfl⟩; exact Int.le_of_dvd (pos v hv) (dvd v hm)

end MetaMathlibExt
