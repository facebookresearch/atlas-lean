/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Rectangular systems at the successor scale

Apply Minkowski to a determinant-one block shear of an open box. Opening the integer
coordinate intervals at $Q+1$ enforces height at most $Q$. Since only finitely many input
vectors can occur, enlarging the error bound arbitrarily little suffices for the closed bound.
-/

namespace MetaMathlibExt
open MeasureTheory Module Set Matrix Filter
open scoped Topology

private lemma dirBox {m n Q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {r : ℝ} (hr : 0 < r) (h1 : r < 1) (hvol : 1 < r ^ m * ((Q : ℝ) + 1) ^ n) :
    ∃ (v : Fin n → ℤ) (u : Fin m → ℤ), v ≠ 0 ∧ (∀ j, |v j| ≤ Q) ∧
      ∀ i, |(∑ j, A i j * (v j : ℝ)) - u i| < r := by
  classical
  let C : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 1 (-A) 0 1
  let F := C.toLin'
  let e : (Fin m ⊕ Fin n) → ℝ := Sum.elim (fun _ ↦ r) (fun _ ↦ (Q:ℝ)+1)
  have ep (i : Fin m ⊕ Fin n) : 0 < e i := by
    cases i with
    | inl i => exact hr
    | inr j => change 0 < (Q : ℝ) + 1; positivity
  let B := Set.pi Set.univ fun i : (Fin m ⊕ Fin n) ↦ Set.Ioo (-e i) (e i)
  have det : C.det = 1 := by dsimp only [C]; rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have df : LinearMap.det F=1 := by simpa [F] using det
  have meas : MeasurableSet B := MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioo
  have vol : volume (F ⁻¹' B) = ENNReal.ofReal ((2:ℝ)^(m+n)*(r^m*((Q:ℝ)+1)^n)) := by
    rw [←Measure.map_apply (LinearMap.continuous_of_finiteDimensional F).measurable meas,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (df ▸ one_ne_zero)]
    simp only [df,inv_one,abs_one,ENNReal.ofReal_one,one_smul,B,volume_pi_pi,Real.volume_Ioo]
    simp only [sub_neg_eq_add,←two_mul]
    rw [←ENNReal.ofReal_prod_of_nonneg (f := fun i : (Fin m ⊕ Fin n) ↦ 2*e i)
      (fun i _ ↦ mul_nonneg zero_le_two (ep i).le)]
    congr 1; rw [Fintype.prod_sum_type]; simp [e,mul_pow,pow_add]; ring
  let b := Pi.basisFun ℝ (Fin m ⊕ Fin n)
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have fv : volume (ZSpan.fundamentalDomain b)=1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi_pi]; simp [Real.volume_Ico]
  have sym : ∀ x ∈ F ⁻¹' B, -x ∈ F ⁻¹' B := by
    intro x hx i hi; change -e i < F (-x) i ∧ F (-x) i < e i
    have h := hx i hi; change -e i < F x i ∧ F x i < e i at h
    rw [map_neg]; change -e i < -F x i ∧ -F x i < e i; constructor <;> linarith
  have cv : Convex ℝ (F ⁻¹' B) := (convex_pi (fun i _ ↦ convex_Ioo ..)).linear_preimage F
  have HH : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ ((Fin m ⊕ Fin n) → ℝ) <
      volume (F ⁻¹' B) := by
    rw [fv,one_mul,vol]; simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin]
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) (m+n)]
  have count : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    apply Set.Countable.to_subtype
    apply (Set.countable_range (fun z : (Fin m ⊕ Fin n) → ℤ ↦ (fun i ↦ (z i:ℝ)))).mono
    intro x hx; choose k hk using (b.mem_span_iff_repr_mem ℤ _).mp hx; exact ⟨k,funext hk⟩
  obtain ⟨z,hz,box⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund sym cv HH
  choose k hk using (b.mem_span_iff_repr_mem ℤ _).mp z.2
  have kz (i : (Fin m ⊕ Fin n)) : (k i:ℝ)=(z:(Fin m ⊕ Fin n)→ℝ) i := hk i
  have eqz : (z:(Fin m ⊕ Fin n)→ℝ)=fun i ↦ (k i:ℝ) := funext (fun i ↦ (kz i).symm)
  let u := fun i ↦ k (.inl i); let v := fun j ↦ k (.inr j)
  have fst (i : Fin m) : F (z:(Fin m ⊕ Fin n)→ℝ) (.inl i)=u i-∑ j, A i j*(v j:ℝ) := by
    rw [eqz]; simp [F,C,Matrix.mulVec, dotProduct,Fintype.sum_sum_type,u,v,Matrix.one_apply]; ring
  have snd (j : Fin n) : F (z:(Fin m ⊕ Fin n)→ℝ) (.inr j)=v j := by
    rw [eqz]; simp [F,C,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,v,Matrix.one_apply]
  have app (i : Fin m) : |(∑ j, A i j*(v j:ℝ))-u i| < r := by
    rw [abs_sub_comm,abs_lt]; have H := box (.inl i) trivial
    change -r<F (z:(Fin m ⊕ Fin n)→ℝ) (.inl i) ∧ F (z:(Fin m ⊕ Fin n)→ℝ) (.inl i)<r at H
    rwa [fst] at H
  refine ⟨v,u,?_,?_,app⟩
  · intro zero; have u0 (i : Fin m) : u i=0 := by
      have h := app i; simp [zero] at h
      have h' : |(u i:ℝ)|<1 := h.trans h1
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h')
    apply hz; apply Subtype.ext; funext i; cases i with
    | inl i => simpa [←kz] using congrArg (Int.cast : ℤ→ℝ) (u0 i)
    | inr i => simpa [←kz] using congrArg (Int.cast : ℤ→ℝ) (congrFun zero i)
  · intro j; have h := box (.inr j) trivial
    change -((Q:ℝ)+1)<F (z:(Fin m ⊕ Fin n)→ℝ) (.inr j) ∧
      F (z:(Fin m ⊕ Fin n)→ℝ) (.inr j)<(Q:ℝ)+1 at h
    rw [snd] at h; have lt := abs_lt.mpr h
    exact Int.le_of_lt_add_one (by exact_mod_cast lt)

/-- **Rectangular Dirichlet approximation with the successor height in the denominator.**
For a real $m\times n$ matrix $A$ and a positive integer $Q$, there are a nonzero $v\in\mathbb Z^n$
with $\max_j|v_j|\le Q$ and $u\in\mathbb Z^m$ with $|(Av)_i-u_i|\le(Q+1)^{-n/m}$ for every $i$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §13.1,
Theorem 13.3 (proof attributed there to Burger), p. 72,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>. -/
public theorem rectangular_dirichlet_approximation_at_successor_scale {m n Q : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hQ : 0 < Q) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (v : Fin n → ℤ) (u : Fin m → ℤ), v ≠ 0 ∧ (∀ j, |v j| ≤ Q) ∧
      ∀ i, |(∑ j, A i j * (v j : ℝ)) - u i| ≤ ((Q : ℝ) + 1) ^ (-(n : ℝ) / m) := by
  classical
  let c := (Q:ℝ)+1; let d := c^(-(n:ℝ)/m)
  have c1 : 1<c := by dsimp [c]; exact_mod_cast (by omega : 1<Q+1)
  have dn : 0<d := Real.rpow_pos_of_pos (by linarith) _
  have d1 : d<1 := Real.rpow_lt_one_of_one_lt_of_neg c1
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)) (Nat.cast_pos.mpr hm))
  have E : d^m*c^n=1 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤c),div_mul_cancel₀ _ (by positivity),
      Real.rpow_neg (by linarith : 0≤c),Real.rpow_natCast,inv_mul_cancel₀ (by positivity)]
  let T := Fin n → ↥(Finset.Icc (-(Q:ℤ)) (Q:ℤ))
  let w (t:T) := fun j ↦ (t j:ℤ)
  let row (v : Fin n → ℤ) (i : Fin m) := ∑ j, A i j*(v j:ℝ)
  suffices H : ∃ t : T, w t≠0 ∧ ∀ i, |row (w t) i - round (row (w t) i)| ≤ d by
    obtain ⟨t,hv,hh⟩ := H
    exact ⟨w t,fun i ↦ round (row (w t) i),hv,fun j ↦ abs_le.mpr (Finset.mem_Icc.mp (t j).prop),hh⟩
  by_contra! H
  have ex (t : T) : ∀ᶠ r in 𝓝[>] d, w t ≠ 0 → ∃ i, r < |row (w t) i-round (row (w t) i)| := by
    by_cases h : w t=0
    · exact .of_forall fun _ hh ↦ (hh h).elim
    obtain ⟨i,hi⟩ := H t h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi)] with r hr; exact fun _ ↦ ⟨i,hr⟩
  have all : ∀ᶠ r in 𝓝[>] d, ∀ t:T, w t≠0 → ∃ i, r < |row (w t) i-round (row (w t) i)| :=
    Filter.eventually_all.mpr ex
  have lower : ∀ᶠ r in 𝓝[>] d, d<r := self_mem_nhdsWithin
  have upper : ∀ᶠ r in 𝓝[>] d, r<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d1)
  obtain ⟨r,hr,gt,lt⟩ := (all.and (lower.and upper)).exists
  have vol : 1<r^m*c^n :=
    E ▸ mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gt dn.le hm.ne') (by positivity)
  obtain ⟨v,u,hv,bnd,err⟩ := dirBox A (lt_trans dn gt) lt vol
  let t : T := fun j ↦ ⟨v j,Finset.mem_Icc.mpr (abs_le.mp (bnd j))⟩
  obtain ⟨i,hh⟩ := hr t hv
  exact (lt_asymm hh) ((round_le _ (u i)).trans_lt (err i))

end MetaMathlibExt
