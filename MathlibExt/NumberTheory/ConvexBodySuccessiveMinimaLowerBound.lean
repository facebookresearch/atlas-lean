/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathlibExt.MeasureTheory.Measure.CoordinateCrossPolytope
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The lower volume bound for successive minima

In lattice coordinates, choose independent integer vectors at successively admissible
radii. Their determinant has absolute value at least one. After division by their radii
the vectors and their negatives belong to the body, so the body contains their cross-polytope.

The main theorem keeps the hypothesis that the basis matrix `A` is invertible although its proof
does not use it: the numerical bound is trivial when `det A = 0`, and invertibility is what makes
the columns of `A` a basis of a full lattice, so that the minima are those of that lattice and
`|det A|` is its covolume.
-/

namespace MetaMathlibExt
open Matrix MeasureTheory Module Set Filter
open scoped Pointwise ENNReal Topology
noncomputable section
private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Z (n : ℕ) := Fin n → ℤ
private def realVec {n : ℕ} (z : Z n) : V n := fun i ↦ (z i:ℝ)
private def candidates {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (K : Set (V n)) (t : ℝ) :=
  {w | ∃ z : Z n, realVec z = w ∧ A *ᵥ w ∈ t • K}

/-- For a real $n\times n$ matrix $A$, an arbitrary set $K\subseteq\mathbb R^n$ and an index
$i\in\{0,\dots,n-1\}$, the infimum of the set of radii $t>0$ such that the integer vectors
$z\in\mathbb Z^n$ with $Az\in tK$ span a real subspace of dimension at least $i+1$. The infimum
need not be attained, and if no radius $t>0$ has this property the value is $0$ (the convention
for the infimum of the empty set of reals). -/
@[expose] public noncomputable def convexLatticeSuccessiveMinimum {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (K : Set (Fin n → ℝ)) (i : Fin n) : ℝ := sInf {t : ℝ | 0 < t ∧
      i.val + 1 ≤ Module.finrank ℝ (Submodule.span ℝ
        {w : Fin n → ℝ | ∃ z : Fin n → ℤ, (fun j ↦ (z j : ℝ)) = w ∧ A *ᵥ w ∈ t • K})}

private lemma chooseVectors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (K : Set (V n))
    (t : Fin n → ℝ) (h : ∀ j, j.val + 1 ≤ finrank ℝ (Submodule.span ℝ (candidates A K (t j)))) :
    ∃ z : Fin n → Z n, LinearIndependent ℝ (realVec ∘ z) ∧ ∀ i, A *ᵥ realVec (z i) ∈ t i • K := by
  have aux (k : ℕ) (hk : k≤n) : ∃ z : Fin k → Z n, LinearIndependent ℝ (realVec ∘ z) ∧
      ∀ i, A *ᵥ realVec (z i) ∈ t (i.castLE hk) • K := by
    induction k with
    | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨z,hz,mem⟩ := ih (by omega)
      let j : Fin n := ⟨k,by omega⟩
      have ex : ∃ y∈candidates A K (t j), y ∉ Submodule.span ℝ (range (realVec ∘ z)) := by
        by_contra! H
        have le := Submodule.finrank_mono (Submodule.span_le.mpr H)
        rw [finrank_span_eq_card hz,Fintype.card_fin] at le
        exact (Nat.not_succ_le_self k) ((h j).trans le)
      obtain ⟨_,⟨v,rfl,hv⟩,ind⟩ := ex
      refine ⟨Fin.snoc z v,?_,?_⟩
      · convert hz.finSnoc ind using 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]; exact hv
        · simpa using mem j
  simpa using aux n le_rfl

private lemma crossMem {n : ℕ} (K : ConvexBody (V n)) (sym : ∀ x ∈ K, -x ∈ K)
    (v : Fin n → V n) (hv : ∀ i, v i ∈ K) {w : V n} (hw : ∑ i, |w i| ≤ 1) :
    ∑ i, w i • v i ∈ K := by
  classical
  let a : Option (Fin n) → ℝ := Option.elim' (1-∑ i, |w i|) (fun i ↦ |w i|)
  let u : Option (Fin n) → V n := Option.elim' 0 (fun i ↦ if 0≤w i then v i else -v i)
  have pos (i) : 0≤a i := by cases i <;> simp [a,hw]
  have sum : ∑ i, a i=1 := by rw [Fintype.sum_option]; simp [a]
  have inside (i) : u i∈K := by cases i <;> simp [u,K.zero_mem_of_symmetric sym,hv,sym,apply_ite]
  have H := K.convex.sum_mem (t:=Finset.univ) (fun i _ ↦ pos i) sum (fun i _ ↦ inside i)
  change (∑ i, w i • v i) ∈ (K : Set (V n))
  rw [Fintype.sum_option] at H
  simpa only [u,a,Option.elim'_none,Option.elim'_some,smul_zero,zero_add,
    show ∀ i, |w i| • (if 0≤w i then v i else -v i)=w i • v i by
      intro i; split_ifs with h <;> simp [abs_of_nonneg,abs_of_neg,lt_of_not_ge,h]] using H

/-- **Volume times the product of successive minima bounds the lattice cross-polytope volume.**
Let $n>0$, let $A$ be an invertible real $n\times n$ matrix, and let $K\subseteq\mathbb R^n$ be a
convex body (a nonempty compact convex set) that is symmetric about the origin ($-x\in K$ for
every $x\in K$) and has the origin in its interior. Let $\lambda_1,\dots,\lambda_n$ be the values
of `convexLatticeSuccessiveMinimum A K` at $0,\dots,n-1$. Then
$\frac{2^n}{n!}\lvert\det A\rvert\le\operatorname{Vol}(K)\,\lambda_1\cdots\lambda_n$, where
$\operatorname{Vol}$ is Lebesgue measure; the left side is the volume of the cross-polytope spanned
by the columns of $A$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §6,
Theorem 6.1, equation (8), pp. 33–34, lower inequality for compact bodies (not read; unverified).
The proof is derived here. -/
public theorem convex_body_volume_mul_successive_minima_ge_cross_polytope_bound
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A.det ≠ 0)
    (K : ConvexBody (Fin n → ℝ)) (sym : ∀ x ∈ K, -x ∈ K)
    (inner : 0 ∈ interior (K : Set (Fin n → ℝ))) :
    2 ^ n * |A.det| / n.factorial ≤ volume.real (K : Set (Fin n → ℝ)) *
      ∏ i, convexLatticeSuccessiveMinimum A K i := by
  classical
  let lam := convexLatticeSuccessiveMinimum A K
  let R (i : Fin n) := {t : ℝ | 0<t ∧ i.val+1 ≤ finrank ℝ (Submodule.span ℝ (candidates A K t))}
  have inhab (i : Fin n) : (R i).Nonempty := by
    let b := Pi.basisFun ℝ (Fin n)
    have near (j : Fin n) : ∀ᶠ c in 𝓝[>] (0:ℝ), c • (A *ᵥ b j)∈K := by
      have C : ContinuousAt (fun c : ℝ ↦ c • (A *ᵥ b j)) 0 := by fun_prop
      apply mem_nhdsWithin_of_mem_nhds; apply C.preimage_mem_nhds
      simpa using mem_interior_iff_mem_nhds.mp inner
    obtain ⟨c,mem,hc⟩ := ((Filter.eventually_all.mpr near).and
      (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0<c from self_mem_nhdsWithin)).exists
    refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
    have H : range b ⊆ candidates A K c⁻¹ := by
      rintro _ ⟨j,rfl⟩; refine ⟨Pi.single j 1,?_,⟨c • (A *ᵥ b j),mem j,inv_smul_smul₀ hc.ne' _⟩⟩
      ext k; simp [realVec,b,Pi.basisFun_apply,Pi.single_apply]
    have le := Submodule.finrank_mono (Submodule.span_mono (R:=ℝ) H)
    rw [b.span_eq,finrank_top,finrank_pi,Fintype.card_fin] at le
    exact (Nat.succ_le_of_lt i.isLt).trans le
  have non (i) : 0≤lam i := le_csInf (inhab i) fun _ ht ↦ ht.1.le
  have bound (ε : ℝ) (he : 0<ε) : 2^n*|A.det|/n.factorial ≤
      volume.real (K:Set (V n)) * ∏ i, (lam i+ε) := by
    choose t hm ht using fun i ↦ exists_lt_of_csInf_lt (inhab i)
      (show sInf (R i)<lam i+ε by change lam i < lam i+ε; linarith)
    obtain ⟨z,ind,hz⟩ := chooseVectors A K t (fun i ↦ (hm i).2)
    let W : Matrix (Fin n) (Fin n) ℤ := Matrix.of z
    let U := (Int.castRingHom ℝ).mapMatrix W.transpose
    let T := A * U * diagonal (fun i ↦ (t i)⁻¹)
    have ur : IsUnit U := Matrix.linearIndependent_col_iff_isUnit.mp ind
    have detU : U.det=(W.det:ℝ) := by
      change ((Int.castRingHom ℝ).mapMatrix Wᵀ).det=_
      rw [←RingHom.map_det,det_transpose]; rfl
    have DU : (1:ℝ)≤|U.det| := by
      have nz : W.det≠0 := by
        intro e; apply ur.map Matrix.detMonoidHom |>.ne_zero
        change U.det = 0; rw [detU,e,Int.cast_zero]
      have I : (1:ℤ) ≤ |W.det| := Int.one_le_abs nz
      simpa only [detU] using (show (1:ℝ) ≤ |(W.det:ℝ)| by exact_mod_cast I)
    let B := {x : V n | ∑ i, |x i| ≤ 1}
    have volB : volume B=(2:ℝ≥0∞)^n/n.factorial := by
      have h := volume_coordinateCrossPolytope n hn
      exact ((PiLp.volume_preserving_toLp (Fin n)).measure_preimage
        (s := {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1}) (by measurability)).trans h
    have sub : T.toLin' '' B ⊆ (K:Set (V n)) := by
      rintro _ ⟨x,hx,rfl⟩
      have col (i) : (t i)⁻¹ • (A *ᵥ realVec (z i))∈K := by
        obtain ⟨y,hy,e⟩ := hz i; rw [←e,inv_smul_smul₀ (hm i).1.ne']; exact hy
      have H := crossMem K sym _ col hx
      change T *ᵥ x ∈ (K:Set (V n))
      suffices eq : T *ᵥ x = ∑ i, x i • (t i)⁻¹ • (A *ᵥ realVec (z i)) by rw [eq]; exact H
      dsimp only [T]
      rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
      have Dx : diagonal (fun i ↦ (t i)⁻¹) *ᵥ x = fun i ↦ (t i)⁻¹*x i := by
        ext i; simp [mulVec,dotProduct,diagonal_apply]
      rw [Dx]
      ext k
      change (∑ j, A k j * ∑ i, ((z i j : ℤ):ℝ) * ((t i)⁻¹*x i)) = _
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,realVec,
        Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    have volLe := measure_mono (μ:=volume) sub
    rw [Measure.addHaar_image_linearMap,volB,LinearMap.det_toLin',det_mul,det_mul,
      det_diagonal] at volLe
    have tail : ∀ i, 0<t i := fun i ↦ (hm i).1
    have P : 0 < ∏ i, t i := Finset.prod_pos fun i _ ↦ tail i
    have H := ENNReal.toReal_mono (K.isCompact.measure_lt_top (μ:=volume)).ne volLe
    simp only [ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
      abs_mul,Finset.prod_inv_distrib,
      abs_inv,abs_of_pos P] at H
    rw [ENNReal.toReal_ofReal (by positivity)] at H
    change _ ≤ volume.real (K:Set (V n)) at H
    calc _ ≤ |A.det| * |U.det| * (∏ i, t i)⁻¹ * (2^n/n.factorial) * ∏ i, t i := by
              field_simp
              nlinarith [mul_le_mul_of_nonneg_left DU (show 0≤2^n*|A.det| by positivity)]
         _ ≤ _ := mul_le_mul H
           (Finset.prod_le_prod₀ (fun i _ ↦ (tail i).le) (fun i _ ↦ (ht i).le)) P.le (by positivity)
  have C : ContinuousAt (fun ε : ℝ ↦ volume.real (K:Set (V n)) * ∏ i, (lam i+ε)) 0 := by fun_prop
  have T := C.continuousWithinAt (s:=Ioi (0:ℝ))
  have H := le_of_tendsto_of_tendsto tendsto_const_nhds T
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), _ from
      (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).mono (fun ε h ↦ bound ε h))
  simpa [lam] using H

end
end MetaMathlibExt
