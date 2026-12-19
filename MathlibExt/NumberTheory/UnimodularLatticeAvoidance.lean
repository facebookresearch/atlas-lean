/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# A unimodular lattice avoiding a small set

Index a finite family of determinant-one lattices by slopes modulo a prime. Small nonzero
points from distinct slopes cannot coincide. A half-open grid cell at each such point
would fill volume one inside an arbitrarily small thickening of the body.
-/

namespace MetaMathlibExt
open Matrix MeasureTheory Set Metric Filter Bornology
open scoped Topology Pointwise ENNReal
private def slopeMatrix {p m : ℕ} [NeZero p] (a : Fin m → ZMod p) :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ :=
  fromBlocks 1 0 (fun i _ ↦ ((a i).val:ℤ)) ((p:ℤ) • 1)
private lemma slope_apply {p m : ℕ} [NeZero p] (a : Fin m → ZMod p) (v : (Unit ⊕ Fin m) → ℤ) :
    (slopeMatrix a *ᵥ v) (.inl ()) = v (.inl ()) ∧
    ∀ i, (slopeMatrix a *ᵥ v) (.inr i) = (a i).val * v (.inl ()) + p * v (.inr i) := by
  constructor
  · simp [slopeMatrix,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.fromBlocks]
  · intro i
    simp [slopeMatrix,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.fromBlocks,Matrix.natCast_apply]

private lemma grid_volume {ι α : Type*} [Fintype ι] [Fintype α] (z : α → ι → ℤ)
    (inj : Function.Injective z) {d ε : ℝ} (hd : 0 < d) (small : d ≤ ε) (K : Set (ι → ℝ))
    (hit : ∀ a, (fun i ↦ d * (z a i : ℝ)) ∈ K) :
    (Fintype.card α : ℝ≥0∞) * ENNReal.ofReal d ^ Fintype.card ι ≤ volume (cthickening ε K) := by
  classical
  let box (a : α) := Set.pi univ (fun i ↦ Ico (d*(z a i:ℝ)) (d*(z a i:ℝ)+d))
  have vol (a : α) : volume (box a)=ENNReal.ofReal d^Fintype.card ι := by
    simp [box,volume_pi_pi,Real.volume_Ico]
  have sep : Pairwise (fun a b ↦ Disjoint (box a) (box b)) := by
    intro a b h; rw [Set.disjoint_left]; intro x hx hy; apply h; apply inj; funext i
    obtain ⟨h0,h1⟩ := hx i trivial; obtain ⟨g0,g1⟩ := hy i trivial
    rcases lt_trichotomy (z a i) (z b i) with lt|eq|gt
    · have I : (z a i:ℝ)+1 ≤ z b i := by exact_mod_cast lt
      nlinarith [mul_le_mul_of_nonneg_left I hd.le]
    · exact eq
    · have I : (z b i:ℝ)+1 ≤ z a i := by exact_mod_cast gt
      nlinarith [mul_le_mul_of_nonneg_left I hd.le]
  have sub : (⋃ a, box a) ⊆ cthickening ε K := by
    rintro x ⟨_,⟨a,rfl⟩,hx⟩
    apply mem_cthickening_of_dist_le _ _ _ _ (hit a)
    apply (dist_pi_le_iff (hd.le.trans small)).mpr; intro i
    have h := hx i trivial; rw [Real.dist_eq,abs_le]; constructor <;> linarith [h.1,h.2]
  have H := measure_mono (μ:=volume) sub
  rw [measure_iUnion sep (fun a ↦ MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico)] at H
  simpa [vol,tsum_fintype] using H

/-- **A bounded Jordan-measurable set smaller than unit volume misses a unimodular lattice.**
Let $N\ge2$ and let $\Omega\subset\mathbb R^N$ be bounded and Jordan measurable with
$\operatorname{Vol}\Omega<1$. Then some lattice of covolume one meets $\Omega$ in no nonzero point.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §7.1,
Theorem 7.1(a) (Minkowski–Hlawka), pp. 34–36,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>.
The finite-slope construction is Clark's; thickened cells give the limiting estimate here. -/
public theorem unimodular_lattice_avoids_jordan_set_of_volume_lt_one {m : ℕ} (hm : 0 < m)
    (S : Set ((Unit ⊕ Fin m) → ℝ)) (bounded : IsBounded S) (null : volume (frontier S) = 0)
    (small : volume S < 1) : ∃ U : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ,
      U.det = 1 ∧ ∀ v : (Unit ⊕ Fin m) → ℤ, v ≠ 0 → U *ᵥ (fun i ↦ (v i : ℝ)) ∉ S := by
  classical
  let K := closure S
  have vk : volume K < 1 := by
    apply lt_of_le_of_lt _ small
    exact (measure_mono (show K ⊆ S ∪ frontier S by rw [←closure_eq_self_union_frontier])).trans
      ((measure_union_le ..).trans_eq (by simp [null]))
  have compact := Metric.isCompact_of_isClosed_isBounded isClosed_closure bounded.closure
  have ev := (tendsto_measure_cthickening_of_isCompact (μ:=volume) compact).eventually
    (gt_mem_nhds vk)
  obtain ⟨ε,hε,ve⟩ : ∃ ε : ℝ, 0<ε ∧ volume (cthickening ε K)<1 :=
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨C,hC,bnd⟩ := bounded.exists_pos_norm_le
  let W := max (max C ε⁻¹) 1 + 1
  obtain ⟨p,pl,hp⟩ := Nat.exists_infinite_primes (⌊W^(m+1)⌋₊+1)
  let primeP : Fact p.Prime := ⟨hp⟩
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  let R := (p:ℝ)^(1/(m+1:ℝ)); let d := (R^m)⁻¹
  have r0 : 0<R := Real.rpow_pos_of_pos pp _
  have rp : R^(m+1)=(p:ℝ) := by
    dsimp [R]; rw [←Real.rpow_natCast,←Real.rpow_mul pp.le]; push_cast; field_simp; simp
  have wR : W<R := by
    apply lt_of_not_ge; intro le
    have H := pow_le_pow_left₀ r0.le le (m+1)
    have H' := (Nat.lt_floor_add_one (W^(m+1))).trans_le
      (show (⌊W^(m+1)⌋₊:ℝ)+1 ≤ p by exact_mod_cast pl)
    linarith [rp]
  have cR : C<R := by dsimp [W] at wR; linarith [le_max_left C ε⁻¹,le_max_left (max C ε⁻¹) 1]
  have oneR : 1<R := by dsimp [W] at wR; linarith [le_max_right (max C ε⁻¹) 1]
  have d0 : 0<d := inv_pos.mpr (pow_pos r0 _)
  have de : d ≤ ε := by
    have eR : ε⁻¹≤R := by dsimp [W] at wR; linarith [le_max_right C ε⁻¹,le_max_left (max C ε⁻¹) 1]
    exact (inv_le_comm₀ (pow_pos r0 _) hε).mpr (eR.trans (le_self_pow₀ oneR.le hm.ne'))
  have dp : d*p=R := by dsimp [d]; rw [←rp,pow_succ]; field_simp
  let M (a : Fin m → ZMod p) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    d • (slopeMatrix a).map Int.cast
  have det (a) : (M a).det=1 := by
    have DI : (slopeMatrix a).det = (p:ℤ)^m := by
      calc _ = (1 : Matrix Unit Unit ℤ).det * (((p:ℤ) • (1:Matrix (Fin m) (Fin m) ℤ))).det :=
              Matrix.det_fromBlocks_zero₁₂ _ _ _
           _ = _ := by rw [det_smul]; simp
    have DR := congrArg (Int.cast : ℤ → ℝ) DI
    rw [show (M a).det=d^Fintype.card (Unit ⊕ Fin m) *
      (((Int.castRingHom ℝ).mapMatrix (slopeMatrix a)).det) by rw [←det_smul]; rfl,←RingHom.map_det]
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Int.coe_castRingHom,DR]
    push_cast; rw [add_comm,←rp]; dsimp [d]; rw [inv_pow]; field_simp; ring
  by_contra! bad
  choose v nz hit using fun a ↦ bad (M a) (det a)
  let z (a) := slopeMatrix a *ᵥ v a
  have coord (a) : (M a) *ᵥ (fun i ↦ (v a i:ℝ))=fun i ↦ d*(z a i:ℝ) := by
    ext i
    change ∑ j, (d * ((slopeMatrix a i j:ℤ):ℝ)) * (v a j:ℝ) = d*(∑ j, slopeMatrix a i j*v a j:ℤ)
    push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have H (a) (i : (Unit ⊕ Fin m)) : |(z a i:ℝ)| * d<R := by
    have h := (norm_le_pi_norm ((M a)*ᵥ fun i ↦ (v a i:ℝ)) i).trans (bnd _ (hit a))
    rw [coord] at h; simpa [Real.norm_eq_abs,abs_mul,abs_of_pos d0,mul_comm] using h.trans_lt cR
  have nondiv (a) : ¬ (p:ℤ) ∣ v a (.inl ()) := by
    intro dv
    have zero (i) (di : (p:ℤ)∣z a i) : z a i=0 := by
      obtain ⟨j,hj⟩ := di; by_contra neq
      have jn : j≠0 := by rintro rfl; simp [hj] at neq
      have one : (1:ℝ)≤|(j:ℝ)| := by
        exact_mod_cast (show (1:ℤ)≤|j| by simpa using Int.one_le_abs jn)
      have h := H a i; rw [hj,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos pp] at h
      nlinarith [mul_le_mul_of_nonneg_right one (show 0≤d*p by positivity),dp]
    have e0 : z a (.inl ()) = v a (.inl ()) := (slope_apply a (v a)).1
    have vz := zero (.inl ()) (e0.symm ▸ dv)
    rw [e0] at vz; apply nz a; funext i; cases i with
    | inl j => cases j; exact vz
    | inr j =>
      have eq : z a (.inr j) = (a j).val*v a (.inl ())+p*v a (.inr j) := (slope_apply a (v a)).2 j
      rw [vz,mul_zero,zero_add] at eq
      have H := zero (.inr j) ⟨_,eq⟩; rw [eq] at H
      exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast hp.ne_zero)
  have inj : Function.Injective z := by
    intro a b eq; have e0 := congrFun eq (.inl ())
    change (slopeMatrix a *ᵥ v a) _=(slopeMatrix b *ᵥ v b) _ at e0
    rw [(slope_apply ..).1,(slope_apply ..).1] at e0
    have n0 : (v a (.inl ()):ZMod p) ≠ 0 := fun e ↦
      nondiv a ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
    funext i; apply mul_right_cancel₀ n0
    have hi := congrArg (Int.cast : ℤ → ZMod p) (congrFun eq (.inr i))
    change (( (slopeMatrix a *ᵥ v a) (.inr i):ℤ):ZMod p)=_ at hi
    simp only [z,(slope_apply ..).2,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val] at hi
    rwa [←e0] at hi
  have V := grid_volume z inj d0 de K (fun a ↦ subset_closure (coord a ▸ hit a))
  have mass : (Fintype.card (Fin m → ZMod p):ℝ≥0∞)*
      ENNReal.ofReal d^Fintype.card (Unit ⊕ Fin m)=1 := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_sum,Fintype.card_unit]
    rw [←ENNReal.ofReal_pow d0.le,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    suffices ((p^m:ℕ):ℝ)*d^(1+m)=1 by rw [this,ENNReal.ofReal_one]
    push_cast; rw [←rp,add_comm]; dsimp [d]; rw [inv_pow,←pow_mul,←pow_mul,Nat.mul_comm]; field_simp
  exact ve.not_ge (mass ▸ V)

end MetaMathlibExt
