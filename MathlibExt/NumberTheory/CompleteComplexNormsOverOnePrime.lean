/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic

namespace MetaMathlibExt
open Cardinal Filter MvPolynomial
open scoped Cardinal Topology
noncomputable section

/-- Completeness is for the distance $v(x-y)$, not the usual topology on the complex numbers. -/
public def completeForComplexNorm (v : AbsoluteValue ℂ ℝ) : Prop :=
  letI := v.toNormedField
  CompleteSpace ℂ

/-- Two absolute values are power-equivalent when one is a fixed positive power of the other. -/
public def complexNormPowerEquiv (v w : AbsoluteValue ℂ ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x, v x = (w x) ^ c

private lemma sizeCp (p : ℕ) [Fact p.Prime] : #(ℂ_[p]) = 𝔠 := by
  have hq : #(ℚ_[p]) = 𝔠 := by
    apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
    calc #(ℚ_[p]) ≤ #(PadicSeq p) := mk_quotient_le
         _ ≤ #(ℕ → ℚ) := mk_subtype_le _
         _ = 𝔠 := by simp [aleph0_power_aleph0]
  have ha : #(PadicAlgCl p) ≤ 𝔠 := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
    (by rw [hq,max_eq_left aleph0_le_continuum])
  have approx (x : ℂ_[p]) : ∃ u : ℕ → PadicAlgCl p,
      Tendsto (fun n ↦ (u n : ℂ_[p])) atTop (𝓝 x) := by
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe x)
    choose u hu using hs
    exact ⟨u,by simpa only [hu] using ht⟩
  choose u hu using approx
  apply le_antisymm _ (hq ▸ mk_le_of_injective (algebraMap ℚ_[p] ℂ_[p]).injective)
  calc #(ℂ_[p]) ≤ #(ℕ → PadicAlgCl p) := mk_le_of_injective (f := u) fun x y h ↦
        tendsto_nhds_unique (hu x) (h ▸ hu y)
       _ ≤ 𝔠 ^ ℵ₀ := by rw [mk_arrow,mk_nat,lift_id,lift_id]; exact power_le_power_right ha
       _ = 𝔠 := continuum_power_aleph0

private def scaleVars {ι : Type*} (c : ι → ℚˣ) : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval (fun i ↦ C (c i : ℚ) * X i))
    (aeval (fun i ↦ C (↑(c i)⁻¹ : ℚ) * X i)) (by ext i; simp [← mul_assoc,← C_mul])
    (by ext i; simp [← mul_assoc,← C_mul])

private lemma scaleBasis {ι : Type} (v : ι → ℂ) (hv : IsTranscendenceBasis ℚ v) (c : ι → ℚˣ) :
    ∃ f : ℂ ≃+* ℂ, ∀ i, f (v i) = (c i : ℚ) * v i := by
  let A := Algebra.adjoin ℚ (Set.range v)
  have hcl : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let b := hv.1.aevalEquiv
  let g := (b.symm.trans ((scaleVars c).trans b)).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun i ↦ ?_⟩
  have e : algebraMap A ℂ (b (X i)) = v i := by rw [hv.1.algebraMap_aevalEquiv,aeval_X]
  rw [← e,IsAlgClosure.equivOfEquiv_algebraMap,e]
  change algebraMap A ℂ (b (scaleVars c (b.symm (b (X i))))) = _
  rw [b.symm_apply_apply]; change algebraMap A ℂ (b ((aeval _) (X i))) = _
  rw [aeval_X,hv.1.algebraMap_aevalEquiv,map_mul,aeval_C,aeval_X]; rfl

private def valOf (p : ℕ) [Fact p.Prime] (f : ℂ ≃+* ℂ_[p]) : AbsoluteValue ℂ ℝ where
  toFun x := ‖f x‖
  map_mul' x y := by rw [map_mul,norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := norm_eq_zero.trans f.map_eq_zero_iff
  add_le' x y := by rw [map_add]; exact norm_add_le ..

private lemma transport (p : ℕ) [Fact p.Prime] (f : ℂ ≃+* ℂ_[p]) :
    completeForComplexNorm (valOf p f) ∧ IsNonarchimedean (valOf p f) ∧
      ∀ q : ℚ, valOf p f q = padicNorm p q := by
  refine ⟨?_,fun x y ↦ ?_,fun q ↦ ?_⟩
  · unfold completeForComplexNorm
    let nf := (valOf p f).toNormedField
    let : MetricSpace ℂ := nf.toMetricSpace
    have iso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
      change dist (f x) (f y) = ‖f (-x+y)‖
      rw [dist_comm,dist_eq_norm,map_add,map_neg,sub_eq_add_neg,add_comm]
    exact (iso.isUniformInducing.completeSpace_congr f.surjective).mpr inferInstance
  · change ‖f (x+y)‖ ≤ _; rw [map_add]; exact PadicComplex.isNonarchimedean p ..
  · change ‖f (q:ℂ)‖ = _; rw [map_ratCast]
    rw [← map_ratCast (algebraMap (PadicAlgCl p) ℂ_[p]),← PadicComplex.coe_eq,
      PadicComplex.norm_extends,← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends]
    exact Padic.eq_padicNorm q

/-- **Maximally many inequivalent complete absolute values on the complex field above one prime.**
For each fixed prime the family is indexed by all subsets of the reals. All its members have
exactly the same values on the rationals. Inequivalent means that no positive real exponent
turns one absolute value into the other on every element. Completeness refers to each absolute
value's own metric. The construction uses classical choice: it chooses an abstract field
isomorphism from the complex numbers to the completed algebraic closure of the p-adic numbers,
a transcendence basis, and extensions of the rescalings of that basis to field automorphisms.
No continuity for the usual complex topology is asserted for those choices.

Source: The cardinality question is posed as an exercise in Pete L. Clark, *Algebraic Number
Theory II*, §11.5, Exercise 2.27, p. 81, following the example of multi-completeness,
<https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf#page=81>.
The fixed-prime construction is derived here. -/
public theorem complete_complex_norms_over_one_prime (p : ℕ) [hp : Fact p.Prime] :
    ∃ V : Set ℝ → AbsoluteValue ℂ ℝ,
      (∀ s, completeForComplexNorm (V s) ∧ IsNonarchimedean (V s) ∧
        ∀ q : ℚ, V s q = padicNorm p q) ∧
      (∀ s t, s ≠ t → ¬complexNormPowerEquiv (V s) (V t)) ∧
      #(AbsoluteValue ℂ ℝ) = 2 ^ 𝔠 := by
  classical
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := ℂ_[p])
    (by rw [mk_complex]; exact aleph0_lt_continuum) (Cardinal.eq.mp (by rw [mk_complex,sizeCp]))
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have sz := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (by simp) (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨idx⟩ : Nonempty (s ≃ ℝ) := Cardinal.eq.mp (by rw [←sz,mk_complex,mk_real])
  let u := Units.mk0 (p:ℚ) (by exact_mod_cast hp.out.ne_zero)
  let c (S : Set ℝ) (i : s) : ℚˣ := if idx i ∈ S then u else 1
  choose f hf using fun S ↦ scaleBasis _ hs (c S)
  let V (S : Set ℝ) := valOf p ((f S).trans e)
  have good S := transport p ((f S).trans e)
  have normp : ‖(p : ℂ_[p])‖ = (p:ℝ)⁻¹ := by
    have h := (good ∅).2.2 (p:ℚ)
    change ‖((f ∅).trans e) ((p:ℚ):ℂ)‖ = _ at h
    simpa only [Rat.cast_natCast,map_natCast,padicNorm.padicNorm_p_of_prime,
      Rat.cast_inv] using h
  have separate (S T : Set ℝ) (diff : S ≠ T) : ¬complexNormPowerEquiv (V S) (V T) := by
    rintro ⟨r,_,hr⟩
    have pos : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    have h := hr p
    change ‖((f S).trans e) (p:ℂ)‖ = ‖((f T).trans e) (p:ℂ)‖ ^ r at h
    rw [map_natCast,map_natCast,normp] at h
    have er : r=1 := (Real.rpow_right_inj (by positivity : 0 < (p:ℝ)⁻¹)
      (by simp [ne_of_gt pos])).mp (h.symm.trans (Real.rpow_one _).symm)
    simp only [er,Real.rpow_one] at hr
    apply diff; ext x; obtain ⟨i,rfl⟩ := idx.surjective x
    have z := hr (i:ℂ)
    change ‖e (f S i)‖ = ‖e (f T i)‖ at z
    rw [hf,hf,map_mul,map_mul,map_ratCast,map_ratCast,norm_mul,norm_mul] at z
    have ne : ‖e (i:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero e).mpr (hs.1.ne_zero i))
    have z' := mul_right_cancel₀ ne z
    have neq : (p:ℝ)⁻¹ ≠ 1 := by simp [ne_of_gt pos]
    by_cases a : idx i∈S <;> by_cases b : idx i∈T
    · simp [a,b]
    · exfalso; apply neq; simpa [c,a,b,u,normp] using z'
    · exfalso; apply neq; simpa [c,a,b,u,normp] using z'.symm
    · simp [a,b]
  refine ⟨V,good,separate,le_antisymm ?_ ?_⟩
  · calc #(AbsoluteValue ℂ ℝ) ≤ #(ℂ → ℝ) := mk_le_of_injective DFunLike.coe_injective
         _ = 2 ^ 𝔠 := by
           rw [mk_arrow,mk_complex,mk_real,lift_id]
           change (2 ^ ℵ₀) ^ 𝔠 = _
           rw [← power_mul,aleph0_mul_continuum]
  · rw [← mk_real,← mk_set]
    exact mk_le_of_injective (f := V) (fun S T h ↦ by
      by_contra he; exact separate S T he ⟨1,zero_lt_one,fun x ↦ by rw [h,Real.rpow_one]⟩)

end
end MetaMathlibExt
