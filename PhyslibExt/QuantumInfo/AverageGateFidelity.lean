/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith

/-!
# Average gate fidelity and the Haar second moment

## i. Overview

Apply a Haar-random unitary $V$ to a fixed basis ket $e_o$. The resulting pure state is the
input to a channel. Its mean overlap with the output after undoing the target unitary can be
read off from a single entanglement fidelity, measured on a normalized maximally entangled pair.

## ii. Key results

* `HaarGateFidelity.pure_projector_second_moment` computes the matrix-valued Haar integral of
  two copies of the input projector as $(I+\mathrm{SWAP})/[d(d+1)]$.
* `HaarGateFidelity.average_eq_entanglement` gives $(dF_e+1)/(d+1)$ for a channel and target
  unitary. It holds for every positive finite dimension, including one.

## iii. Table of contents

* A. Haar measure and the symmetries of a column
* B. Mixing two coordinates and normalizing the moments
* C. The pure-projector second moment
* D. Average gate fidelity and entanglement fidelity

## iv. References

M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical operation*,
Physics Letters A 303 (2002), no. 4, 249–252, [DOI](https://doi.org/10.1016/S0375-9601(02)01272-0),
read in arXiv:quant-ph/0205035v2, (1)–(4), p. 1. Nielsen credits the relation
(3) to M., P. and R. Horodecki [6] and the entanglement fidelity to B. Schumacher [2]; neither
earlier work was consulted here. The Haar second-moment identity is proved here.
-/

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory
open scoped Matrix ComplexOrder Kronecker

namespace HaarGateFidelity

/-! ## A. Haar measure and the symmetries of a column -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev G (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private lemma col_norm (U : G ι) (o : ι) : ∑ i, Complex.normSq (U.val i o) = 1 := by
  have h := congrArg (fun X : M ι ↦ (X o o).re) (Matrix.UnitaryGroup.star_mul_self U)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private instance compactG : CompactSpace (G ι) := by
  change CompactSpace (↑(unitary (M ι)) : Set (M ι)); apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro U hU i j
  change U i j ∈ Metric.closedBall (0 : ℂ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  have hh := col_norm (⟨U, hU⟩ : G ι) j
  have hi := Finset.single_le_sum (f := fun i ↦ Complex.normSq (U i j))
    (fun x _ ↦ Complex.normSq_nonneg _)
    (Finset.mem_univ i)
  exact le_of_not_gt fun h ↦ (not_lt_of_ge (hi.trans hh.le)) (Complex.one_lt_normSq_iff.mpr h)

private def entry (o i : ι) : C(G ι, ℂ) :=
  ⟨fun U ↦ U.val i o, (continuous_apply o).comp ((continuous_apply i).comp continuous_subtype_val)⟩

variable [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]

/-- **Normalized Haar measure on the finite-dimensional unitary group.** The Borel Haar measure
is normalized on the whole compact group, so its total mass is one. The two measure properties
are part of the returned object.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, (1)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1)
for the normalized Haar convention. -/
def haarProbability (ι : Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)] :
    {μ : Measure (Matrix.unitaryGroup ι ℂ) // μ.IsHaarMeasure ∧ IsProbabilityMeasure μ} := by
  letI : CompactSpace (Matrix.unitaryGroup ι ℂ) := by exact compactG
  let K : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure K, inferInstance, ⟨Measure.haarMeasure_self (K₀ := K)⟩⟩

variable (μ : Measure (Matrix.unitaryGroup ι ℂ)) [μ.IsHaarMeasure]

private def avg : C(G ι, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ U, f U ∂μ
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' _ _ := integral_const_mul ..

private def poly (o i j k l : ι) := entry o i * entry o j * star (entry o k) * star (entry o l)

private def mom (o i j k l : ι) := avg μ (poly o i j k l)

private lemma sym1 (o i j k l : ι) : mom μ o i j k l = mom μ o j i k l := by
  unfold mom poly; rw [mul_comm (entry o i)]

private lemma sym2 (o i j k l : ι) : mom μ o i j k l = mom μ o i j l k := by
  unfold mom poly; congr 1; ring

private def phase (t i : ι) : ℂ := if t = i then I else 1

private def phU (t : ι) : G ι := ⟨Matrix.diagonal (phase t), by
  rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i; by_cases h : t = i <;> simp [phase, h, Unitary.mem_iff]⟩

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma ph_entry (t o i : ι) (U : G ι) : (phU t * U).val i o = phase t i * U.val i o :=
  Matrix.diagonal_mul ..

private lemma ph_eq (o i j k l t : ι) : mom μ o i j k l =
    (phase t i * phase t j * star (phase t k) * star (phase t l)) * mom μ o i j k l := by
  change (∫ U, poly o i j k l U ∂μ) = _
  rw [← integral_mul_left_eq_self (fun U ↦ poly o i j k l U) (phU t)]
  change _ = _ * ∫ U, poly o i j k l U ∂μ
  rw [← integral_const_mul]; apply integral_congr_ae; filter_upwards with U
  change (phU t * U).val i o * (phU t * U).val j o * star ((phU t * U).val k o) *
    star ((phU t * U).val l o) = _ * (U.val i o * U.val j o * star (U.val k o) * star (U.val l o))
  simp only [ph_entry, star_mul]; ring

private lemma off (o i j k l : ι) (hn : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    mom μ o i j k l = 0 := by
  have force (t : ι) (h : phase t i * phase t j * star (phase t k) * star (phase t l) ≠ 1) :
      mom μ o i j k l = 0 := by
    have hh := ph_eq μ o i j k l t
    by_contra hz; apply h; exact mul_right_cancel₀ hz (by simpa using hh.symm)
  by_cases h1 : i = k
  · subst k; have hj : j ≠ l := by aesop
    apply force j; by_cases he : j = i
    · subst i; norm_num [phase, hj, Complex.ext_iff]
    · norm_num [phase, he, hj, Complex.ext_iff]
  · by_cases h2 : i = l
    · subst l; have hj : j ≠ k := by aesop
      apply force j; by_cases he : j = i
      · subst i; norm_num [phase, hj, Complex.ext_iff]
      · norm_num [phase, he, hj, Complex.ext_iff]
    · apply force i; by_cases he : i = j
      · subst j; norm_num [phase, h1, h2, Complex.ext_iff]
      · norm_num [phase, he, h1, h2, Complex.ext_iff]

private def permU (p : Equiv.Perm ι) : G ι := ⟨p.permMatrix ℂ, by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp⟩

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma perm_entry (p : Equiv.Perm ι) (o i : ι) (U : G ι) :
    (permU p * U).val i o = U.val (p i) o := by
  exact congrFun (Matrix.permMatrix_mulVec (R := ℂ) p (v := fun a ↦ U.val a o)) i

private lemma perm (p : Equiv.Perm ι) (o i j k l : ι) :
    mom μ o (p i) (p j) (p k) (p l) = mom μ o i j k l := by
  symm
  change (∫ U, poly o i j k l U ∂μ) = _
  rw [← integral_mul_left_eq_self (fun U ↦ poly o i j k l U) (permU p)]
  apply integral_congr_ae; filter_upwards with U
  change (permU p * U).val i o * (permU p * U).val j o *
    star ((permU p * U).val k o) * star ((permU p * U).val l o) = _
  simp only [perm_entry]; rfl

private lemma same (o i j : ι) : mom μ o i i i i = mom μ o j j j j := by
  simpa using (perm μ (Equiv.swap i j) o i i i i).symm

/-! ## B. Mixing two coordinates and normalizing the moments -/

-- Equal-modulus coefficients of a balanced two-coordinate unitary.

private def α : ℂ := (1+I)/2

private def β : ℂ := (1-I)/2

private def splitter (i j : ι) : G ι := by
  let S := ((Equiv.swap i j).permMatrix ℂ : M ι)
  have hS : Sᴴ = S := by simp [S, Matrix.conjTranspose_permMatrix]
  have hSS : S*S = 1 := by simp [S, ← Matrix.permMatrix_mul]
  let T := α • (1 : M ι) + β • S
  refine ⟨T, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have hα : star α = β := by simp [α, β, RCLike.star_def, sub_eq_add_neg]
  have hβ : star β = α := by simp [α, β, RCLike.star_def, sub_eq_add_neg]
  change T*Tᴴ = 1
  simp only [T, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hS, hα, hβ, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hSS,
    smul_smul]
  have h₁ : α*β+β*α=1 := by norm_num [α, β, Complex.ext_iff]
  have h₂ : α*α+β*β=0 := by norm_num [α, β, Complex.ext_iff]
  linear_combination (norm := module) h₁ • (1 : M ι) + h₂ • S

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma split_entry (i j o : ι) (U : G ι) :
    (splitter i j * U).val i o = α*U.val i o + β*U.val j o := by
  change (((α • (1 : M ι) + β • (Equiv.swap i j).permMatrix ℂ) * U.val) i o) = _
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change _ + β*(permU (Equiv.swap i j) * U).val i o = _; rw [perm_entry, Equiv.swap_apply_left]

private lemma rotate (o i j : ι) :
    let ix (b : Bool) := if b then i else j
    let w (b : Bool) := if b then α else β
    mom μ o i i i i = ∑ d, ∑ c, ∑ b, ∑ a,
       w a*w b*star (w c)*star (w d)*mom μ o (ix a) (ix b) (ix c) (ix d) := by
  intro ix w
  let F : C(G ι, ℂ) := ∑ a, w a • entry o (ix a)
  have act (U : G ι) :
    (splitter i j * U).val i o = F U := by
    simp [F, ix, w, split_entry, entry, Fintype.sum_bool]
  have he : mom μ o i i i i = avg μ (F*F*star F*star F) := by
    change (∫ U, poly o i i i i U ∂μ) = _
    rw [← integral_mul_left_eq_self (fun U ↦ poly o i i i i U) (splitter i j)]
    apply integral_congr_ae; filter_upwards with U
    change (splitter i j * U).val i o * (splitter i j * U).val i o *
      star ((splitter i j * U).val i o) *
      star ((splitter i j * U).val i o) = F U*F U*star (F U)*star (F U)
    rw [act]
  rw [he]; unfold F
  simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _
  change _ = _ * avg μ (entry o _ * entry o _ * star (entry o _) * star (entry o _)); ring

private lemma ratio (o i j : ι) (hij : i ≠ j) : mom μ o i i i i = 2 * mom μ o i j i j := by
  -- In the fourth power, ten monomials vanish by phases; each remaining coefficient is 1/4.
  have h := rotate μ o i j
  dsimp only at h; simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  have hiiii : α*α*star α*star α = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  have ziiij : mom μ o i i i j = 0 := off μ o _ _ _ _ (by simp [hij])
  have ziiji : mom μ o i i j i = 0 := off μ o _ _ _ _ (by simp [hij])
  have ziijj : mom μ o i i j j = 0 := off μ o _ _ _ _ (by simp [hij])
  have zijii : mom μ o i j i i = 0 := off μ o _ _ _ _ (by simp [Ne.symm hij])
  have hijij : α*β*star α*star β = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  have hijji : α*β*star β*star α = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  have zijjj : mom μ o i j j j = 0 := off μ o _ _ _ _ (by simp [hij])
  have zjiii : mom μ o j i i i = 0 := off μ o _ _ _ _ (by simp [Ne.symm hij])
  have hjiij : β*α*star α*star β = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  have hjiji : β*α*star β*star α = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  have zjijj : mom μ o j i j j = 0 := off μ o _ _ _ _ (by simp [hij])
  have zjjii : mom μ o j j i i = 0 := off μ o _ _ _ _ (by simp [Ne.symm hij])
  have zjjij : mom μ o j j i j = 0 := off μ o _ _ _ _ (by simp [Ne.symm hij])
  have zjjji : mom μ o j j j i = 0 := off μ o _ _ _ _ (by simp [Ne.symm hij])
  have hjjjj : β*β*star β*star β = 1/4 := by norm_num [α, β, Complex.ext_iff, map_ofNat]
  simp only [ziiij, ziiji, ziijj, zijii, zijjj, zjiii, zjijj, zjjii, zjjij, zjjji, hiiii, hijij,
    hijji, hjiij, hjiji, hjjjj, mul_zero, zero_add, add_zero] at h
  rw [← same μ o i j] at h
  have e₁ := sym1 μ o j i i j; have e₂ := sym2 μ o i j j i; have e₃ := (sym1 μ o j i j i).trans e₂
  simp only [e₁, e₂, e₃] at h; linear_combination 2*h

variable [IsProbabilityMeasure μ]

private def halfDiagonal (o : ι) := mom μ o o o o o / 2

private def indic (i j k l : ι) : ℂ :=
  (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)

omit [IsProbabilityMeasure μ] in
private lemma balanced (o i j k l : ι) : mom μ o i j k l = indic i j k l * halfDiagonal μ o := by
  have pair (a b : ι) : mom μ o a b a b = (if a = b then 2 else 1) * halfDiagonal μ o := by
    by_cases h : a = b
    · subst b; simp only [ite_true, halfDiagonal]; rw [same μ o a o]; ring
    · rw [ite_eq_right h, one_mul, halfDiagonal, ← same μ o a o, ratio μ o a b h]; ring
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h; rw [pair]; by_cases h : i = j
    · subst j; norm_num [indic]
    · simp [indic, h]
  · by_cases he : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := he; rw [sym2 μ o i j j i, pair]; have hij : i ≠ j := by aesop
      simp [indic, hij]
    · rw [off μ o i j k l (not_or.mpr ⟨h, he⟩)]; simp [indic, h, he]

-- Squaring the unit column norm fixes the last scalar, also when there is no distinct pair.
private lemma total (o : ι) : ∑ i, ∑ j, mom μ o i j i j = 1 := by
  unfold mom; simp_rw [← map_sum]
  have he : (∑ i, ∑ j, poly o i j i j) = (1 : C(G ι, ℂ)) := by
    ext U; simp only [ContinuousMap.sum_apply, ContinuousMap.one_apply]
    have hc : (∑ i, (Complex.normSq (U.val i o) : ℂ)) = 1 := by exact_mod_cast col_norm U o
    calc
      _ = ∑ i, ∑ j, (Complex.normSq (U.val i o) : ℂ) * (Complex.normSq (U.val j o) : ℂ) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        change U.val i o * U.val j o * star (U.val i o) * star (U.val j o) = _
        simp only [Complex.normSq_eq_conj_mul_self, RCLike.star_def]; ring
      _ = _ := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hc, mul_one]
  rw [he]; change (∫ _ : G ι, (1 : ℂ) ∂μ) = 1; simp

private lemma tval (o : ι) :
    halfDiagonal μ o = (1 : ℂ) / ((Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)+1)) := by
  let : Nonempty ι := ⟨o⟩
  have h := total μ o
  have val (i j : ι) : mom μ o i j i j = (1+(if j = i then 1 else 0 : ℂ))*halfDiagonal μ o := by
    rw [balanced]; unfold indic; by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  simp_rw [val, add_mul, one_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  apply (eq_div_iff (mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)))).mpr
  linear_combination h

private lemma entry_moment (o i j k l : ι) :
    mom μ o i j k l = indic i j k l / ((Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)+1)) := by
  rw [balanced, tval]; ring
/-! ## C. The pure-projector second moment -/

private def colKet (o : ι) (U : G ι) : Ket ι :=
  ⟨fun i ↦ U.val i o, by simpa only [← Complex.normSq_eq_norm_sq] using col_norm U o⟩

private def proj (o : ι) (U : G ι) := (MState.pure (colKet o U)).m

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma proj_apply (o : ι) (U : G ι) (i j : ι) :
    proj o U i j = U.val i o * star (U.val j o) := rfl

open scoped Matrix.Norms.Elementwise in
private lemma tensor_moment (o : ι) : (∫ U, ((proj o U) ⊗ₖ (proj o U) : M (ι × ι)) ∂μ) =
    (1 / ((Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)+1))) •
      ((1 : M (ι × ι)) + Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)) := by
  let F (U : G ι) : M (ι × ι) := proj o U ⊗ₖ proj o U
  have hc (a b : ι × ι) : Continuous (fun U ↦ F U a b) := by
    change Continuous (fun U : G ι ↦ (entry o a.1 U * star (entry o b.1 U)) *
      (entry o a.2 U * star (entry o b.2 U))); fun_prop
  have hi (a b : ι × ι) : Integrable (fun U ↦ F U a b) μ :=
    (hc a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext ⟨i, j⟩ ⟨k, l⟩
  change (∫ U, F U ∂μ) (i, j) (k, l) = _
  have eval : (∫ U, F U ∂μ) (i, j) (k, l) = ∫ U, F U (i, j) (k, l) ∂μ :=
    (congrFun (MeasureTheory.eval_integral (fun a ↦ integrable_pi_iff.mpr (hi a)) (i, j))
      (k, l)).trans
      (MeasureTheory.eval_integral (hi (i, j)) (k, l))
  rw [eval]
  have he : (∫ U, F U (i, j) (k, l) ∂μ) = mom μ o i j k l := by
    apply integral_congr_ae; filter_upwards with U
    change (U.val i o * star (U.val k o)) * (U.val j o * star (U.val l o)) =
      U.val i o * U.val j o * star (U.val k o) * star (U.val l o); ring
  rw [he, entry_moment]
  simp [indic, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Prod.mk.injEq, div_eq_mul_inv, mul_comm, and_comm]

/-- **Pure state sampled by a Haar column.** For a fixed basis label $o$ and a unitary $V$,
this is the state $|Ve_o\rangle\langle Ve_o|$, formed from the normalized $o$th column.
For Haar-random $V$, this is the pure-state ensemble used below, with no choice of ket phase
needed.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, (1)–(2), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1),
where the input is sampled with normalized Haar measure on pure states. -/
def columnState (o : ι) (V : Matrix.unitaryGroup ι ℂ) : MState ι :=
  MState.pure ⟨fun i ↦ V.val i o, by simpa only [← Complex.normSq_eq_norm_sq] using col_norm V o⟩

open scoped Matrix.Norms.Elementwise in
/-- **Haar second moment of a pure-state projector.** For a normalized Haar measure on the unitary
group of a finite complex system, let $P$ be the projector onto a column of its random unitary.
The Bochner integral of $P\otimes P$ is $(I+\mathrm{SWAP})/[d(d+1)]$, with $d$ the dimension and
the swap acting on the two copies of the system. Any fixed basis column can be used, and $d=1$
is included.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, (1)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1)
for the Haar averages in the gate-fidelity problem. The tensor-square integral is proved here.
-/
theorem pure_projector_second_moment
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (o : ι) :
    (∫ V, (columnState o V).m ⊗ₖ (columnState o V).m ∂ν) =
      (1 / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1))) •
        ((1 : Matrix (ι × ι) (ι × ι) ℂ) + Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)) :=
  tensor_moment ν o

/-! ## D. Average gate fidelity and entanglement fidelity -/

private def em (a b : ι) : M ι := Matrix.single a b 1

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma expand (A : M ι) : A = ∑ k, ∑ l, A k l • em k l := by
  ext i j; simp [em, Matrix.single, ite_and, mul_ite, Finset.sum_ite_irrel, smul_eq_mul]

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma eval_exp (Φ : MatrixMap ι ι ℂ) (A : M ι) (i j : ι) :
    Φ A j i = ∑ k, ∑ l, A k l * Φ (em k l) j i := by
  conv_lhs => rw [expand A]; simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

private def fidPoly (o : ι) (Φ : MatrixMap ι ι ℂ) : C(G ι, ℂ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, (Φ (em k l) j i) • poly o i k j l

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma fid_eval (o : ι) (Φ : MatrixMap ι ι ℂ) (U : G ι) :
    fidPoly o Φ U = ((proj o U) * Φ (proj o U)).trace := by
  simp only [fidPoly, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [eval_exp Φ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change _ * (U.val i o * U.val k o * star (U.val j o) * star (U.val l o)) =
    (U.val i o * star (U.val j o)) * (U.val k o * star (U.val l o) * _); ring

private def terms (Φ : MatrixMap ι ι ℂ) : ℂ := ∑ i, ∑ j, Φ (em i j) i j

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma contract (Φ : CPTPMap ι ι) :
    (∑ i, ∑ j, ∑ k, ∑ l, Φ.map (em k l) j i * indic i k j l) =
    (Fintype.card ι : ℂ) + terms Φ.map := by
  -- The identity contraction is fixed by trace preservation. The swapped contraction gives
  -- the same sum of channel entries as the normalized Bell overlap.
  simp_rw [indic, mul_add, Finset.sum_add_distrib]; congr 1
  · have h : ∀ i j k, (∑ l, Φ.map (em k l) j i * (if i = j ∧ k = l then 1 else 0)) =
        if i = j then Φ.map (em k k) j i else 0 := by
      intro i j k; by_cases he : i = j <;> simp [he, mul_ite]
    simp_rw [h, Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]; calc
      _ = ∑ k, (Φ.map (em k k)).trace := rfl
      _ = _ := by
        have tp (k : ι) : (Φ.map (em k k)).trace = (em k k).trace := Φ.TP _
        simp_rw [tp]; simp [em, Matrix.trace, Matrix.single]
  · have h : ∀ i j k, (∑ l, Φ.map (em k l) j i * (if i = l ∧ k = j then 1 else 0)) =
        if k = j then Φ.map (em k i) j i else 0 := by
      intro i j k; by_cases he : k = j <;> simp [he, mul_ite]
    simp_rw [h]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact Finset.sum_comm

private lemma reduce_avg (o : ι) (Φ : CPTPMap ι ι) :
    avg μ (fidPoly o Φ.map) =
       ((Fintype.card ι : ℂ) + terms Φ.map)/((Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)+1)) := by
  simp only [fidPoly, map_sum, map_smul, smul_eq_mul]
  change ∑ i, ∑ j, ∑ k, ∑ l, _ * mom μ o i k j l = _
  simp_rw [entry_moment, ← mul_div_assoc, ← Finset.sum_div]; rw [contract]

private def bell [Nonempty ι] := MState.pure (Ket.MES ι)

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma bell_entry [Nonempty ι] (i j k l : ι) : (bell (ι:=ι)).m (i, j) (k, l) =
    (if i = j then 1 else 0) * (if k = l then 1 else 0) / (Fintype.card ι : ℂ) := by
  unfold bell
  rw [MState.pure_apply]
  simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma bell_prod [Nonempty ι] (Φ : CPTPMap ι ι) (a b c d : ι) :
    (((CPTPMap.id (dIn := ι)).prod Φ) bell).m (a, b) (c, d) =
      Φ.map (em a c) b d / (Fintype.card ι : ℂ) := by
  change ((MatrixMap.id ι ℂ).kron Φ.map bell.m) (a, b) (c, d) = _
  rw [MatrixMap.kron_def]; simp only [MatrixMap.id, LinearMap.id_apply]
  calc
    _ = ∑ x, ∑ y, Φ.map (em x y) b d * bell.m (a, x) (c, y) := by
      simp [em, Matrix.single, ite_and, ite_mul, Finset.sum_ite_irrel]
    _ = _ := by simp only [bell_entry]; simp [mul_ite, ← mul_div_assoc, ← Finset.sum_div]

private def ent [Nonempty ι] (Φ : CPTPMap ι ι) :=
  (((CPTPMap.id (dIn := ι)).prod Φ) bell).exp_val bell.M

omit [MeasurableSpace (G ι)] [BorelSpace (G ι)] in
private lemma ent_eq [Nonempty ι] (Φ : CPTPMap ι ι) :
    (ent Φ:ℂ) = terms Φ.map / (Fintype.card ι : ℂ)^2 := by
  rw [ent, MState.exp_val]
  have h := HermitianMat.inner_eq_trace_rc (((CPTPMap.id (dIn := ι)).prod Φ) bell).M (bell (ι:=ι)).M
  change (ent Φ:ℂ) = _; calc
    _ = ((((CPTPMap.id (dIn := ι)).prod Φ) bell).m * bell.m).trace := h
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        bell_prod, bell_entry]
      simp [mul_ite, ← mul_div_assoc, ← Finset.sum_div, terms, sq, div_div]

private def corrected (Φ : CPTPMap ι ι) (U : G ι) := (CPTPMap.ofUnitary (star U)).compose Φ

private def sample (o : ι) (V : G ι) := MState.pure (colKet o V)

private def gateF (o : ι) (Φ : CPTPMap ι ι) (U : G ι) : ℝ :=
  ∫ V : G ι, ((corrected Φ U) (sample o V)).exp_val (sample o V).M ∂μ

private lemma main [Nonempty ι] (o : ι) (Φ : CPTPMap ι ι) (U : G ι) :
    gateF μ o Φ U = ((Fintype.card ι : ℝ)*ent (corrected Φ U)+1)/((Fintype.card ι : ℝ)+1) := by
  let F := corrected Φ U; let N : ℂ := Fintype.card ι
  have hN : N ≠ 0 := by dsimp only [N]; exact_mod_cast (Fintype.card_ne_zero (α:=ι))
  have hsucc : N+1 ≠ 0 := by dsimp only [N]; exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  have ev (V : G ι) : (F (sample o V)).exp_val (sample o V).M = (fidPoly o F.map V).re := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, fid_eval, Matrix.trace_mul_comm]; rfl
  have hreal : gateF μ o Φ U = (avg μ (fidPoly o F.map)).re := by
    unfold gateF; change (∫ V : G ι, (F (sample o V)).exp_val (sample o V).M ∂μ) = _
    simp_rw [ev]
    exact integral_re ((fidPoly o F.map).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [hreal]; have hh := reduce_avg μ o F
  have e := ent_eq F; change (ent F:ℂ) = terms F.map / N^2 at e
  have he := (eq_div_iff (pow_ne_zero 2 hN)).mp e
  change avg μ (fidPoly o F.map) = (N + terms F.map)/(N*(N+1)) at hh
  have result : avg μ (fidPoly o F.map) = (N*(ent F:ℂ)+1)/(N+1) := by
    rw [hh, ← he]; field_simp; ring
  rw [result]
  change (((((Fintype.card ι : ℝ):ℂ)*(ent F:ℂ)+1)/(((Fintype.card ι : ℝ):ℂ)+1)):ℂ).re = _
  norm_cast

/-- **Entanglement fidelity at the maximally mixed input.** Start with the normalized maximally
entangled state of a reference and a system of the same finite dimension. Apply the channel to
the second system only. The probability that the output passes the original Bell-state test
is the entanglement fidelity; no square root of this overlap is taken.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, before (3), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1).
Nielsen attributes the entanglement-fidelity definition to Schumacher [2], not consulted here.
-/
def entanglementFidelity [Nonempty ι] (Φ : CPTPMap ι ι) : ℝ :=
  let B := MState.pure (Ket.MES ι)
  (((CPTPMap.id (dIn := ι)).prod Φ) B).exp_val B.M

/-- **Haar-average fidelity of a gate implementation.** Draw a unitary $V$ from normalized Haar
measure, take $P=|Ve_o\rangle\langle Ve_o|$, and apply the channel $\Phi$ to $P$. The integrand
is the probability of passing the test for $P$ after undoing the target unitary $U$ on the
output. This averages over all pure inputs, not a finite design.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, (1)–(2), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1),
for the normalized uniform pure-state average and the inverse-target convention. The average over
Haar-random unitaries applied to $e_o$ is defined here. -/
def averageGateFidelity (o : ι) (Φ : CPTPMap ι ι) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ∫ V : Matrix.unitaryGroup ι ℂ, let P := columnState o V
    (((CPTPMap.ofUnitary (star U)).compose Φ) P).exp_val P.M ∂(haarProbability ι).val

/-- **Average gate fidelity in terms of entanglement fidelity.** For a channel $\Phi$ on a
finite complex system of dimension $d\ge1$ and target unitary $U$, the Haar-average gate
fidelity is $(d F_e+1)/(d+1)$, where $F_e$ is the maximally entangled state overlap for the
channel obtained by applying $U^*$ after $\Phi$. This includes mixed channel outputs and any
fixed column used to sample pure inputs.

Source: M. A. Nielsen, *A simple formula for the average gate fidelity of a quantum dynamical
operation*, Physics Letters A 303 (2002), no. 4, 249–252,
[DOI](https://doi.org/10.1016/S0375-9601(02)01272-0), read in
[arXiv:quant-ph/0205035v2, (1)–(3), p. 1](https://arxiv.org/pdf/quant-ph/0205035v2#page=1).
Nielsen gives the inverse-target reduction and a proof of the relation (3), attributed to
M., P. and R. Horodecki [6], not consulted here. -/
theorem average_eq_entanglement [Nonempty ι] (o : ι) (Φ : CPTPMap ι ι)
    (U : Matrix.unitaryGroup ι ℂ) :
    averageGateFidelity o Φ U =
      ((Fintype.card ι : ℝ) * entanglementFidelity ((CPTPMap.ofUnitary (star U)).compose Φ) + 1) /
        ((Fintype.card ι : ℝ) + 1) := by
  let ν := (haarProbability ι).val
  let : ν.IsHaarMeasure := (haarProbability ι).property.1
  let : IsProbabilityMeasure ν := (haarProbability ι).property.2
  exact main ν o Φ U

end HaarGateFidelity
