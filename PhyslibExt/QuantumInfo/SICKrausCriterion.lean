/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank-one Kraus representations and symmetric informationally complete measurements

## i. The fixed-dimensional criterion

The equivalence relates equiangular unit vectors to a rank-one Kraus representation of a
specific depolarizing channel. It does not assert the existence of such vectors in all dimensions.

## ii. Proof

A rank-one Kraus operator has a one-dimensional range. Subtracting the multiple of its range
projector with the same trace gives an error whose squared Hilbert–Schmidt norm is nonnegative.
The trace of the channel on matrix space forces the sum of those errors' squared norms to vanish.
The channel inverse then gives biorthogonality for synthesis and analysis against the projectors:
the diagonal equations fix the weights and the off-diagonal equations fix the overlaps.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder Kronecker

namespace PhyslibExt.QuantumInfo.SICKraus

/-- Matrices on the single system. -/
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- Labels for a family of exactly $d ^ 2$ operators. -/
private abbrev L (d : ℕ) := Fin (d ^ 2)
/-- The orthogonal projector of a normalized ket. -/
private abbrev P {d : ℕ} (u : Ket (Fin d)) := (MState.pure u).m

/-- **Depolarizing channel at the rank-one threshold.** On a complex $d$-by-$d$ matrix $X$,
this channel acts as $Z(X)=(X+\operatorname{tr}(X)I)/(d+1)$.

Source: S. K. Pandey, V. I. Paulsen, J. Prakash and M. Rahaman, *Entanglement breaking rank
and the existence of SIC POVMs*, J. Math. Phys. 61 (2020), no. 4, 042203,
[DOI](https://doi.org/10.1063/1.5045184), read in
[arXiv:1805.04583v3, p. 1](https://arxiv.org/pdf/1805.04583v3#page=1). -/
public def channel (d : ℕ) [NeZero d] : CPTPMap (Fin d) (Fin d) :=
  let I := (CPTPMap.id : CPTPMap (Fin d) (Fin d))
  let R := CPTPMap.replacement (dIn := Fin d) (MState.uniform (d := Fin d))
  let a := ((d : ℂ) + 1)⁻¹
  let b := (d : ℂ) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  { toLinearMap := a • I.map + b • R.map
    cp := (I.cp.smul ha).add (R.cp.smul hb)
    TP := by
      intro X
      simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul, I.TP X,
        R.TP X, smul_eq_mul]
      dsimp [a, b]; field_simp; ring }

/-- **Matrix action of the depolarizing channel.** For every complex input matrix $X$, the
output is $(X+\operatorname{tr}(X)I)/(d+1)$, whether or not $X$ has trace one.

Source: S. K. Pandey, V. I. Paulsen, J. Prakash and M. Rahaman, *Entanglement breaking rank
and the existence of SIC POVMs*, J. Math. Phys. 61 (2020), no. 4, 042203,
[DOI](https://doi.org/10.1063/1.5045184), read in
[arXiv:1805.04583v3, p. 1](https://arxiv.org/pdf/1805.04583v3#page=1). -/
public lemma channel_apply {d : ℕ} [NeZero d] (X : Matrix (Fin d) (Fin d) ℂ) :
    (channel d).map X = ((d : ℂ) + 1)⁻¹ • (X + X.trace • 1) := by
  have u : (MState.uniform (d := Fin d)).m = (d : ℂ)⁻¹ • (1 : M d) := by
    ext i j; change (diagonal _ : M d) i j = _
    by_cases h : i = j <;> simp [ProbDistribution.uniform, Matrix.smul_apply,
      ProbDistribution.funlike_apply, h]
  have kron (Y : M d) : (X ⊗ₖ Y).traceLeft = X.trace • Y := by
    ext i j; change ∑ k, X k k * Y i j = (∑ k, X k k) * Y i j; rw [Finset.sum_mul]
  change ((d : ℂ) + 1)⁻¹ • X +
    (((d : ℂ) * ((d : ℂ) + 1)⁻¹) • ((X ⊗ₖ (MState.uniform (d := Fin d)).m).traceLeft)) = _
  rw [u, kron, smul_add, smul_smul, smul_smul, smul_smul]; congr 2
  field_simp [NeZero.ne (d : ℂ)]

private lemma project_col {d : ℕ} (K : M d) (h : K.rank = 1) :
    ∃ u : Ket (Fin d), P u * K = K := by
  classical
  let S := LinearMap.range K.mulVecLin
  obtain ⟨v, nv, hv⟩ := (finrank_eq_one_iff' (K := ℂ) (V := S)).mp h
  have ne : ∃ i, v.val i ≠ 0 := by by_contra! e; exact nv (Subtype.ext (funext e))
  let u := Ket.normalize v.val ne
  let r := (Real.sqrt (∑ i, ‖v.val i‖ ^ 2) : ℂ)
  have nz : r ≠ 0 := by
    obtain ⟨i, hi⟩ := ne
    have pos := Finset.sum_pos' (s := Finset.univ) (f := fun i ↦ ‖v.val i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    dsimp [r]; exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  have scale (i) : v.val i = r * u i := by change _ = r * (_ / r); field_simp
  have own : P u *ᵥ u.vec = u.vec := by
    change vecMulVec u.vec (star u.vec) *ᵥ u.vec = _
    rw [vecMulVec_mulVec]; have tr := (MState.pure u).tr'
    change (vecMulVec u.vec (star u.vec)).trace = 1 at tr
    rw [trace_vecMulVec, dotProduct_comm] at tr; rw [tr]; simp
  refine ⟨u, Matrix.ext fun i j ↦ ?_⟩
  let col : S := ⟨K.col j, Pi.single j 1, by simp⟩
  obtain ⟨c, hc⟩ := hv col
  have e : K.col j = (c * r) • u.vec := by
    funext i; calc _ = c * v.val i := (congrArg (fun x : S ↦ x.val i) hc).symm
                   _ = _ := by rw [scale]; exact (mul_assoc ..).symm
  change (P u *ᵥ K.col j) i = _
  have eq : P u *ᵥ K.col j = K.col j := by rw [e, mulVec_smul, own]
  exact congrFun eq i

/-- Inverse of the depolarizing map, as a linear operation on all matrices. -/
private def undo {d : ℕ} : M d →ₗ[ℂ] M d :=
  ((d : ℂ) + 1) • LinearMap.id - (traceLinearMap _ ℂ ℂ).smulRight (1 : M d)

private lemma undo_apply {d : ℕ} (X : M d) : undo X = ((d : ℂ) + 1) • X - X.trace • 1 := rfl
private lemma undo_right {d : ℕ} [NeZero d] (X : M d) : (channel d).map (undo X) = X := by
  rw [channel_apply, undo_apply, trace_sub, trace_smul, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]; have nz : (d : ℂ) + 1 ≠ 0 := by positivity
  have e : ((d : ℂ) + 1) * X.trace - X.trace * d = X.trace := by ring
  rw [e, sub_add_cancel, smul_smul, inv_mul_cancel₀ nz, one_smul]
private lemma undo_left {d : ℕ} [NeZero d] (X : M d) : undo ((channel d).map X) = X := by
  rw [undo_apply, (channel d).TP, channel_apply, smul_smul, mul_inv_cancel₀ (by positivity),
    one_smul, add_sub_cancel_right]

/-- Synthesis from the family of pure-state projectors. -/
private def synth {d : ℕ} (u : L d → Ket (Fin d)) : (L d → ℂ) →ₗ[ℂ] M d where
  toFun c := ∑ i, c i • P (u i)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

/-- Weighted Hilbert–Schmidt analysis against the projectors. -/
private def analyse {d : ℕ} (u : L d → Ket (Fin d)) (w : L d → ℂ) : M d →ₗ[ℂ] (L d → ℂ) where
  toFun X i := w i * ((P (u i)) * X).trace
  map_add' := by intros; ext; simp [trace_add, mul_add]
  map_smul' := by intros; ext; simp [trace_smul]; ring

private lemma inv_iff {d : ℕ} [NeZero d] (u : L d → Ket (Fin d)) (w : L d → ℂ) :
    (∀ X, synth u (analyse u w X) = (channel d).map X) ↔
      ∀ c, analyse u w (undo (synth u c)) = c := by
  let T := synth u; let S := analyse u w
  have dim : Module.finrank ℂ (L d → ℂ) = Module.finrank ℂ (M d) := by
    simp [L, M, Module.finrank_matrix, pow_two]
  have iff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := T)
  constructor
  · intro h
    have onto : Function.Surjective T := fun X ↦ ⟨S (undo X), (h _).trans (undo_right X)⟩
    intro c; exact iff.mpr onto ((h _).trans (undo_right _))
  · intro h
    have inj : Function.Injective T := fun a b e ↦
      (h a).symm.trans ((congrArg (S ∘ undo) e).trans (h b))
    intro X; obtain ⟨c, hc⟩ := iff.mp inj ((channel d).map X)
    have e := h c; change S (undo (T c)) = c at e; rw [hc, undo_left] at e
    exact (congrArg T e).trans hc

private lemma projector_trace {d : ℕ} (u v : Ket (Fin d)) : (P u * P v).trace =
    (‖∑ a, star (u a) * v a‖ ^ 2 : ℝ) := by
  change (vecMulVec u.vec (star u.vec) * vecMulVec v.vec (star v.vec)).trace = _
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_vecMulVec]
  let z := ∑ a, star (u a) * v a
  have e : u.vec ⬝ᵥ star v.vec = star z := by
    simp only [z, dotProduct, star_sum, star_mul', star_star, Pi.star_apply, Ket.apply]
  change z * (u.vec ⬝ᵥ star v.vec) = _
  rw [e]; exact (Complex.mul_conj z).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq z))

private lemma frame_entry {d : ℕ} (u : L d → Ket (Fin d)) (w : L d → ℂ) (i j : L d) :
    analyse u w (undo (synth u (Pi.single j 1))) i =
      w i * (((d : ℂ) + 1) * (P (u i) * P (u j)).trace - 1) := by
  have e : synth u (Pi.single j 1) = P (u j) := by
    change (∑ i, (Pi.single j 1 : L d → ℂ) i • P (u i)) = _; simp [Pi.single_apply, ite_smul]
  rw [e, undo_apply]; unfold analyse; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp [Matrix.mul_sub, trace_sub, trace_smul, MState.tr']

-- The trace of a conjugation on matrix space is the squared modulus of the ordinary trace.
private lemma single_entry {d : ℕ} (K : M d) (a b : Fin d) :
    (K * (single a b 1 : M d) * Kᴴ) a b = K a a * star (K b b) := by
  simp [Matrix.mul_apply, Matrix.single, ite_and]

private lemma supertrace {d : ℕ} [NeZero d] (K : L d → M d)
    (eq : ∀ X, ∑ i, K i * X * (K i)ᴴ = (channel d).map X) :
    ∑ i, (K i).trace * star (K i).trace = d := by
  have sum (a b : Fin d) : (∑ i, K i a a * star (K i b b)) =
      ((d : ℂ) + 1)⁻¹ * (1 + if a = b then 1 else 0) := by
    have e := congrArg (fun X : M d ↦ X a b) (eq (single a b 1))
    simp only [Matrix.sum_apply, single_entry, channel_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply] at e
    by_cases h : a = b <;> simp_all [Matrix.single, Matrix.trace, ite_and, Matrix.one_apply]
  have nz : (d : ℂ) + 1 ≠ 0 := by positivity
  calc _ = ∑ i, ∑ a, ∑ b, K i a a * star (K i b b) := by
             apply Finset.sum_congr rfl; intro i _
             simpa [Matrix.trace, star_sum, Finset.mul_sum, Finset.sum_mul] using
               (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                 (f := fun b a ↦ K i a a * star (K i b b)))
       _ = ∑ a, ∑ b, ∑ i, K i a a * star (K i b b) := by
             rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
       _ = _ := by simp_rw [sum]; simp [← Finset.mul_sum, Finset.sum_add_distrib]; field_simp

private lemma residual_trace {d : ℕ} (K : M d) (u : Ket (Fin d)) (h : P u * K = K) :
    let E := K - K.trace • P u
    (E * Eᴴ).trace = (K * Kᴴ).trace - K.trace * star K.trace := by
  have herm : (P u)ᴴ = P u := (MState.pure u).M.H
  have a : (K * P u).trace = K.trace := (trace_mul_comm ..).trans (congrArg trace h)
  have b : (P u * Kᴴ).trace = star K.trace := by
    rw [← herm, ← conjTranspose_mul, trace_conjTranspose, a]
  have pt : (P u * P u).trace = 1 :=
    (congrArg trace (MState.pure_mul_self u)).trans (MState.pure u).tr'
  dsimp only; rw [conjTranspose_sub, conjTranspose_smul, herm];
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
    trace_smul, smul_eq_mul, pt, a, b]; ring

private lemma aligned {d : ℕ} [NeZero d] (K : L d → M d) (rk : ∀ i, (K i).rank = 1)
    (eq : ∀ X, ∑ i, K i * X * (K i)ᴴ = (channel d).map X) :
    ∃ u : L d → Ket (Fin d), ∀ i, K i = (K i).trace • P (u i) := by
  choose u hu using fun i ↦ project_col (K i) (rk i)
  let E i := K i - (K i).trace • P (u i)
  have mass := congrArg trace (eq 1)
  rw [trace_sum, (channel d).TP] at mass
  simp only [Matrix.mul_one, trace_one, Fintype.card_fin] at mass
  have zero : ∑ i, (E i * (E i)ᴴ).trace = 0 := by
    simp only [E, residual_trace _ _ (hu _), Finset.sum_sub_distrib, mass,
      supertrace K eq, sub_self]
  have pos (i) : 0 ≤ (E i * (E i)ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ pos i)).mp zero
  exact ⟨u, fun i ↦ sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp
    (each i (Finset.mem_univ _)))⟩

private lemma sand {d : ℕ} (u : Ket (Fin d)) (X : M d) : P u * X * P u = (P u * X).trace • P u := by
  change vecMulVec u.vec (star u.vec) * X * vecMulVec u.vec (star u.vec) =
    (vecMulVec u.vec (star u.vec) * X).trace • vecMulVec u.vec (star u.vec)
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm, vecMulVec_smul]

private lemma conjugate {d : ℕ} (z : ℂ) (u : Ket (Fin d)) (X : M d) :
    (z • P u) * X * (z • P u)ᴴ = (z * star z * (P u * X).trace) • P u := by
  have herm : (P u)ᴴ = P u := (MState.pure u).M.H
  rw [conjTranspose_smul, herm, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, sand, smul_smul, smul_smul, mul_assoc]

private lemma grams_iff {d : ℕ} [NeZero d] (u : L d → Ket (Fin d)) (w : L d → ℂ) :
    (∀ X, synth u (analyse u w X) = (channel d).map X) ↔
    ∀ i j, w i * (((d : ℂ) + 1) * (P (u i) * P (u j)).trace - 1) =
      if i = j then 1 else 0 := by
  rw [inv_iff]; constructor
  · intro h i j; rw [← frame_entry]; simpa [Pi.single_apply] using congrFun (h (Pi.single j 1)) i
  · intro h
    let V := (analyse u w).comp (undo.comp (synth u))
    have one (j : L d) : V (Pi.single j 1) = Pi.single j 1 := by
      funext i; rw [Pi.single_apply]; exact (frame_entry ..).trans (h i j)
    intro c
    have e : ∑ j, c j • (Pi.single j 1 : L d → ℂ) = c := by
      funext i; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    change V c = c; conv_lhs => rw [← e, map_sum]; simp only [map_smul, one]
    exact e

/-- **Rank-one Kraus criterion for symmetric informational completeness.** Fix $d\ge2$ and let
$Z(X)=(X+\operatorname{tr}(X)I)/(d+1)$. Exactly $d^2$ rank-one Kraus operators can represent
$Z$ if and only if there are $d^2$ unit vectors in $\mathbb C^d$ whose squared overlaps are
$1/(d+1)$ for distinct indices. This equivalence does not assert that a symmetric
informationally complete measurement exists in every dimension.

Source: S. K. Pandey, V. I. Paulsen, J. Prakash and M. Rahaman, *Entanglement breaking rank
and the existence of SIC POVMs*, J. Math. Phys. 61 (2020), no. 4, 042203,
[DOI](https://doi.org/10.1063/1.5045184), read in
[arXiv:1805.04583v3, Corollary III.6(a)–(b), p. 13](https://arxiv.org/pdf/1805.04583v3#page=13).
For fixed $d\ge2$, this corollary equates SIC existence with $\operatorname{ebr}(Z)=d^2$.
Since $Z$ has Choi rank $d^2$, this is equivalent to the existence of a representation with
exactly $d^2$ rank-one Kraus operators. Equation (2), p. 3, credits the SIC-to-Kraus direction
to Caves [4] (not read). -/
public theorem exists_rankOne_kraus_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    (∃ K : Fin (d ^ 2) → Matrix (Fin d) (Fin d) ℂ, (∀ i, (K i).rank = 1) ∧
      ∀ X, ∑ i, K i * X * (K i)ᴴ = (channel d).map X) ↔
    ∃ u : Fin (d ^ 2) → Ket (Fin d), ∀ i j, i ≠ j →
      ‖∑ a, star (u i a) * u j a‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
  let : NeZero d := ⟨by omega⟩
  have nz : (d : ℂ) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨K, rk, eq⟩; obtain ⟨u, hu⟩ := aligned K rk eq
    let w i := (K i).trace * star (K i).trace
    have h := (grams_iff u w).mp (fun X ↦ by
      rw [← eq]; change (∑ i, (w i * (P (u i) * X).trace) • P (u i)) = _
      apply Finset.sum_congr rfl; intro i _; symm
      calc _ = ((K i).trace • P (u i)) * X * ((K i).trace • P (u i))ᴴ :=
               congrArg (fun B : M d ↦ B * X * Bᴴ) (hu i)
           _ = _ := conjugate ..)
    have hw (i) : w i * d = 1 := by simpa [MState.pure_mul_self, MState.tr'] using h i i
    refine ⟨u, fun i j hij ↦ ?_⟩
    have w0 : w i ≠ 0 := fun z ↦ by simpa [z] using hw i
    have off := h i j; rw [ite_eq_right hij, mul_eq_zero, or_iff_right w0, sub_eq_zero,
      projector_trace] at off
    have : (((‖∑ a, star (u i a) * u j a‖ ^ 2 : ℝ) : ℂ)) = 1 / ((d : ℂ) + 1) := by
      apply (eq_div_iff nz).mpr; rwa [mul_comm]
    apply Complex.ofReal_injective; push_cast at this ⊢; exact this
  · rintro ⟨u, h⟩
    let z : ℂ := (Real.sqrt d : ℂ)⁻¹
    have w : z * star z = (d : ℂ)⁻¹ := by
      change _ * (starRingEnd ℂ) _ = _; simp [z, ← mul_inv, ← Complex.ofReal_mul]
    let K i := z • P (u i)
    refine ⟨K, fun i ↦ ?_, ?_⟩
    · have zz : z ≠ 0 := by dsimp [z]; positivity
      rw [show (K i).rank = (P (u i)).rank from rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero zz)]
      exact ((MState.pure (u i)).pure_iff_rank_eq_one).mp ⟨u i, rfl⟩
    · have H := (grams_iff u (fun _ ↦ (d : ℂ)⁻¹)).mpr (fun i j ↦ by
        by_cases e : i = j
        · subst j; simp [MState.pure_mul_self, MState.tr', NeZero.ne (d : ℂ)]
        · rw [projector_trace, h i j e, ite_eq_right e]; push_cast; field_simp; ring)
      intro X; rw [← H]; change _ = ∑ i, ((d : ℂ)⁻¹ * (P (u i) * X).trace) • P (u i)
      apply Finset.sum_congr rfl; intro i _
      dsimp only [K]; rw [conjugate, w]

end PhyslibExt.QuantumInfo.SICKraus
