/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.LinearAlgebra.Matrix.EntrywiseExpPSD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-!
# Entrywise infinite divisibility of nonnegative symmetric matrices

The limit of the positive powers at exponent zero detects the support classes. Within a class,
differentiation at zero tests the logarithm on zero-sum vectors. Conversely, centering this
logarithm at one index produces a positive semidefinite matrix to which we apply the entrywise
exponential theorem.
-/

namespace Matrix
namespace EntrywiseDivisibility

open Filter Topology

variable {ι : Type*} [Fintype ι]

private lemma quad_sum (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (B *ᵥ x) = ∑ i, ∑ j, (x i * x j) * B i j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype ι] in
private lemma support_equivalence [Finite ι] (A : Matrix ι ι ℝ) (hs : A.IsSymm)
    (hn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i)
    (powers : ∀ t : ℝ, 0 < t → (A.map (· ^ t)).PosSemidef) :
    Equivalence (fun i j ↦ 0 < A i j) := by
  classical
  let := Fintype.ofFinite ι
  let U : Matrix ι ι ℝ := of fun i j ↦ if 0 < A i j then 1 else 0
  have lim : Tendsto (fun t : ℝ ↦ A.map (· ^ t)) (𝓝[>] 0) (𝓝 U) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    change Tendsto (fun t : ℝ ↦ (A i j) ^ t) _ (𝓝 (if 0 < A i j then 1 else 0))
    by_cases h : 0 < A i j
    · simp only [h, ite_true, Real.rpow_def_of_pos h]
      have c : Continuous (fun t : ℝ ↦ Real.exp (Real.log (A i j) * t)) := by fun_prop
      simpa using (c.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · have z : A i j = 0 := le_antisymm (le_of_not_gt h) (hn i j)
      rw [ite_eq_right h, z]; apply tendsto_const_nhds.congr'
      exact Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ (Real.zero_rpow ht.ne').symm
  have pos := isClosed_setOfPred_posSemidef.mem_of_tendsto lim
    (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ powers t ht)
  change U.PosSemidef at pos
  refine ⟨hd, fun {i j} h ↦ hs.apply i j ▸ h, ?_⟩
  intro i j k hij hjk
  let x : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have q : star x ⬝ᵥ U *ᵥ x = 0 := by
    simp only [star_trivial, x, mulVec_sub, mulVec_single_one, sub_dotProduct, single_dotProduct,
      Pi.sub_apply, col_apply, one_mul]
    have hji : 0 < A j i := by rwa [hs.apply i j]
    simp [U, hd, hij, hji]
  have col := congrFun (pos.dotProduct_mulVec_zero_iff.mp q) k
  simp only [x, mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply, Pi.zero_apply,
    sub_eq_zero] at col
  by_contra! h
  have hk : 0 < A k j := by rwa [hs.apply j k]
  have hi : ¬ 0 < A k i := by rw [hs.apply i k]; exact not_lt_of_ge h
  simp [U, hk, hi] at col

-- On a strictly positive block the constant term of the quadratic form is (∑ x_i)².
private lemma log_on_zero_sum (B : Matrix ι ι ℝ) (hb : ∀ i j, 0 < B i j)
    (powers : ∀ t : ℝ, 0 < t → (B.map (· ^ t)).PosSemidef)
    (x : ι → ℝ) (hx : ∑ i, x i = 0) : 0 ≤ x ⬝ᵥ (B.map Real.log *ᵥ x) := by
  let f (t : ℝ) := ∑ i, ∑ j, (x i * x j) * Real.exp (Real.log (B i j) * t)
  have entry (i j) : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log (B i j) * t))
      (Real.log (B i j)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log (B i j))).exp
  have deriv : HasDerivAt f (∑ i, ∑ j, (x i * x j) * Real.log (B i j)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (entry i j).const_mul _
  have f0 : f 0 = 0 := by simp [f, ← Finset.mul_sum, hx]
  have fp (t : ℝ) (ht : 0 < t) : 0 ≤ f t := by
    have h := (powers t ht).dotProduct_mulVec_nonneg x
    simpa only [star_trivial, quad_sum, map_apply, Real.rpow_def_of_pos (hb _ _), f] using h
  rw [quad_sum]; apply ge_of_tendsto deriv.tendsto_slope_zero_right
  apply Filter.mem_of_superset self_mem_nhdsWithin; intro t ht
  change 0 ≤ t⁻¹ • (f (0 + t) - f 0)
  rw [zero_add, f0, sub_zero, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr ht.le) (fp t ht)

private lemma exp_of_conditional {L : Matrix ι ι ℝ} (sym : L.IsSymm) (a : ι)
    (cond : ∀ x : ι → ℝ, ∑ i, x i = 0 → 0 ≤ x ⬝ᵥ (L *ᵥ x)) : (L.map Real.exp).PosSemidef := by
  classical
  let T : Matrix ι ι ℝ := 1 - vecMulVec (Pi.single a 1) (1 : ι → ℝ)
  have cm (j) : T.col j = Pi.single j 1 - Pi.single a 1 := by
    ext i; change (1 : Matrix ι ι ℝ) i j - (Pi.single a 1 : ι → ℝ) i * 1 = _
    by_cases h : i = j <;> simp [Matrix.one_apply, Pi.single_apply, h, eq_comm]
  have zero (x : ι → ℝ) : ∑ i, (T *ᵥ x) i = 0 := by
    simp only [T, sub_mulVec, one_mulVec, vecMulVec_mulVec, one_dotProduct]
    simp [Pi.single_apply, Finset.sum_sub_distrib, MulOpposite.smul_eq_mul_unop]
  let K := Tᵀ * L * T
  have kp : K.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_conjTranspose_mul_mul T (isHermitian_iff_isSymm.mpr sym)
    · intro x; rw [star_trivial]; change 0 ≤ x ⬝ᵥ ((Tᵀ * L * T) *ᵥ x)
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact cond _ (zero x)
  have entry (i j) : K i j = L i j - L i a - L a j + L a a := by
    change (Tᵀ * L * T) i j = _; rw [Matrix.mul_assoc]
    change T.col i ⬝ᵥ (L *ᵥ T.col j) = _
    simp only [cm, mulVec_sub, mulVec_single_one, sub_dotProduct, single_dotProduct, one_mul,
      Pi.sub_apply, col_apply]; ring
  let d (i) := L i a - L a a / 2
  let D := diagonal (fun i ↦ Real.exp (d i))
  have eq : L.map Real.exp = D * K.map Real.exp * Dᴴ := by
    ext i j; simp only [D, diagonal_conjTranspose, mul_diagonal, diagonal_mul, star_trivial,
      map_apply, ← Real.exp_add]; congr 1; rw [entry]; dsimp [d]; rw [sym.apply j a]; ring
  rw [eq]; exact kp.map_exp.mul_mul_conjTranspose_same _

-- Group the global quadratic form by the fibers of the support-class map. Cross-fiber
-- entries vanish, so the result is the sum of the individual nonnegative quadratic forms.
omit [Fintype ι] in
private lemma assemble {β : Type*} [Finite ι] [Finite β] (f : ι → β) (B : Matrix ι ι ℝ)
    (sym : B.IsSymm) (off : ∀ i j, f i ≠ f j → B i j = 0)
    (blocks : ∀ b, (B.submatrix (fun i : {i // f i = b} ↦ i.val) Subtype.val).PosSemidef) :
    B.PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite β
  apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr sym); intro x
  rw [star_trivial, quad_sum, ← Fintype.sum_fiberwise f (fun i ↦ ∑ j, x i * x j * B i j)]
  apply Finset.sum_nonneg; intro b _
  have p := (blocks b).dotProduct_mulVec_nonneg (fun i ↦ x i.val)
  rw [star_trivial, quad_sum] at p
  convert p using 1; apply Finset.sum_congr rfl; intro i _; symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro j hj; have ne : f j ≠ b := fun e ↦ hj ⟨⟨j, e⟩, rfl⟩
    rw [off _ _ (fun e ↦ ne (e.symm.trans i.property)), mul_zero]
  · intro j; rfl

end EntrywiseDivisibility

open EntrywiseDivisibility in
/-- **Infinite divisibility under entrywise powers.** Let $A$ be a finite symmetric nonnegative
real matrix with positive diagonal. Every positive real entrywise power is positive semidefinite
if and only if positive entries define an equivalence relation and the entrywise logarithm on
each class has nonnegative quadratic form on all vectors with coordinate sum zero.

Sources: R. Bhatia and T. Jain, *Positivity properties of the matrix $[(i+j)^{i+j}]$*,
Arch. Math. 103 (2014), 279–283, read in
[arXiv:1803.04174v1, §2, p. 2](https://arxiv.org/pdf/1803.04174v1#page=2), state the
positive-entry logarithm criterion, crediting Loewner (original not read). V. S. Panwar and
A. S. Reddy, *Positivity of Hadamard powers of a few band matrices*, Electron. J. Linear Algebra
38 (2022), 85–90, read in
[arXiv:2103.12550v2, Lemma 2.5, pp. 4–5](https://arxiv.org/pdf/2103.12550v2#page=5), prove the
three-index obstruction with two consecutive positive entries and a zero at the third pair. The
equivalence for arbitrary zero patterns, including empty index sets, is proved here. -/
public theorem posSemidef_all_entrywise_rpow_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hs : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i) :
    (∀ t : ℝ, 0 < t → (A.map (· ^ t)).PosSemidef) ↔
      Equivalence (fun i j ↦ 0 < A i j) ∧
        ∀ a (x : {i // 0 < A a i} → ℝ), ∑ i, x i = 0 →
          0 ≤ x ⬝ᵥ (((A.submatrix Subtype.val Subtype.val).map Real.log) *ᵥ x) := by
  classical
  constructor
  · intro powers
    have e := support_equivalence A hs hn hd powers
    refine ⟨e, fun a x hx ↦ ?_⟩
    let B : Matrix {i // 0 < A a i} {i // 0 < A a i} ℝ := A.submatrix Subtype.val Subtype.val
    exact log_on_zero_sum B (fun i j ↦ e.trans (e.symm i.property) j.property)
      (fun t ht ↦ (powers t ht).submatrix Subtype.val) x hx
  · rintro ⟨rel, cond⟩ t ht
    let R : Setoid ι := ⟨_, rel⟩
    let f : ι → Quotient R := Quotient.mk R
    let := Fintype.ofFinite (Quotient R)
    apply assemble f _ (hs.map _)
    · intro i j ne
      have z : A i j = 0 := le_antisymm (le_of_not_gt (fun h ↦ ne (Quotient.sound h))) (hn _ _)
      simp [z, Real.zero_rpow ht.ne']
    · intro b
      let a := b.out
      let C := {i : ι // 0 < A a i}
      let L : Matrix C C ℝ := (A.submatrix Subtype.val Subtype.val).map Real.log
      have sym : L.IsSymm := (hs.submatrix _).map _
      have cp : ∀ x : C → ℝ, ∑ i, x i = 0 → 0 ≤ x ⬝ᵥ ((t • L) *ᵥ x) := by
        intro x hx; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg ht.le (cond a x hx)
      have pos := exp_of_conditional (L := t • L) (sym.smul t) (⟨a, hd a⟩ : C) cp
      let g (i : {i // f i = b}) : C := ⟨i.val, Quotient.exact (b.out_eq.trans i.property.symm)⟩
      convert pos.submatrix g using 1
      ext i j; change A i.val j.val ^ t = Real.exp (t * Real.log (A i.val j.val))
      rw [Real.rpow_def_of_pos (rel.trans (rel.symm (g i).property) (g j).property), mul_comm]

end Matrix
