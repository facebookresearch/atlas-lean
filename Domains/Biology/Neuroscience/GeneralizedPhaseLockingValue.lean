/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
public import MathlibExt.Analysis.InnerProductSpace.BestRankOneFrobenius

/-!
# Generalized phase locking analysis

A row of the coupling matrix is an LFP channel and a column is a spiking unit. For each unit
its finite spike index can be the dependent sum of its spike indices over trials; the inputs
are the LFP phases or analytic signals **evaluated at those spikes**. Thus trials are pooled
by spike, not averaged with equal trial weights. The raw gPLV is the leading singular value
for either construction. The dimension-normalized unit bound is for the phase-only matrix;
the random-matrix detection threshold instead uses the whitened analytic-signal matrix.

## References

* S. Safavi, T. I. Panagiotaropoulos, V. Kapoor, J. F. Ramirez-Villegas, N. K. Logothetis
  and M. Besserve, *Uncovering the organization of neural circuits with Generalized Phase
  Locking Analysis*, PLOS Computational Biology 19 (2023), e1010983,
  <https://doi.org/10.1371/journal.pcbi.1010983>.
-/

@[expose] public section

namespace SpikeFieldCoupling

open WithLp
open scoped ComplexConjugate Matrix

variable {nc nu : ℕ}

/-- Given real phases at a finite set of spikes, the complex PLV is the mean of `exp(i φ)`
across spikes. For an empty sample its value is zero by the division convention.

Sources: Safavi et al. (2023), Eqs. (13)–(14).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def phaseLockingCoefficient {S : Type*} [Fintype S] (φ : S → ℝ) : ℂ :=
  (∑ s, Complex.exp (Complex.I * (φ s : ℂ))) / (Fintype.card S : ℂ)

/-- Given finite spike sets `S j` for the units and channel phases sampled at those spikes,
entry `(i,j)` is the complex phase-locking coefficient for channel `i` and unit `j`.
A unit with no spikes gives a zero column.

Sources: Safavi et al. (2023), Eq. (16).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def phaseCouplingMatrix {S : Fin nu → Type*} [∀ j, Fintype (S j)]
    (φ : (i : Fin nc) → (j : Fin nu) → S j → ℝ) : Matrix (Fin nc) (Fin nu) ℂ :=
  fun i j ↦ phaseLockingCoefficient (φ i j)

/-- Given finite spike sets `S j` and complex analytic LFP samples at those spikes, entry
`(i,j)` is the sum of channel `i`'s samples for unit `j` divided by the square root of
that unit's total spike count. With no spikes the column is zero. This is not a phase mean.

Sources: Safavi et al. (2023), Eqs. (15), (17).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def analyticCouplingMatrix {S : Fin nu → Type*} [∀ j, Fintype (S j)]
    (L : (i : Fin nc) → (j : Fin nu) → S j → ℂ) : Matrix (Fin nc) (Fin nu) ℂ :=
  fun i j ↦ (∑ s, L i j s) / (Real.sqrt (Fintype.card (S j)) : ℂ)

/-- For a complex matrix of channel-by-unit couplings, the generalized phase locking value
is its largest singular value, with the Euclidean norms on both coordinate spaces. Index `0`
denotes the largest singular value; for a zero matrix (including empty sizes) the value is zero.

Sources: Safavi et al. (2023), Eqs. (3), (18)–(19).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def generalizedPLV (C : Matrix (Fin nc) (Fin nu) ℂ) : ℝ :=
  C.toEuclideanLin.singularValues 0

/-- The gPLV of any finite complex coupling matrix equals its Euclidean operator norm.

Sources: Safavi et al. (2023), Eqs. (3), (18); operator-norm identity derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_eq_opNorm (C : Matrix (Fin nc) (Fin nu) ℂ) :
    generalizedPLV C = ‖C.toEuclideanLin.toContinuousLinearMap‖ :=
  (MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation.opNorm_eq_singularValues_zero
    C.toEuclideanLin).symm

/-- With finite channel and unit sets, the dimension-normalized gPLV is the raw gPLV divided
by `√(nc nu)`. It is zero for an empty dimension. Its unit bound requires phase-only couplings.

Sources: Safavi et al. (2023), Materials and methods, “Optional normalization for gPLV”.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def normalizedPLV (C : Matrix (Fin nc) (Fin nu) ℂ) : ℝ :=
  generalizedPLV C / Real.sqrt ((nc : ℝ) * nu)

/-- For any finite spike sample, including the empty sample, the complex phase mean has
modulus at most one.

Sources: Safavi et al. (2023), Eqs. (13), (16) and the dimension normalization of gPLV.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem norm_phaseLockingCoefficient_le_one {S : Type*} [Fintype S] (φ : S → ℝ) :
    ‖phaseLockingCoefficient φ‖ ≤ 1 := by
  rw [phaseLockingCoefficient, norm_div]
  by_cases h : Fintype.card S = 0
  · simp [h]
  have hn : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [Complex.norm_natCast, div_le_one₀ hn]
  simpa only [Complex.norm_exp_I_mul_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using norm_sum_le Finset.univ (fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)))

open scoped Matrix.Norms.Frobenius in
/-- For finite channel and unit sets and any real phases sampled over each unit's finite set
of spikes, the dimension-normalized gPLV of the phase-only matrix lies in `[0,1]`. Empty
sizes and silent units use the zero conventions of the two means. No bound on the raw
analytic-signal gPLV is asserted.

Sources: Safavi et al. (2023), Eq. (16) and the dimension normalization of gPLV.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem normalizedPLV_phaseCouplingMatrix_mem {S : Fin nu → Type*} [∀ j, Fintype (S j)]
    (φ : (i : Fin nc) → (j : Fin nu) → S j → ℝ) :
    normalizedPLV (phaseCouplingMatrix φ) ∈ Set.Icc (0 : ℝ) 1 := by
  let C := phaseCouplingMatrix φ
  have hF : ‖C‖ ≤ Real.sqrt ((nc : ℝ) * nu) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ∑ j, ‖C i j‖ ^ (2 : ℝ) ≤ ∑ _ : Fin nc, ∑ _ : Fin nu, (1 : ℝ) := by
           apply Finset.sum_le_sum; intro i _
           apply Finset.sum_le_sum; intro j _
           rw [Real.rpow_two]
           have h : ‖C i j‖ ≤ 1 := norm_phaseLockingCoefficient_le_one (φ i j)
           simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
         _ = _ := by simp
  have hop : ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖C‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := Matrix.frobenius_norm_mul C (Matrix.replicateCol Unit (ofLp x))
    change ‖Matrix.replicateCol Unit (C *ᵥ ofLp x)‖ ≤ _ at h
    change ‖Matrix.toLpLin 2 2 C x‖ ≤ ‖C‖ * ‖x‖
    rw [Matrix.toLpLin_apply]
    simpa only [Matrix.frobenius_norm_replicateCol, toLp_ofLp] using h
  change 0 ≤ generalizedPLV C / _ ∧ generalizedPLV C / _ ≤ 1
  rw [generalizedPLV_eq_opNorm]
  exact ⟨div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _),
    div_le_of_le_mul₀ (Real.sqrt_nonneg _) zero_le_one (by simpa using hop.trans hF)⟩

/-- If the finite complex coupling matrix factors as a field pattern times a conjugate spike
pattern, its gPLV is exactly the product of their Euclidean norms, including a zero factor.

Sources: Safavi et al. (2023), Eqs. (18)–(19); exact separable case derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_separable (u : Fin nc → ℂ) (v : Fin nu → ℂ) :
    generalizedPLV (Matrix.vecMulVec u (star v)) = ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  rw [generalizedPLV_eq_opNorm]
  have h := InnerProductSpace.symm_toEuclideanLin_rankOne (toLp 2 u) (toLp 2 v)
  change Matrix.toEuclideanLin.symm _ = Matrix.vecMulVec u (star v) at h
  rw [← h, LinearEquiv.apply_symm_apply]
  exact InnerProductSpace.norm_rankOne _ _

/-- With positive channel and unit counts, separable channel and unit phase factors all of
modulus one attain normalized gPLV one. The factors need not have identical phases.

Sources: Safavi et al. (2023), dimension normalization of gPLV (all-ones example);
unit phase factors derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem normalizedPLV_separable_eq_one (hc : 0 < nc) (hu : 0 < nu)
    (u : Fin nc → ℂ) (v : Fin nu → ℂ) (hf : ∀ i, ‖u i‖ = 1) (hs : ∀ j, ‖v j‖ = 1) :
    normalizedPLV (Matrix.vecMulVec u (star v)) = 1 := by
  rw [normalizedPLV, generalizedPLV_separable, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sqrt_mul (Nat.cast_nonneg nc)]
  have hn : Real.sqrt (nc : ℝ) * Real.sqrt (nu : ℝ) ≠ 0 := by positivity
  simpa [hf, hs] using div_self hn

/-- With one channel, gPLV is the root sum of squared moduli of the unit couplings. Different
locking phases do not cancel, and the empty row has gPLV zero.

Sources: Safavi et al. (2023), discussion of Fig. 3 and Eqs. (16)–(19); formula derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_singleChannel (C : Matrix (Fin 1) (Fin nu) ℂ) :
    generalizedPLV C = Real.sqrt (∑ j, ‖C 0 j‖ ^ 2) := by
  have h : C = Matrix.vecMulVec (fun _ ↦ 1) (star (star (C 0))) := by
    ext i j
    rw [Subsingleton.elim i 0]
    simp [Matrix.vecMulVec_apply]
  conv_lhs => rw [h, generalizedPLV_separable]
  simp [EuclideanSpace.norm_eq]

/-- With one spiking unit, gPLV is the root sum of squared moduli of its channel couplings,
including zero for an empty column.

Sources: Safavi et al. (2023), Eqs. (16)–(19); one-unit formula derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_singleUnit (C : Matrix (Fin nc) (Fin 1) ℂ) :
    generalizedPLV C = Real.sqrt (∑ i, ‖C i 0‖ ^ 2) := by
  have h : C = Matrix.vecMulVec (fun i ↦ C i 0) (star (fun _ ↦ (1 : ℂ))) := by
    ext i j
    rw [Subsingleton.elim j 0]
    simp [Matrix.vecMulVec_apply]
  conv_lhs => rw [h, generalizedPLV_separable]
  simp [EuclideanSpace.norm_eq]

/-- For one spiking unit and one LFP channel, the phase-only gPLV is the magnitude of the
ordinary complex PLV of the given finite spike sample (zero if there are no spikes).

Sources: Safavi et al. (2023), Eqs. (13), (16), (18); scalar reduction derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_singlePair {S : Type*} [Fintype S] (φ : S → ℝ) :
    generalizedPLV (phaseCouplingMatrix (nc := 1) (nu := 1) (S := fun _ ↦ S)
      (fun _ _ ↦ φ)) = ‖phaseLockingCoefficient φ‖ := by
  rw [generalizedPLV_singleChannel]
  simp [phaseCouplingMatrix, Real.sqrt_sq (norm_nonneg _)]

/-- Multiplying a finite complex coupling matrix by a common scalar of modulus one does not
change its gPLV.

Sources: Safavi et al. (2023), Eqs. (16), (18); invariance under a phase shift derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_phaseShift (C : Matrix (Fin nc) (Fin nu) ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    generalizedPLV (z • C) = generalizedPLV C := by
  simp [generalizedPLV_eq_opNorm, map_smul, norm_smul, hz]

/-- Adding one real angle to every sampled phase leaves the phase-only gPLV unchanged, for
any finite set of channels, units and spikes. This shifts the LFP phase reference itself.

Sources: Safavi et al. (2023), Eqs. (16), (18); sample-level invariance derived here.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem generalizedPLV_add_phase {S : Fin nu → Type*} [∀ j, Fintype (S j)]
    (φ : (i : Fin nc) → (j : Fin nu) → S j → ℝ) (θ : ℝ) :
    generalizedPLV (phaseCouplingMatrix (fun i j s ↦ θ + φ i j s)) =
      generalizedPLV (phaseCouplingMatrix φ) := by
  have h : phaseCouplingMatrix (fun i j s ↦ θ + φ i j s) =
      Complex.exp (Complex.I * (θ : ℂ)) • phaseCouplingMatrix φ := by
    ext i j
    change (∑ s, Complex.exp (Complex.I * ((θ + φ i j s : ℝ) : ℂ))) / _ = _
    simp only [Complex.ofReal_add, mul_add, Complex.exp_add, ← Finset.mul_sum,
      Matrix.smul_apply, smul_eq_mul, phaseCouplingMatrix, phaseLockingCoefficient, mul_div_assoc]
  rw [h, generalizedPLV_phaseShift _ _ (Complex.norm_exp_I_mul_ofReal _)]

/-- Rotating both the LFP and spike patterns of a finite coupling mode by the same unit
complex scalar leaves their conjugate outer product unchanged, for any common strength `d`.

Sources: Safavi et al. (2023), Eq. (20).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem couplingMode_phaseRotation (d : ℝ) (u : Fin nc → ℂ) (v : Fin nu → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    d • Matrix.vecMulVec (z • u) (star (z • v)) = d • Matrix.vecMulVec u (star v) := by
  have h : z * star z = 1 := by simpa [hz] using Complex.mul_conj' z
  congr 1
  ext i j
  change z * u i * star (z * v j) = u i * star (v j)
  rw [star_mul]
  linear_combination (u i * star (v j)) * h

/-- For a finite complex coupling matrix with a positive number of units, choose as the
spike pattern the first unit eigenvector of `Cᴴ C` in a descending orthonormal eigenbasis.
It need not be a unique choice when the top singular value is repeated.

Sources: Safavi et al. (2023), Eq. (18).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def spikeVector [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ) :
    EuclideanSpace ℂ (Fin nu) :=
  C.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin 0

/-- For a finite matrix with a positive number of units, the LFP pattern is `C v / d₁`,
where `v` is the chosen leading spike vector and `d₁` is gPLV. At zero coupling this
formula returns zero rather than choosing a null-space singular vector.

Sources: Safavi et al. (2023), Eq. (18).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def lfpVector [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ) :
    EuclideanSpace ℂ (Fin nc) := (generalizedPLV C)⁻¹ • C.toEuclideanLin (spikeVector C)

/-- For a finite coupling matrix with a positive number of units and strictly positive gPLV,
the chosen spike and LFP patterns have unit Euclidean norm and satisfy `C v = d₁ u` and
`Cᴴ u = d₁ v`. No simplicity of the largest singular value is required.

Sources: Safavi et al. (2023), Eqs. (18)–(19).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem leadingMode_spec [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ)
    (hd : 0 < generalizedPLV C) :
    ‖spikeVector C‖ = 1 ∧ ‖lfpVector C‖ = 1 ∧
      C.toEuclideanLin (spikeVector C) = generalizedPLV C • lfpVector C ∧
      C.toEuclideanLin.adjoint (lfpVector C) = generalizedPLV C • spikeVector C := by
  let T := C.toEuclideanLin
  let v := spikeVector C
  let d := generalizedPLV C
  have hv : ‖v‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have he := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin
    (0 : Fin nu)
  rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin (0 : Fin nu)] at he
  have he' : T.adjoint (T v) = ((d ^ 2 : ℝ) : ℂ) • v := he
  have hn : ‖T v‖ = d := by
    have hi := T.adjoint_inner_right v (T v)
    rw [he', inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at hi
    change (↑(d ^ 2) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 = ((‖T v‖ : ℝ) : ℂ) ^ 2 at hi
    have hs : d ^ 2 * (1 : ℝ) ^ 2 = ‖T v‖ ^ 2 := by exact_mod_cast hi
    nlinarith [norm_nonneg (T v), show 0 < d from hd]
  change ‖v‖ = 1 ∧ ‖d⁻¹ • T v‖ = 1 ∧ T v = d • d⁻¹ • T v ∧
    T.adjoint (d⁻¹ • T v) = d • v
  have hd0 : d ≠ 0 := hd.ne'
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le), hn, inv_mul_cancel₀ hd0]
  · rw [smul_smul, mul_inv_cancel₀ hd0, one_smul]
  · change T.adjoint (((d⁻¹ : ℝ) : ℂ) • T v) = (d : ℂ) • v
    rw [map_smul, he', smul_smul, ← Complex.ofReal_mul, sq, inv_mul_cancel_left₀ hd0]

open scoped Matrix.Norms.Frobenius in
/-- With a positive unit count and positive gPLV, the leading coupling mode
`d₁ u₁ v₁ᴴ` has rank at most one and attains the least Frobenius error among all complex
matrices of rank at most one. A tied leading singular value need not give a unique mode.

Sources: Safavi et al. (2023), Eqs. (18)–(19), “Low rank decomposition”.
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem leadingMode_bestRankOne [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ)
    (hd : 0 < generalizedPLV C) :
    let P := Matrix.vecMulVec (⇑(generalizedPLV C • lfpVector C)) (star (⇑(spikeVector C)))
    P.rank ≤ 1 ∧ ∀ B : Matrix (Fin nc) (Fin nu) ℂ, B.rank ≤ 1 → ‖C - P‖ ≤ ‖C - B‖ := by
  obtain ⟨hv, hu, hCv, -⟩ := leadingMode_spec C hd
  have hmax : ‖C.toEuclideanLin (spikeVector C)‖ = ‖C.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hCv, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hu, mul_one, generalizedPLV_eq_opNorm]
  simpa only [← hCv] using Matrix.bestRankOne_frobenius_of_norm_eq_opNorm C (spikeVector C) hv hmax

/-- For a finite coupling matrix with at least one unit, the complex gPLV is the raw gPLV
multiplied by `exp(-i Φ)`, where `Φ` is the argument of the sum of LFP-vector entries minus
the argument of the sum of spike-vector entries. `arg 0 = 0` totalizes a vanishing sum;
such a sum carries no defined physical phase. When the largest singular value is repeated,
the phase can depend on the chosen leading singular vector: for `diag(1, -1)` the two
coordinate choices give complex gPLVs `1` and `-1`. Only the modulus is choice-independent.

Sources: Safavi et al. (2023), Eqs. (21)–(25) and the paragraph following Eq. (25).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def complexGeneralizedPLV [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ) : ℂ :=
  (generalizedPLV C : ℂ) * Complex.exp (Complex.I *
    ((Complex.arg (∑ j, spikeVector C j) - Complex.arg (∑ i, lfpVector C i) : ℝ) : ℂ))

/-- For any finite coupling matrix with a positive number of units, the modulus of its
complex gPLV is its raw gPLV, including at zero coupling or a zero vector sum.

Sources: Safavi et al. (2023), paragraph following Eq. (25).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem norm_complexGeneralizedPLV [NeZero nu] (C : Matrix (Fin nc) (Fin nu) ℂ) :
    ‖complexGeneralizedPLV C‖ = generalizedPLV C := by
  have h : 0 ≤ generalizedPLV C := C.toEuclideanLin.singularValues_nonneg 0
  rw [complexGeneralizedPLV, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_of_nonneg h]

/-- For effective channel rank `r` and positive unit count `n`, the Marchenko–Pastur upper
edge `(1 + √(r/n))²` applies to `d² / n`, not to the raw squared singular value `d²`.
Its statistical use assumes whitened LFP signals, the analytic-signal scaling and the
no-coupling null. At `n = 0` real division is zero and the expression is one, not a cutoff.

Sources: Safavi et al. (2023), Eqs. (29)–(33).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
noncomputable def detectionEdge (r n : ℕ) : ℝ := (1 + Real.sqrt ((r : ℝ) / n)) ^ 2

/-- At a positive unit count the strict gPLV cutoff `√(nu θ)` is equivalent to comparing
`d₁²/nu` with the edge `θ = (1 + √(r/nu))²`, where `r` is the effective LFP rank. This is
the algebraic threshold conversion, not an assertion of the null limit for arbitrary data.

Sources: Safavi et al. (2023), Eqs. (30)–(33).
<https://doi.org/10.1371/journal.pcbi.1010983>. -/
theorem detectionThreshold_lt_iff (C : Matrix (Fin nc) (Fin nu) ℂ) (r : ℕ) (hu : 0 < nu) :
    Real.sqrt ((nu : ℝ) * detectionEdge r nu) < generalizedPLV C ↔
      detectionEdge r nu < generalizedPLV C ^ 2 / nu := by
  have hn : (0 : ℝ) < nu := by exact_mod_cast hu
  have hd : 0 ≤ generalizedPLV C := C.toEuclideanLin.singularValues_nonneg 0
  have he : 0 ≤ (nu : ℝ) * detectionEdge r nu := mul_nonneg hn.le (sq_nonneg _)
  rw [lt_div_iff₀ hn, mul_comm (detectionEdge r nu)]
  constructor <;> intro h <;>
    nlinarith [Real.sq_sqrt he, Real.sqrt_nonneg ((nu : ℝ) * detectionEdge r nu)]

end SpikeFieldCoupling
