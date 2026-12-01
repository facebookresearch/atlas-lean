/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mean square distance to the integer lattice

Let `Y` be a real symmetric positive definite `g × g` matrix, `ψ_Y` the distance to the lattice
`ℤ^g` for the norm `‖x‖_Y = √(ᵗx Y x)` (`Matrix.PosDef.intLatticeDist`) and `μ(Y)` the
inhomogeneous minimum (`Matrix.PosDef.inhomogeneousMinimum`).

* `Matrix.PosDef.inhomogeneousMinimum_sq_div_three_le_integral`: for the Lebesgue measure and
  `F = [0, 1]^g`, `∫_F ψ_Y(x)² dx ≥ μ(Y)² / 3`.

The proof integrates the parallelogram inequality
`2 ψ_Y(x)² + 2 ψ_Y(x - y)² ≥ ψ_Y(y)² + ψ_Y(2x - y)²` over `F`; the three integrals of the
`ℤ^g`-periodic function `ψ_Y²` that appear agree, because `x ↦ 2x - y` and `x ↦ x - y` induce
measure preserving maps of the torus `(ℝ / ℤ)^g`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, Lemme 2.2 and
its proof, p. 3.
-/

public section

open Matrix MeasureTheory

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

-- The representative in `[0, 1)^g` of a point of the torus `(ℝ / ℤ)^g`.
private noncomputable def torusRep (t : Fin g → AddCircle (1 : ℝ)) : Fin g → ℝ :=
  fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (t i) : ℝ)

private theorem measurable_torusRep : Measurable (torusRep (g := g)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun t : Fin g → AddCircle (1 : ℝ) ↦
    ((AddCircle.measurableEquivIco (1 : ℝ) 0 (t i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

private theorem torusRep_coe (x : Fin g → ℝ) :
    torusRep (fun i ↦ (x i : AddCircle (1 : ℝ))) = x - Int.cast ∘ fun i ↦ ⌊x i⌋ := by
  ext i
  simp only [torusRep, Pi.sub_apply, Function.comp_apply]
  rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]

private theorem coe_torusRep_apply (t : Fin g → AddCircle (1 : ℝ)) (i : Fin g) :
    ((torusRep t i : ℝ) : AddCircle (1 : ℝ)) = t i :=
  (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (t i)

-- The quotient map `[0, 1]^g → (ℝ / ℤ)^g` is measure preserving.
private theorem measurePreserving_coe :
    MeasurePreserving (fun (x : Fin g → ℝ) i ↦ (x i : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Icc (0 : Fin g → ℝ) 1)) volume := by
  have hset : (volume : Measure (Fin g → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)) := by
    rw [volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc,
      Measure.restrict_pi_pi]
    simp
  rw [hset, volume_pi]
  exact measurePreserving_pi _ _ fun _ ↦ AddCircle.measurePreserving_mk 1 0

-- A `ℤ^g`-periodic measurable function has the same integral over `[0, 1]^g` as over the torus.
private theorem setIntegral_eq_integral_torus {f : (Fin g → ℝ) → ℝ} (hf : Measurable f)
    (hper : ∀ (x : Fin g → ℝ) (k : Fin g → ℤ), f (x - Int.cast ∘ k) = f x) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f x =
      ∫ t, f (torusRep t) ∂(volume : Measure (Fin g → AddCircle (1 : ℝ))) := by
  have h := measurePreserving_coe (g := g)
  have hφ : Measurable fun t : Fin g → AddCircle (1 : ℝ) ↦ f (torusRep t) :=
    hf.comp measurable_torusRep
  symm
  calc ∫ t : Fin g → AddCircle (1 : ℝ), f (torusRep t)
      = ∫ t, f (torusRep t) ∂(Measure.map (fun (x : Fin g → ℝ) i ↦ (x i : AddCircle (1 : ℝ)))
          (volume.restrict (Set.Icc (0 : Fin g → ℝ) 1))) := by rw [h.map_eq]
    _ = ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f (torusRep fun i ↦ (x i : AddCircle (1 : ℝ))) :=
        integral_map h.measurable.aemeasurable hφ.aestronglyMeasurable
    _ = ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f x := by
        simp only [torusRep_coe, hper]

-- For `a ∈ ℕ` with `t ↦ a • t` measure preserving on `ℝ / ℤ`, the integral of a `ℤ^g`-periodic
-- function over `[0, 1]^g` is invariant under `x ↦ a • x - c`.
private theorem setIntegral_comp_nsmul_sub {f : (Fin g → ℝ) → ℝ} (hf : Measurable f)
    (hper : ∀ (x : Fin g → ℝ) (k : Fin g → ℤ), f (x - Int.cast ∘ k) = f x) (a : ℕ)
    (ha : MeasurePreserving (fun t : AddCircle (1 : ℝ) ↦ a • t) volume volume)
    (c : Fin g → ℝ) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f (a • x - c) = ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f x := by
  have hperc : ∀ (x : Fin g → ℝ) (k : Fin g → ℤ), (f ∘ fun x ↦ a • x - c) (x - Int.cast ∘ k) =
      (f ∘ fun x ↦ a • x - c) x := by
    intro x k
    have : a • (x - Int.cast ∘ k) - c = a • x - c - Int.cast ∘ (a • k) := by
      ext i
      simp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      ring
    simp only [Function.comp_apply, this, hper]
  have hmeas : Measurable (f ∘ fun x ↦ a • x - c) :=
    hf.comp ((measurable_id.const_smul a).sub_const c)
  have hM : MeasurePreserving (fun (t : Fin g → AddCircle (1 : ℝ)) i ↦ a • t i - (c i : _))
      volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ fun i ↦
      (measurePreserving_sub_right volume ((c i : AddCircle (1 : ℝ)))).comp ha
  have hφ : Measurable fun t : Fin g → AddCircle (1 : ℝ) ↦ f (torusRep t) :=
    hf.comp measurable_torusRep
  have hfrep : ∀ u : Fin g → ℝ, f (torusRep fun i ↦ (u i : AddCircle (1 : ℝ))) = f u := by
    intro u
    rw [torusRep_coe, hper]
  have key : ∀ t : Fin g → AddCircle (1 : ℝ), (f ∘ fun x ↦ a • x - c) (torusRep t) =
      f (torusRep fun i ↦ a • t i - (c i : AddCircle (1 : ℝ))) := by
    intro t
    rw [Function.comp_apply, ← hfrep (a • torusRep t - c)]
    congr 2
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, AddCircle.coe_sub, AddCircle.coe_nsmul,
      coe_torusRep_apply]
  rw [show (fun x ↦ f (a • x - c)) = f ∘ fun x ↦ a • x - c from rfl,
    setIntegral_eq_integral_torus hmeas hperc, setIntegral_eq_integral_torus hf hper]
  simp_rw [key]
  calc ∫ t : Fin g → AddCircle (1 : ℝ), f (torusRep fun i ↦ a • t i - (c i : AddCircle (1 : ℝ)))
      = ∫ t, f (torusRep t) ∂(Measure.map
          (fun (t : Fin g → AddCircle (1 : ℝ)) i ↦ a • t i - (c i : AddCircle (1 : ℝ))) volume) :=
        (integral_map hM.measurable.aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ t, f (torusRep t) ∂volume := by rw [hM.map_eq]

-- The distance to the integer lattice is measurable: a countable infimum of continuous functions.
private theorem measurable_intLatticeDist (hY : Y.PosDef) : Measurable hY.intLatticeDist :=
  Measurable.iInf fun m ↦ (by fun_prop : Continuous fun x : Fin g → ℝ ↦
    √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))).measurable

-- The distance to the integer lattice is `ℤ^g`-periodic.
private theorem intLatticeDist_sub_intCast (hY : Y.PosDef) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    hY.intLatticeDist (x - Int.cast ∘ k) = hY.intLatticeDist x := by
  refine le_antisymm (hY.le_intLatticeDist fun m ↦ ?_) (hY.le_intLatticeDist fun m ↦ ?_)
  · have e : x - Int.cast ∘ k - Int.cast ∘ (m - k) = x - Int.cast ∘ m := by
      ext i; simp
    have h := hY.intLatticeDist_le (x - Int.cast ∘ k) (m - k)
    rwa [e] at h
  · have e : x - Int.cast ∘ (m + k) = x - Int.cast ∘ k - Int.cast ∘ m := by
      ext i; simp; ring
    have h := hY.intLatticeDist_le x (m + k)
    rwa [e] at h

private theorem quad_nonneg (hY : Y.PosDef) (z : Fin g → ℝ) : 0 ≤ z ⬝ᵥ Y *ᵥ z := by
  simpa using hY.posSemidef.dotProduct_mulVec_nonneg z

-- `ψ_Y(z)² ≤ ‖z - m‖_Y²` for every `m ∈ ℤ^g`.
private theorem sq_intLatticeDist_le (hY : Y.PosDef) (z : Fin g → ℝ) (m : Fin g → ℤ) :
    hY.intLatticeDist z ^ 2 ≤ (z - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (z - Int.cast ∘ m) := by
  calc hY.intLatticeDist z ^ 2 ≤ √((z - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (z - Int.cast ∘ m)) ^ 2 :=
        pow_le_pow_left₀ (hY.intLatticeDist_nonneg z) (hY.intLatticeDist_le z m) 2
    _ = _ := Real.sq_sqrt (quad_nonneg hY _)

-- A lower bound for every `‖z - m‖_Y²` bounds `ψ_Y(z)²`.
private theorem le_sq_intLatticeDist (hY : Y.PosDef) {z : Fin g → ℝ} {c : ℝ}
    (h : ∀ m : Fin g → ℤ, c ≤ (z - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (z - Int.cast ∘ m)) :
    c ≤ hY.intLatticeDist z ^ 2 := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (sq_nonneg _)
  have hle : √c ≤ hY.intLatticeDist z := hY.le_intLatticeDist fun m ↦ Real.sqrt_le_sqrt (h m)
  calc c = √c ^ 2 := (Real.sq_sqrt hc.le).symm
    _ ≤ hY.intLatticeDist z ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg c) hle 2

-- The parallelogram identity for the quadratic form of the symmetric matrix `Y`.
private theorem parallelogram (hY : Y.PosDef) (a b : Fin g → ℝ) :
    (a + b) ⬝ᵥ Y *ᵥ (a + b) + (a - b) ⬝ᵥ Y *ᵥ (a - b) =
      2 * (a ⬝ᵥ Y *ᵥ a) + 2 * (b ⬝ᵥ Y *ᵥ b) := by
  have hT : Yᵀ = Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq
  have hsymm : b ⬝ᵥ Y *ᵥ a = a ⬝ᵥ Y *ᵥ b := by
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hT]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, sub_dotProduct, dotProduct_sub,
    mulVec_sub, hsymm]
  ring

-- Autissier's pointwise inequality `ψ(y)² + ψ(2x - y)² ≤ 2 ψ(x)² + 2 ψ(x - y)²`.
private theorem parallelogram_le (hY : Y.PosDef) (x y : Fin g → ℝ) :
    hY.intLatticeDist y ^ 2 + hY.intLatticeDist ((2 : ℕ) • x - y) ^ 2 ≤
      2 * hY.intLatticeDist x ^ 2 + 2 * hY.intLatticeDist (x - y) ^ 2 := by
  set R := hY.intLatticeDist y ^ 2 + hY.intLatticeDist ((2 : ℕ) • x - y) ^ 2
  have hmn : ∀ m n : Fin g → ℤ, R ≤ 2 * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) +
      2 * ((x - y - Int.cast ∘ n) ⬝ᵥ Y *ᵥ (x - y - Int.cast ∘ n)) := by
    intro m n
    have h1 := hY.sq_intLatticeDist_le y (m - n)
    have h2 := hY.sq_intLatticeDist_le ((2 : ℕ) • x - y) (m + n)
    have e1 : y - Int.cast ∘ (m - n) = (x - Int.cast ∘ m) - (x - y - Int.cast ∘ n) := by
      ext i; simp; ring
    have e2 : (2 : ℕ) • x - y - Int.cast ∘ (m + n) =
        (x - Int.cast ∘ m) + (x - y - Int.cast ∘ n) := by
      ext i; simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have := parallelogram hY (x - Int.cast ∘ m) (x - y - Int.cast ∘ n)
    linarith
  have h3 : ∀ n : Fin g → ℤ,
      (R - 2 * ((x - y - Int.cast ∘ n) ⬝ᵥ Y *ᵥ (x - y - Int.cast ∘ n))) / 2 ≤
        hY.intLatticeDist x ^ 2 :=
    fun n ↦ hY.le_sq_intLatticeDist fun m ↦ by linarith [hmn m n]
  have h4 : (R - 2 * hY.intLatticeDist x ^ 2) / 2 ≤ hY.intLatticeDist (x - y) ^ 2 :=
    hY.le_sq_intLatticeDist fun n ↦ by linarith [h3 n]
  linarith

/-- **Mean square distance to the integer lattice.** Let `Y` be a real symmetric positive
definite `g × g` matrix, with the distance `ψ_Y` to `ℤ^g` (`Matrix.PosDef.intLatticeDist`) and
the inhomogeneous minimum `μ(Y)` (`Matrix.PosDef.inhomogeneousMinimum`). Let `ν` be the Lebesgue
measure on `ℝ^g` and `F = [0, 1]^g`. Then `∫_F ψ_Y(x)² dν(x) ≥ μ(Y)² / 3`.

For `x, y ∈ ℝ^g` and `m, n ∈ ℤ^g` the parallelogram identity gives
`2 ‖x - m‖_Y² + 2 ‖x - y - n‖_Y² = ‖y - m + n‖_Y² + ‖2x - y - m - n‖_Y²
≥ ψ_Y(y)² + ψ_Y(2x - y)²`, so `2 ψ_Y(x)² + 2 ψ_Y(x - y)² ≥ ψ_Y(y)² + ψ_Y(2x - y)²`. Integrate
over `F`: by the `ℤ^g`-periodicity of `ψ_Y`, the integrals of `ψ_Y(x - y)²` and of
`ψ_Y(2x - y)²` equal that of `ψ_Y(x)²`. Hence `3 ∫_F ψ_Y² ≥ ψ_Y(y)²` for every `y`, and so
`3 ∫_F ψ_Y² ≥ μ(Y)²`. The page states the case `g ≥ 1`; the inequality holds for every `g`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, Lemme 2.2 and
its proof, p. 3. -/
theorem inhomogeneousMinimum_sq_div_three_le_integral (hY : Y.PosDef) :
    hY.inhomogeneousMinimum ^ 2 / 3 ≤
      ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.intLatticeDist x ^ 2 := by
  set f : (Fin g → ℝ) → ℝ := fun x ↦ hY.intLatticeDist x ^ 2
  have hf : Measurable f := (measurable_intLatticeDist hY).pow_const 2
  have hper : ∀ (x : Fin g → ℝ) (k : Fin g → ℤ), f (x - Int.cast ∘ k) = f x := fun x k ↦ by
    simp only [f, intLatticeDist_sub_intCast hY]
  have hbound : ∀ x, ‖f x‖ ≤ ∑ i, ∑ j, |Y i j| := by
    intro x
    have h0 := hY.intLatticeDist_nonneg x
    have h1 := hY.intLatticeDist_le_sqrt x
    have hC : 0 ≤ ∑ i, ∑ j, |Y i j| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc f x ≤ √(∑ i, ∑ j, |Y i j|) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := Real.sq_sqrt hC
  have hvol : (volume : Measure (Fin g → ℝ)) (Set.Icc 0 1) = 1 := by
    simp [Real.volume_Icc_pi]
  have : IsFiniteMeasure ((volume : Measure (Fin g → ℝ)).restrict (Set.Icc 0 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [hvol])
  have hint : ∀ u : (Fin g → ℝ) → (Fin g → ℝ), Measurable u →
      Integrable (fun x ↦ f (u x)) ((volume : Measure (Fin g → ℝ)).restrict (Set.Icc 0 1)) :=
    fun u hu ↦ Integrable.of_bound (hf.comp hu).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x ↦ hbound (u x))
  set I := ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f x with hI
  have hy : ∀ y, f y ≤ 3 * I := by
    intro y
    have h2 : ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f ((2 : ℕ) • x - y) = I :=
      setIntegral_comp_nsmul_sub hf hper 2
        (AddCircle.ergodic_nsmul (by norm_num)).toMeasurePreserving y
    have hid : MeasurePreserving (fun t : AddCircle (1 : ℝ) ↦ (1 : ℕ) • t) volume volume := by
      convert MeasurePreserving.id (volume : Measure (AddCircle (1 : ℝ))) using 1
      funext t
      simp
    have h1 : ∫ x in Set.Icc (0 : Fin g → ℝ) 1, f ((1 : ℕ) • x - y) = I :=
      setIntegral_comp_nsmul_sub hf hper 1 hid y
    simp only [one_nsmul] at h1
    have hm2 : Measurable fun x : Fin g → ℝ ↦ (2 : ℕ) • x - y := by fun_prop
    have hm1 : Measurable fun x : Fin g → ℝ ↦ x - y := by fun_prop
    have hmono := integral_mono ((integrable_const (f y)).add (hint _ hm2))
      (((hint _ measurable_id).const_mul 2).add ((hint _ hm1).const_mul 2))
      (fun x ↦ parallelogram_le hY x y)
    simp only [Pi.add_apply, id] at hmono
    have hint1 : Integrable (fun x ↦ 2 * f x)
        ((volume : Measure (Fin g → ℝ)).restrict (Set.Icc 0 1)) :=
      (hint _ measurable_id).const_mul 2
    rw [integral_add (integrable_const (f y)) (hint _ hm2),
      integral_add hint1 ((hint _ hm1).const_mul 2),
      integral_const_mul, integral_const_mul, integral_const] at hmono
    simp only [Measure.real, Measure.restrict_apply_univ, hvol, ENNReal.toReal_one, one_smul,
      ← hI] at hmono
    rw [h2, h1] at hmono
    linarith
  have hI0 : 0 ≤ I := by nlinarith [hy 0, sq_nonneg (hY.intLatticeDist 0)]
  have hμ : hY.inhomogeneousMinimum ≤ √(3 * I) :=
    hY.inhomogeneousMinimum_le fun y ↦
      (Real.le_sqrt (hY.intLatticeDist_nonneg y) (by positivity)).mpr (hy y)
  have hμ2 : hY.inhomogeneousMinimum ^ 2 ≤ 3 * I := by
    calc hY.inhomogeneousMinimum ^ 2 ≤ √(3 * I) ^ 2 :=
          pow_le_pow_left₀ hY.inhomogeneousMinimum_nonneg hμ 2
      _ = 3 * I := Real.sq_sqrt (by positivity)
  linarith

end PosDef

end Matrix
