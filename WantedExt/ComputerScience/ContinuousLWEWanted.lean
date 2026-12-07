/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Continuous learning with errors

The computational statement uses exact real arithmetic with independent standard Gaussian
draws and square roots as unit-cost primitives. Its circuits explicitly perform Gram--Schmidt
and matrix multiplication; their gate counts include sampling the rotation, not an assigned
running-time field. This is the ideal continuous model underlying the exact distributional
reduction; finite-precision bit complexity requires a discretization specification.
The Gaussian Gram--Schmidt construction and its cubic arithmetic cost are discussed in
F. Mezzadri, *How to generate random matrices from the classical compact groups*,
Notices of the AMS 54 (2007), 592--604, https://arxiv.org/abs/math-ph/0609050, §§4--7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ContinuousLWE

/-- The Euclidean space of points and secrets. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Labels are represented in the ambient real line, with laws supported on `[0,1)`. -/
abbrev Sample (n : ℕ) := Point n × ℝ

/-- A collection of samples sharing one secret. -/
abbrev Samples (n m : ℕ) := Fin m → Sample n

/-- Gaussian weight of width `s`, for both scalar and Euclidean arguments. -/
noncomputable def rho {E : Type*} [NormedAddCommGroup E] (s : ℝ) (x : E) : ℝ :=
  Real.exp (-Real.pi * (‖x‖ / s) ^ 2)

/-- Centered Gaussian with covariance `I / (2π)`. -/
noncomputable def pointLaw (n : ℕ) : Measure (Point n) :=
  multivariateGaussian 0 ((1 / (2 * Real.pi)) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Independent scalar error of width `β`, whose variance is `β² / (2π)`. -/
noncomputable def noiseLaw (β : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (β ^ 2 / (2 * Real.pi)))

/-- The concrete CLWE sampling transformation, with reduction modulo one. -/
noncomputable def labelSample (n : ℕ) (w : Point n) (γ : ℝ)
    (p : Point n × ℝ) : Sample n :=
  (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))

/-- The sampling map is measurable, so its pushforward is a probability law. -/
theorem measurable_labelSample (n : ℕ) (w : Point n) (γ : ℝ) :
    Measurable (labelSample n w γ) := by
  unfold labelSample
  fun_prop

/-- Modulo-one labels lie in the chosen half-open fundamental domain. -/
theorem labelSample_mem (n : ℕ) (w : Point n) (γ : ℝ) (p : Point n × ℝ) :
    (labelSample n w γ p).2 ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- CLWE is the pushforward of the independent point and error laws. -/
noncomputable def clweLaw (n : ℕ) (w : Point n) (β γ : ℝ) : Measure (Sample n) :=
  ((pointLaw n).prod (noiseLaw β)).map (labelSample n w γ)

/-- Normalized wrapped-Gaussian density relative to the restricted label interval. -/
noncomputable def clweDensity (n : ℕ) (w : Point n) (β γ : ℝ)
    (p : Sample n) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / β) * ENNReal.ofReal (rho 1 p.1) *
    ∑' k : ℤ, ENNReal.ofReal (rho β (p.2 + (k : ℝ) - γ * ⟪p.1, w⟫))

/-- Independent samples conditional on a fixed secret. -/
noncomputable def fixedLaw (n m : ℕ) (w : Point n) (β γ : ℝ) :
    Measure (Samples n m) :=
  Measure.pi fun _ : Fin m => clweLaw n w β γ

/-- Uniform probability on the unit sphere, viewed as a law on the ambient Euclidean space. -/
noncomputable def secretLaw (n : ℕ) : Measure (Point n) :=
  let σ := (volume : Measure (Point n)).toSphere
  ((σ Set.univ)⁻¹ • σ).map (fun w : Metric.sphere (0 : Point n) 1 => (w : Point n))

/-- Draw one secret, then independently draw all samples conditional on that secret. -/
noncomputable def averageLaw (n m : ℕ) (β γ : ℝ) : Measure (Samples n m) :=
  (secretLaw n).bind fun w => fixedLaw n m w β γ

/-- The null experiment has independent Gaussian points and independent uniform labels. -/
noncomputable def nullLaw (n m : ℕ) : Measure (Samples n m) :=
  Measure.pi fun _ : Fin m =>
    (pointLaw n).prod ((volume : Measure ℝ).restrict (Set.Ico 0 1))

/-- The two laws to distinguish in average-case decision CLWE. -/
noncomputable def decisionCLWE (n m : ℕ) (β γ : ℝ) :
    Measure (Samples n m) × Measure (Samples n m) :=
  (averageLaw n m β γ, nullLaw n m)

/-- One gate of a straight-line real arithmetic circuit; operands name earlier registers. -/
inductive Gate where
  | zero
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | sqrt (i : ℕ)

/-- Evaluate one arithmetic gate. Division is total, including on the null singular-seed set. -/
noncomputable def Gate.eval (r : List ℝ) : Gate → ℝ
  | .zero => 0
  | .add i j => r.getD i 0 + r.getD j 0
  | .sub i j => r.getD i 0 - r.getD j 0
  | .mul i j => r.getD i 0 * r.getD j 0
  | .div i j => r.getD i 0 / r.getD j 0
  | .sqrt i => Real.sqrt (r.getD i 0)

/-- Circuit gates and output-register indices. -/
structure Circuit where
  gates : List Gate
  outputs : List ℕ

/-- Each gate executes once; registers consist of inputs followed by gate results. -/
noncomputable def Circuit.eval (c : Circuit) (x : List ℝ) : List ℝ :=
  let r := c.gates.foldl (fun r g => r ++ [g.eval r]) x
  c.outputs.map fun i => r.getD i 0

/-- Emit a gate and return its register number. -/
def emit (inputs : ℕ) (g : Gate) : StateM (List Gate) ℕ := do
  let gates ← get
  set (gates ++ [g])
  return inputs + gates.length

/-- Compile a dot product as multiplications followed by additions. -/
def dot (inputs : ℕ) (x y : List ℕ) : StateM (List Gate) ℕ := do
  let mut s ← emit inputs .zero
  for (i, j) in x.zip y do
    let t ← emit inputs (.mul i j)
    s ← emit inputs (.add s t)
  return s

/-- Compile modified Gram--Schmidt on the `n` columns occupying the first `n²` registers. -/
def gramSchmidt (n inputs : ℕ) : StateM (List Gate) (List (List ℕ)) := do
  let mut columns := []
  for j in List.range n do
    let mut v := (List.range n).map fun i => j * n + i
    for q in columns do
      let d ← dot inputs q v
      v ← (v.zip q).mapM fun (i, k) => do
        let t ← emit inputs (.mul d k)
        emit inputs (.sub i t)
    let d ← dot inputs v v
    let s ← emit inputs (.sqrt d)
    let q ← v.mapM fun i => emit inputs (.div i s)
    columns := columns ++ [q]
  return columns

/-- A uniform orthogonal-matrix sampler compiled from independent Gaussian entries. -/
def rotationCircuit (n : ℕ) : Circuit :=
  let (q, gates) := (gramSchmidt n (n * n)).run []
  ⟨gates, (List.range n).flatMap fun i =>
    (List.range n).map fun j => (q.getD j []).getD i 0⟩

/-- Compile one sampled rotation followed by its application to every input point. -/
def reductionCircuit (n m : ℕ) : Circuit :=
  let build : StateM (List Gate) (List ℕ) := do
    let inputs := n * n + m * (n + 1)
    let q ← gramSchmidt n inputs
    let mut out := []
    for t in List.range m do
      let y := (List.range n).map fun j => n * n + t * (n + 1) + j
      for i in List.range n do
        let row := (List.range n).map fun j => (q.getD j []).getD i 0
        let z ← dot inputs row y
        out := out ++ [z]
      out := out ++ [n * n + t * (n + 1) + n]
    return out
  let (out, gates) := build.run []
  ⟨gates, out⟩

/-- The `n²` independent standard Gaussian draws used to sample one rotation. -/
noncomputable def seedLaw (n : ℕ) : Measure (Fin (n * n) → ℝ) :=
  Measure.pi fun _ : Fin (n * n) => gaussianReal 0 1

/-- The matrix computed by the rotation circuit, in row-major output order. -/
noncomputable def rotationMatrix (n : ℕ) (a : Fin (n * n) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((rotationCircuit n).eval (List.ofFn a)).getD (i.val * n + j.val) 0

/-- The actual sampled rotation law. -/
noncomputable def rotationLaw (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (seedLaw n).map (rotationMatrix n)

/-- Apply the same matrix to every point, leaving every label intact. -/
noncomputable def rotateSamples (n m : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (s : Samples n m) : Samples n m :=
  fun i => (Matrix.toEuclideanCLM (𝕜 := ℝ) R (s i).1, (s i).2)

/-- Execute the compiled reduction on a Gaussian seed and a sample collection. -/
noncomputable def runReduction (n m : ℕ) (a : Fin (n * n) → ℝ)
    (s : Samples n m) : Samples n m :=
  let x := List.ofFn a ++ (List.ofFn fun i : Fin m =>
    List.ofFn (fun j : Fin n => (s i).1 j) ++ [(s i).2]).flatten
  let out := (reductionCircuit n m).eval x
  fun i => (WithLp.toLp 2 (fun j : Fin n => out.getD (i.val * (n + 1) + j.val) 0),
    out.getD (i.val * (n + 1) + n) 0)

/-- Randomize a whole collection using one independent rotation. -/
noncomputable def randomizeLaw (n m : ℕ) (μ : Measure (Samples n m)) :
    Measure (Samples n m) :=
  ((rotationLaw n).prod μ).map fun p => rotateSamples n m p.1 p.2

/-- **Continuous learning with errors and its random-rotation reduction.** For positive dimension
and positive widths, the independent Gaussian sampling law has the normalized wrapped density
on `ℝⁿ × [0,1)`. Decision CLWE uses one uniform unit secret across conditionally independent
samples. A single uniformly sampled orthogonal matrix sends every fixed-secret experiment to
this average-case experiment and preserves the null experiment.

The exact-real computational refinement counts gates of the explicitly compiled Gaussian
Gram--Schmidt sampler and shared matrix multiplication. The bound is uniform in dimension and
sample count. Orthogonal matrices include reflections, so dimension one is included. Positive
dimension makes the uniform sphere law nonempty. Singular Gaussian matrices have probability
zero; the circuits are total there without claiming orthogonality there.

Sources: J. Bruna, O. Regev, M. J. Song, Y. Tang, *Continuous LWE*, STOC 2021,
https://arxiv.org/abs/2005.09595v2, §2.3, Definitions 2.18 and 2.20, Claim 2.22;
A. Gupte, N. Vafa, V. Vaikuntanathan, *Continuous LWE is as Hard as LWE & Applications to
Learning Gaussian Mixtures*, FOCS 2022, https://arxiv.org/abs/2204.02550v3, §3, Definition 6
and Lemma 19 (whose proof writes the shared-rotation inner-product identity explicitly). -/
theorem_wanted continuousLWE :
    ∀ (n : ℕ), 0 < n →
      IsProbabilityMeasure (secretLaw n) ∧
      IsProbabilityMeasure (rotationLaw n) ∧
      Measurable (rotationMatrix n) ∧
      (∀ᵐ R ∂rotationLaw n, R ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        (rotationLaw n).map (fun R => (Q : Matrix (Fin n) (Fin n) ℝ) * R) = rotationLaw n) ∧
      (∀ w : Point n, ‖w‖ = 1 →
        (rotationLaw n).map (fun R => Matrix.toEuclideanCLM (𝕜 := ℝ) R w) = secretLaw n) ∧
      (∀ (β γ : ℝ), 0 < β → 0 < γ →
        noiseLaw β = (volume : Measure ℝ).withDensity
          (fun e => ENNReal.ofReal (rho β e / β)) ∧
        pointLaw n = (volume : Measure (Point n)).withDensity
          (fun y => ENNReal.ofReal (rho 1 y)) ∧
        ∀ w : Point n, ‖w‖ = 1 →
          clweLaw n w β γ =
            ((volume : Measure (Point n)).prod
              ((volume : Measure ℝ).restrict (Set.Ico 0 1))).withDensity
                (clweDensity n w β γ) ∧
          ∀ m : ℕ,
            Measurable (fun u : Point n => fixedLaw n m u β γ) ∧
            IsProbabilityMeasure (averageLaw n m β γ) ∧
            IsProbabilityMeasure (nullLaw n m) ∧
            randomizeLaw n m (fixedLaw n m w β γ) = (decisionCLWE n m β γ).1 ∧
            randomizeLaw n m (nullLaw n m) = (decisionCLWE n m β γ).2) ∧
      (∀ (m : ℕ) (a : Fin (n * n) → ℝ) (s : Samples n m),
        runReduction n m a s = rotateSamples n m (rotationMatrix n a) s) ∧
      (∀ m : ℕ, n * n + (rotationCircuit n).gates.length +
        (reductionCircuit n m).gates.length + (reductionCircuit n m).outputs.length ≤
          10 * (n + m + 1) ^ 3)

end ContinuousLWE

end
