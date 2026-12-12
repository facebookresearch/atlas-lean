/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Domains.Biology.CancerGenomics.DriftDivisionThreshold

/-!
# The VBQTL joint expression model

The joint law of the latent variables and the observed expression of the VBQTL model of genetic,
known-factor and hidden-factor effects on gene expression, built from its independent prior blocks
and its conditional laws, with its reverse-KL variational objective
(`WantedExt.Biology.VBQTLJointModelWanted.vbqtl_joint_model`).

## References

* O. Stegle, L. Parts, R. Durbin and J. Winn, *A Bayesian framework to account for complex
  non-genetic factors in gene expression levels greatly increases power in eQTL studies*, PLoS
  Computational Biology 6 (2010), e1000770, Methods.
-/

@[expose] public section

namespace WantedExt.Biology.VBQTLJointModelWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- Gene-by-individual expression arrays. -/
abbrev Expression (G J : ℕ) := Fin G × Fin J → ℝ

/-- Gene, known-factor and hidden-factor precisions, in that order. -/
abbrev Precisions (G C K : ℕ) :=
  (Fin G → ℝ) × (Fin C → ℝ) × (Fin K → ℝ)

/-- Association indicators and genetic effects, indexed by SNP and gene. -/
abbrev Genetics (G N : ℕ) :=
  (Fin N × Fin G → Bool) × (Fin N × Fin G → ℝ)

/-- Known-factor weights and hidden-factor loadings. -/
abbrev Loadings (G C K : ℕ) :=
  (Fin G × Fin C → ℝ) × (Fin G × Fin K → ℝ)

/-- Independent prior blocks: precisions, genetics and hidden-factor values. -/
abbrev Roots (G J N C K : ℕ) :=
  Precisions G C K × Genetics G N × (Fin K × Fin J → ℝ)

/-- Latent variables, including the three noisy expression components. -/
abbrev Latent (G J N C K : ℕ) :=
  Roots G J N C K × (Loadings G C K × (Fin 3 → Expression G J))

/-- Complete latent and observed state. All coordinates have their product Borel spaces. -/
abbrev State (G J N C K : ℕ) := Latent G J N C K × Expression G J

instance instStandardBorelSpaceLatent (G J N C K : ℕ) : StandardBorelSpace (Latent G J N C K) := by
  have : StandardBorelSpace (Precisions G C K) := inferInstance
  have : StandardBorelSpace (Genetics G N) := inferInstance
  have : StandardBorelSpace (Loadings G C K) := inferInstance
  have : StandardBorelSpace (Roots G J N C K) := inferInstance
  infer_instance

/-- Gaussian law with precision `t`; nonpositive inputs are totalized to zero variance. -/
noncomputable def precisionNormal (m t : ℝ) : Measure ℝ :=
  gaussianReal m (Real.toNNReal t⁻¹)

/-- Independent Gamma, Bernoulli and standard-normal prior blocks. Gamma parameters
are shape and rate; `true` has association probability `pAss`. -/
noncomputable def rootLaw (G J N C K : ℕ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval) : Measure (Roots G J N C K) :=
  ((Measure.pi fun _ : Fin G => gammaMeasure aτ bτ).prod
    ((Measure.pi fun _ : Fin C => gammaMeasure aα bα).prod
      (Measure.pi fun _ : Fin K => gammaMeasure aβ bβ))).prod
    (((Measure.pi fun _ : Fin N × Fin G => bernoulliMeasure true false pAss).prod
      (Measure.pi fun _ : Fin N × Fin G => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin K × Fin J => gaussianReal 0 1))

/-- Conditional law of the loadings given the prior blocks: independent centred Gaussians (via
`precisionNormal`), the weight of each gene on known factor `c` with the `c`-th known-factor
precision, and the loading of each gene on hidden factor `k` with the `k`-th hidden-factor
precision. -/
noncomputable def loadingLaw (G J N C K : ℕ) (r : Roots G J N C K) :
    Measure (Loadings G C K) :=
  (Measure.pi fun gc : Fin G × Fin C => precisionNormal 0 (r.1.2.1 gc.2)).prod
    (Measure.pi fun gk : Fin G × Fin K => precisionNormal 0 (r.1.2.2 gk.2))

/-- Linear predictors at gene `g` and individual `j`, for genotypes `s` (SNP × individual) and known
covariates `f` (factor × individual): for `i = 0` the genetic term
`∑ n, 1[association n g] * effect n g * s (n, j)`, for `i = 1` the known-factor term
`∑ c, weight g c * f (c, j)`, and for `i = 2` the hidden-factor term `∑ k, loading g k * x k j`,
where `x` are the hidden-factor values. -/
noncomputable def predictor (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (r : Roots G J N C K) (l : Loadings G C K) (i : Fin 3) (gj : Fin G × Fin J) : ℝ :=
  if i = 0 then
    ∑ n : Fin N, (if r.2.1.1 (n, gj.1) then 1 else 0) *
      r.2.1.2 (n, gj.1) * s (n, gj.2)
  else if i = 1 then
    ∑ c : Fin C, l.1 (gj.1, c) * f (c, gj.2)
  else
    ∑ k : Fin K, l.2 (gj.1, k) * r.2.2 (k, gj.2)

/-- Conditional law of the three component arrays given genotypes `s`, covariates `f`, the prior
blocks and the loadings: all entries independent; entry `(g, j)` of component `i` is Gaussian (via
`precisionNormal`) with mean `predictor G J N C K s f r l i (g, j)` and precision the noise
precision of gene `g`, the same for the three components. -/
noncomputable def componentLaw (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (r : Roots G J N C K) (l : Loadings G C K) : Measure (Fin 3 → Expression G J) :=
  Measure.pi fun i : Fin 3 => Measure.pi fun gj : Fin G × Fin J =>
    precisionNormal (predictor G J N C K s f r l i gj) (r.1.1 gj.1)

/-- Conditional law of the observed expression given the latent variables: entries independent;
entry `(g, j)` is Gaussian (via `precisionNormal`) with mean the sum of the three components at
`(g, j)` and precision the noise precision of gene `g`. -/
noncomputable def observationLaw (G J N C K : ℕ) (z : Latent G J N C K) :
    Measure (Expression G J) :=
  Measure.pi fun gj : Fin G × Fin J =>
    precisionNormal (∑ i : Fin 3, z.2.2 i gj) (z.1.1.1 gj.1)

/-- Variational laws: probability measures `Q` on the latent variables that are products of five
block laws, on the precisions, the genetics (association indicators and effects jointly), the
hidden-factor values, the loadings, and the three components, and under which, almost surely, every
gene has at most one SNP whose association indicator is `true` (the one-SNP restriction). The
genetic block may keep dependence between indicators, so this restriction constrains the
approximation only, not the independent Bernoulli priors. Finer factorizations are the special cases
with product measures inside these blocks. -/
def VariationalLaw (G J N C K : ℕ) :=
  {Q : ProbabilityMeasure (Latent G J N C K) //
    (∃ (qP : ProbabilityMeasure (Precisions G C K))
      (qBΘ : ProbabilityMeasure (Genetics G N))
      (qX : ProbabilityMeasure (Fin K × Fin J → ℝ))
      (qL : ProbabilityMeasure (Loadings G C K))
      (qY : ProbabilityMeasure (Fin 3 → Expression G J)),
      (Q : Measure (Latent G J N C K)) =
        ((qP : Measure (Precisions G C K)).prod
          ((qBΘ : Measure (Genetics G N)).prod (qX : Measure (Fin K × Fin J → ℝ)))).prod
          ((qL : Measure (Loadings G C K)).prod (qY : Measure (Fin 3 → Expression G J)))) ∧
    (∀ᵐ z ∂(Q : Measure (Latent G J N C K)), ∀ g : Fin G,
      ∀ n m : Fin N, z.1.2.1.1 (n, g) = true → z.1.2.1.1 (m, g) = true → n = m)}

end WantedExt.Biology.VBQTLJointModelWanted

end

public section

namespace WantedExt.Biology.VBQTLJointModelWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

section Construction

variable {G J N C K : ℕ}

/- A family of finite products of probability laws, each measurable in the parameter, is
measurable in the parameter. -/
private theorem measurable_measure_pi {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → α → Measure (X i))
    [∀ i a, IsProbabilityMeasure (μ i a)] (hμ : ∀ i, Measurable (μ i)) :
    Measurable fun a => Measure.pi fun i => μ i a := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (ht i (Set.mem_univ i))).comp (hμ i)

private instance (m t : ℝ) : IsProbabilityMeasure (precisionNormal m t) := by
  unfold precisionNormal
  infer_instance

/- `precisionNormal` is measurable in its mean and precision. -/
private theorem measurable_precisionNormal {α : Type*} [MeasurableSpace α] {m t : α → ℝ}
    (hm : Measurable m) (ht : Measurable t) :
    Measurable fun a => precisionNormal (m a) (t a) :=
  measurable_gaussianReal.comp (hm.prodMk (measurable_real_toNNReal.comp ht.inv))

/- Each linear predictor is measurable in the prior blocks and the loadings. -/
private theorem measurable_predictor (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (i : Fin 3) (gj : Fin G × Fin J) :
    Measurable fun p : Roots G J N C K × Loadings G C K =>
      predictor G J N C K s f p.1 p.2 i gj := by
  unfold predictor
  split_ifs
  · refine Finset.measurable_sum _ fun n _ => ?_
    have hb : Measurable fun p : Roots G J N C K × Loadings G C K =>
        (if p.1.2.1.1 (n, gj.1) then (1 : ℝ) else 0) :=
      (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        (by fun_prop)
    exact (hb.mul (by fun_prop)).mul measurable_const
  · fun_prop
  · fun_prop

/- The conditional law of the known-factor weights as a kernel. -/
private noncomputable def knownWeightKernel (G J N C K : ℕ) :
    Kernel (Roots G J N C K) (Fin G × Fin C → ℝ) where
  toFun r := Measure.pi fun gc : Fin G × Fin C => precisionNormal 0 (r.1.2.1 gc.2)
  measurable' :=
    measurable_measure_pi _ fun _ => measurable_precisionNormal measurable_const (by fun_prop)

private instance : IsMarkovKernel (knownWeightKernel G J N C K) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/- The conditional law of the hidden-factor loadings as a kernel. -/
private noncomputable def hiddenLoadingKernel (G J N C K : ℕ) :
    Kernel (Roots G J N C K) (Fin G × Fin K → ℝ) where
  toFun r := Measure.pi fun gk : Fin G × Fin K => precisionNormal 0 (r.1.2.2 gk.2)
  measurable' :=
    measurable_measure_pi _ fun _ => measurable_precisionNormal measurable_const (by fun_prop)

private instance : IsMarkovKernel (hiddenLoadingKernel G J N C K) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/- The conditional law of the loadings as a kernel. -/
private noncomputable def loadingKernel (G J N C K : ℕ) :
    Kernel (Roots G J N C K) (Loadings G C K) :=
  knownWeightKernel G J N C K ×ₖ hiddenLoadingKernel G J N C K

private instance : IsMarkovKernel (loadingKernel G J N C K) := by
  unfold loadingKernel
  infer_instance

private theorem loadingKernel_apply (r : Roots G J N C K) :
    loadingKernel G J N C K r = loadingLaw G J N C K r := by
  rw [loadingKernel, Kernel.prod_apply]
  rfl

/- The conditional law of the three components as a kernel. -/
private noncomputable def componentKernel (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ) :
    Kernel (Roots G J N C K × Loadings G C K) (Fin 3 → Expression G J) where
  toFun p := componentLaw G J N C K s f p.1 p.2
  measurable' :=
    measurable_measure_pi _ fun i => measurable_measure_pi _ fun gj =>
      measurable_precisionNormal (measurable_predictor s f i gj) (by fun_prop)

private instance (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ) :
    IsMarkovKernel (componentKernel (G := G) (K := K) s f) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/- The conditional law of the observed expression as a kernel. -/
private noncomputable def observationKernel (G J N C K : ℕ) :
    Kernel (Latent G J N C K) (Expression G J) where
  toFun := observationLaw G J N C K
  measurable' :=
    measurable_measure_pi _ fun _ => measurable_precisionNormal (by fun_prop) (by fun_prop)

private instance : IsMarkovKernel (observationKernel G J N C K) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/- The prior blocks form a probability law when all Gamma parameters are positive. -/
private theorem isProbabilityMeasure_rootLaw {aτ bτ aα bα aβ bβ : ℝ} (pAss : unitInterval)
    (haτ : 0 < aτ) (hbτ : 0 < bτ) (haα : 0 < aα) (hbα : 0 < bα)
    (haβ : 0 < aβ) (hbβ : 0 < bβ) :
    IsProbabilityMeasure (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss) := by
  have := isProbabilityMeasure_gammaMeasure haτ hbτ
  have := isProbabilityMeasure_gammaMeasure haα hbα
  have := isProbabilityMeasure_gammaMeasure haβ hbβ
  unfold rootLaw
  infer_instance

/- The joint law of the prior blocks, the loadings and the components. -/
private noncomputable def latentLaw (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval) : Measure (Latent G J N C K) :=
  (((rootLaw G J N C K aτ bτ aα bα aβ bβ pAss ⊗ₘ loadingKernel G J N C K) ⊗ₘ
    componentKernel s f).map fun p => (p.1.1, (p.1.2, p.2)))

private instance isProbabilityMeasure_latentLaw (s : Fin N × Fin J → ℝ)
    (f : Fin C × Fin J → ℝ) {aτ bτ aα bα aβ bβ : ℝ} (pAss : unitInterval)
    [IsProbabilityMeasure (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss)] :
    IsProbabilityMeasure (latentLaw (G := G) (K := K) s f aτ bτ aα bα aβ bβ pAss) := by
  unfold latentLaw
  infer_instance

/- Under the Gamma laws, every precision is positive almost surely. -/
private theorem ae_pos_gammaMeasure (a b : ℝ) : ∀ᵐ x ∂gammaMeasure a b, 0 < x := by
  rw [ae_iff]
  have h : {x : ℝ | ¬0 < x} = Set.Iic 0 := by
    ext x
    simp
  rw [h]
  exact Domains.Biology.CancerGenomics.DriftDivisionThreshold.gammaMeasure_Iic_zero a b

private theorem ae_pos_pi_gammaMeasure {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : ∀ᵐ x ∂(Measure.pi fun _ : ι => gammaMeasure a b), ∀ i, 0 < x i := by
  have := isProbabilityMeasure_gammaMeasure ha hb
  classical
  refine ae_all_iff.2 fun i => ?_
  exact QuasiMeasurePreserving.ae
    (measurePreserving_eval (μ := fun _ : ι => gammaMeasure a b) i).quasiMeasurePreserving
    (ae_pos_gammaMeasure a b)

end Construction

section Construction

variable {G J N C K : ℕ}

/- The marginals of the joint law of the prior blocks, the loadings, the components and the
observed expression. -/
private theorem jointLaw_spec (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    {aτ bτ aα bα aβ bβ : ℝ} (pAss : unitInterval)
    [IsProbabilityMeasure (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss)]
    (haτ : 0 < aτ) (hbτ : 0 < bτ) (haα : 0 < aα) (hbα : 0 < bα)
    (haβ : 0 < aβ) (hbβ : 0 < bβ) :
    let P := latentLaw s f aτ bτ aα bα aβ bβ pAss ⊗ₘ observationKernel G J N C K
    HasLaw (fun z : State G J N C K => z.1.1)
        (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss) P ∧
      (∀ᵐ z ∂P,
        (∀ g : Fin G, 0 < z.1.1.1.1 g) ∧
        (∀ c : Fin C, 0 < z.1.1.1.2.1 c) ∧
        (∀ k : Fin K, 0 < z.1.1.1.2.2 k)) ∧
      (condDistrib (fun z : State G J N C K => z.1.2.1) (fun z => z.1.1) P =ᵐ[
          P.map (fun z => z.1.1)] loadingLaw G J N C K) ∧
      (condDistrib (fun z : State G J N C K => z.1.2.2) (fun z => (z.1.1, z.1.2.1)) P =ᵐ[
          P.map (fun z => (z.1.1, z.1.2.1))] fun rl => componentLaw G J N C K s f rl.1 rl.2) ∧
      (condDistrib (fun z : State G J N C K => z.2) Prod.fst P =ᵐ[P.map Prod.fst]
          observationLaw G J N C K) := by
  intro P
  set μR := rootLaw G J N C K aτ bτ aα bα aβ bβ pAss with hμR
  set μRL := μR ⊗ₘ loadingKernel G J N C K with hμRL
  set μRLC := μRL ⊗ₘ componentKernel (G := G) (K := K) s f with hμRLC
  have hlat : latentLaw s f aτ bτ aα bα aβ bβ pAss = μRLC.map fun p => (p.1.1, (p.1.2, p.2)) :=
    rfl
  have hreshape : Measurable fun p : (Roots G J N C K × Loadings G C K) ×
      (Fin 3 → Expression G J) => (p.1.1, (p.1.2, p.2)) := by fun_prop
  have hunshape : Measurable fun x : Latent G J N C K => ((x.1, x.2.1), x.2.2) := by fun_prop
  -- The latent marginal of the joint law, and the law of the prior blocks, the loadings and
  -- the components.
  have h₁ : P.map Prod.fst = latentLaw s f aτ bτ aα bα aβ bβ pAss := Measure.fst_compProd _ _
  have h₂ : P.map (fun z : State G J N C K => ((z.1.1, z.1.2.1), z.1.2.2)) = μRLC := by
    have : (fun z : State G J N C K => ((z.1.1, z.1.2.1), z.1.2.2)) =
        (fun x : Latent G J N C K => ((x.1, x.2.1), x.2.2)) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hunshape measurable_fst, h₁, hlat,
      Measure.map_map hunshape hreshape]
    exact Measure.map_id
  have h₃ : P.map (fun z : State G J N C K => (z.1.1, z.1.2.1)) = μRL := by
    have : (fun z : State G J N C K => (z.1.1, z.1.2.1)) =
        Prod.fst ∘ fun z : State G J N C K => ((z.1.1, z.1.2.1), z.1.2.2) := rfl
    rw [this, ← Measure.map_map measurable_fst (by fun_prop), h₂]
    exact Measure.fst_compProd _ _
  have h₄ : P.map (fun z : State G J N C K => z.1.1) = μR := by
    have : (fun z : State G J N C K => z.1.1) =
        Prod.fst ∘ fun z : State G J N C K => (z.1.1, z.1.2.1) := rfl
    rw [this, ← Measure.map_map measurable_fst (by fun_prop), h₃]
    exact Measure.fst_compProd _ _
  refine ⟨⟨by fun_prop, h₄⟩, ?_, ?_, ?_, ?_⟩
  · -- The precisions are positive almost surely under the prior.
    have hpos : ∀ᵐ r ∂rootLaw G J N C K aτ bτ aα bα aβ bβ pAss,
        (∀ g : Fin G, 0 < r.1.1 g) ∧ (∀ c : Fin C, 0 < r.1.2.1 c) ∧
          (∀ k : Fin K, 0 < r.1.2.2 k) := by
      have := isProbabilityMeasure_gammaMeasure haτ hbτ
      have := isProbabilityMeasure_gammaMeasure haα hbα
      have := isProbabilityMeasure_gammaMeasure haβ hbβ
      unfold rootLaw
      have hτ := ae_pos_pi_gammaMeasure (ι := Fin G) haτ hbτ
      have hα := ae_pos_pi_gammaMeasure (ι := Fin C) haα hbα
      have hβ := ae_pos_pi_gammaMeasure (ι := Fin K) haβ hbβ
      have hαβ : ∀ᵐ x ∂(Measure.pi fun _ : Fin C => gammaMeasure aα bα).prod
          (Measure.pi fun _ : Fin K => gammaMeasure aβ bβ),
          (∀ c : Fin C, 0 < x.1 c) ∧ (∀ k : Fin K, 0 < x.2 k) :=
        (QuasiMeasurePreserving.ae (p := fun y : Fin C → ℝ => ∀ c, 0 < y c)
          Measure.quasiMeasurePreserving_fst hα).and
          (QuasiMeasurePreserving.ae (p := fun y : Fin K → ℝ => ∀ k, 0 < y k)
            Measure.quasiMeasurePreserving_snd hβ)
      have hprec : ∀ᵐ x ∂(Measure.pi fun _ : Fin G => gammaMeasure aτ bτ).prod
          ((Measure.pi fun _ : Fin C => gammaMeasure aα bα).prod
            (Measure.pi fun _ : Fin K => gammaMeasure aβ bβ)),
          (∀ g : Fin G, 0 < x.1 g) ∧ (∀ c : Fin C, 0 < x.2.1 c) ∧
            (∀ k : Fin K, 0 < x.2.2 k) :=
        (QuasiMeasurePreserving.ae (p := fun y : Fin G → ℝ => ∀ g, 0 < y g)
          Measure.quasiMeasurePreserving_fst hτ).and
          (QuasiMeasurePreserving.ae
            (p := fun y : (Fin C → ℝ) × (Fin K → ℝ) => (∀ c, 0 < y.1 c) ∧ ∀ k, 0 < y.2 k)
            Measure.quasiMeasurePreserving_snd hαβ)
      exact QuasiMeasurePreserving.ae
        (p := fun y : Precisions G C K =>
          (∀ g : Fin G, 0 < y.1 g) ∧ (∀ c : Fin C, 0 < y.2.1 c) ∧ ∀ k : Fin K, 0 < y.2.2 k)
        Measure.quasiMeasurePreserving_fst hprec
    rw [← hμR, ← h₄] at hpos
    exact ae_of_ae_map (by fun_prop) hpos
  · have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
      (X := fun z : State G J N C K => z.1.1) (Y := fun z => z.1.2.1) (by fun_prop)
      (by fun_prop) (κ := loadingKernel G J N C K) (by rw [h₃, h₄])
    have hk : ⇑(loadingKernel G J N C K) = loadingLaw G J N C K :=
      funext loadingKernel_apply
    rwa [hk] at h
  · exact condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
      (X := fun z : State G J N C K => (z.1.1, z.1.2.1)) (Y := fun z => z.1.2.2) (by fun_prop)
      (by fun_prop) (κ := componentKernel (G := G) (K := K) s f) (by rw [h₂, h₃])
  · exact condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
      (X := Prod.fst) (Y := fun z : State G J N C K => z.2) (by fun_prop) (by fun_prop)
      (κ := observationKernel G J N C K) (by rw [h₁]; exact Measure.map_id)

end Construction

-- The name is that of the wanted declaration this definition provides.
/-- **VBQTL joint model and variational inference problem.** For finite numbers of genes,
individuals, SNPs, known covariates and hidden factors, and fixed genotype and known-covariate
arrays, construct a joint probability law and its reverse-KL variational objective.
All six Gamma shape/rate hyperparameters are positive. The independent priors are
`τ_g ~ Gamma(aτ,bτ)`, `b_ng ~ Bernoulli(pAss)`, `θ_ng ~ N(0,1)`,
`α_c ~ Gamma(aα,bα)`, `β_k ~ Gamma(aβ,bβ)` and `x_kj ~ N(0,1)`.
Conditional weights have laws `v_gc ~ N(0,α_c⁻¹)` and `w_gk ~ N(0,β_k⁻¹)`.
Each component has variance `τ_g⁻¹` around its genetic, known-factor or hidden-factor
linear predictor. The observation has mean equal to the sum of the three components and
variance `τ_g⁻¹`. Product conditional laws specify independence within each sampling layer.

The Gamma loading-precision priors implement automatic relevance determination: a large
precision shrinks its factor's weights, so `K` is an upper bound, without requiring exactly
zero weights. `pAss` controls prior association odds and thus the significance preference.
Inference minimizes reverse KL to the conditional latent posterior over `VariationalLaw`;
its factorization and at-most-one-associated-SNP-per-gene support restriction concern the
approximation. No global optimizer or convergence claim is made. The objective is specified
almost everywhere in the observed law, as regular conditional distributions are determined
only almost everywhere.

Source: O. Stegle, L. Parts, R. Durbin and J. Winn, "A Bayesian framework to account for
complex non-genetic factors in gene expression levels greatly increases power in eQTL
studies", PLoS Computational Biology 6 (2010), e1000770, Methods, equations (1)–(11)
and Figure 2a, https://doi.org/10.1371/journal.pcbi.1000770. -/
@[nolint defsWithUnderscore]
noncomputable def vbqtl_joint_model (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval)
    (haτ : 0 < aτ) (hbτ : 0 < bτ) (haα : 0 < aα) (hbα : 0 < bα)
    (haβ : 0 < aβ) (hbβ : 0 < bβ) :
    Σ P : ProbabilityMeasure (State G J N C K),
      {objective : Expression G J → VariationalLaw G J N C K → ℝ≥0∞ //
        HasLaw (fun z : State G J N C K => z.1.1)
          (rootLaw G J N C K aτ bτ aα bα aβ bβ pAss) (P : Measure (State G J N C K)) ∧
        (∀ᵐ z ∂(P : Measure (State G J N C K)),
          (∀ g : Fin G, 0 < z.1.1.1.1 g) ∧
          (∀ c : Fin C, 0 < z.1.1.1.2.1 c) ∧
          (∀ k : Fin K, 0 < z.1.1.1.2.2 k)) ∧
        (condDistrib (fun z : State G J N C K => z.1.2.1) (fun z => z.1.1)
            (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map (fun z => z.1.1)]
          loadingLaw G J N C K) ∧
        (condDistrib (fun z : State G J N C K => z.1.2.2)
            (fun z => (z.1.1, z.1.2.1)) (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map (fun z => (z.1.1, z.1.2.1))]
          fun rl => componentLaw G J N C K s f rl.1 rl.2) ∧
        (condDistrib (fun z : State G J N C K => z.2) Prod.fst
            (P : Measure (State G J N C K)) =ᵐ[
              (P : Measure (State G J N C K)).map Prod.fst]
          observationLaw G J N C K) ∧
        (∀ᵐ y ∂(P : Measure (State G J N C K)).map Prod.snd,
          ∀ Q : VariationalLaw G J N C K,
            objective y Q = InformationTheory.klDiv
              (Q.1 : Measure (Latent G J N C K))
              (condDistrib Prod.fst Prod.snd (P : Measure (State G J N C K)) y))} :=
  haveI := isProbabilityMeasure_rootLaw (G := G) (J := J) (N := N) (C := C) (K := K) pAss haτ
    hbτ haα hbα haβ hbβ
  let P := latentLaw s f aτ bτ aα bα aβ bβ pAss ⊗ₘ observationKernel G J N C K
  have hP := jointLaw_spec (G := G) (K := K) s f pAss haτ hbτ haα hbα haβ hbβ
  ⟨⟨P, inferInstance⟩,
    ⟨fun y Q => InformationTheory.klDiv (Q.1 : Measure (Latent G J N C K))
        (condDistrib Prod.fst Prod.snd P y),
      hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, ae_of_all _ fun _ _ => rfl⟩⟩

end WantedExt.Biology.VBQTLJointModelWanted

end
