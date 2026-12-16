/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Process.Filtration
public import MathlibExt.Probability.MarkovSemigroupProjective
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.PiSystem


/-!
# Markov path measure with a prescribed initial law

Construct finite-dimensional laws by integrating the finite-chain kernels against
an initial probability measure, and extend them to the coordinate sigma-algebra.

## Main results

* `MathlibExt.Probability.MarkovPathMeasure.exists_unique_pathMeasure` constructs
  the unique path measure with the prescribed marginals and Markov property.

## Source

S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
Wiley (1986), Chapter 4, §1, Theorem 1.1, p. 157.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open MathlibExt.Probability.MarkovSemigroupProjective

namespace MathlibExt.Probability.MarkovPathMeasure

private noncomputable def mixedLaw {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) (ν : Measure E) (J : Finset NNReal) : Measure (J → E) :=
  (finiteChainKernel K 0 (J.orderEmbOfFin rfl)).map (orderMeasurableEquiv J) ∘ₘ ν

private theorem mixedLaw_probability {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (ν : Measure E) [IsProbabilityMeasure ν] (J : Finset NNReal) :
    IsProbabilityMeasure (mixedLaw K ν J) := by
  unfold mixedLaw
  let _ := Kernel.IsMarkovKernel.map (finiteChainKernel K 0 (J.orderEmbOfFin rfl))
    (orderMeasurableEquiv J).measurable
  infer_instance

private theorem mixedLaw_projective {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hKadd : ∀ s t, K (s + t) = K t ∘ₖ K s) (ν : Measure E) :
    IsProjectiveMeasureFamily (α := fun _ : NNReal => E) (mixedLaw K ν) := by
  intro I J hJI
  unfold mixedLaw
  rw [Measure.map_comp ν ((finiteChainKernel K 0 (I.orderEmbOfFin rfl)).map
    (orderMeasurableEquiv I)) (Finset.measurable_restrict₂ hJI)]
  congr 1
  funext x
  rw [Kernel.map_apply ((finiteChainKernel K 0 (I.orderEmbOfFin rfl)).map
    (orderMeasurableEquiv I)) (Finset.measurable_restrict₂ hJI)]
  rw [Kernel.map_apply (finiteChainKernel K 0 (J.orderEmbOfFin rfl))
      (orderMeasurableEquiv J).measurable,
    Kernel.map_apply (finiteChainKernel K 0 (I.orderEmbOfFin rfl))
      (orderMeasurableEquiv I).measurable]
  exact isProjectiveMeasureFamily_finiteLaw K hKadd x I J hJI

private theorem ordered_marginals {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hKadd : ∀ s t, K (s + t) = K t ∘ₖ K s) (ν : Measure E)
    (P : Measure (NNReal → E)) (hP : IsProjectiveLimit P (mixedLaw K ν))
    (n : ℕ) (t : Fin n → NNReal) (ht : StrictMono t) :
    P.map (fun ω i => ω (t i)) = finiteChainKernel K 0 t ∘ₘ ν := by
  classical
  let J := Finset.univ.image t
  have hmem (i : Fin n) : t i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let e : Fin n → Fin J.card := fun i => (J.orderIsoOfFin rfl).symm ⟨t i, hmem i⟩
  have he : StrictMono e := fun _ _ h => (J.orderIsoOfFin rfl).symm.strictMono (ht h)
  have hte (i : Fin n) : J.orderEmbOfFin rfl (e i) = t i :=
    congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨t i, hmem i⟩)
  have hm : Measurable (fun z : J → E => fun i => z ⟨t i, hmem i⟩) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  calc
    P.map (fun ω i => ω (t i)) =
        (P.map J.restrict).map (fun z i => z ⟨t i, hmem i⟩) := by
      rw [Measure.map_map hm (Finset.measurable_restrict J)]
      rfl
    _ = (mixedLaw K ν J).map (fun z i => z ⟨t i, hmem i⟩) := by rw [hP J]
    _ = ((finiteChainKernel K 0 (J.orderEmbOfFin rfl)).map
        (fun z i => z (e i))) ∘ₘ ν := by
      unfold mixedLaw
      rw [Measure.map_comp ν _ hm, ← Kernel.map_comp_right _
        (orderMeasurableEquiv J).measurable hm]
      rfl
    _ = finiteChainKernel K 0 (fun i => J.orderEmbOfFin rfl (e i)) ∘ₘ ν := by
      exact congrArg (fun κ : Kernel E (Fin n → E) => κ ∘ₘ ν)
        (finiteChainKernel_map_strictMono K hKadd (s := 0) _ (fun _ => by simp)
          (J.orderEmbOfFin rfl).strictMono e he)
    _ = finiteChainKernel K 0 t ∘ₘ ν := by simp only [hte]

private theorem limit_of_marginals {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) (ν : Measure E) (Q : Measure (NNReal → E))
    (hQ : ∀ (n : ℕ) (t : Fin n → NNReal), StrictMono t →
      Q.map (fun ω i => ω (t i)) = finiteChainKernel K 0 t ∘ₘ ν) :
    IsProjectiveLimit Q (mixedLaw K ν) := by
  intro J
  have h := hQ J.card (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl).strictMono
  have hm := (orderMeasurableEquiv (E := E) J).measurable
  calc
    Q.map J.restrict = (Q.map (fun ω i => ω (J.orderEmbOfFin rfl i))).map
        (orderMeasurableEquiv J) := by
      rw [Measure.map_map hm (Measurable.of_eval fun _ => measurable_pi_apply _)]
      congr 1
      funext ω j
      exact congrArg ω (congrArg Subtype.val
        ((J.orderIsoOfFin rfl).apply_symm_apply j)).symm
    _ = (finiteChainKernel K 0 (J.orderEmbOfFin rfl) ∘ₘ ν).map
        (orderMeasurableEquiv J) := by rw [h]
    _ = mixedLaw K ν J := Measure.map_comp ν _ hm

private theorem chain_first {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (s : NNReal) (n : ℕ) (t : Fin (n + 1) → NNReal) :
    (finiteChainKernel K s t).map (fun z => z 0) = K (t 0 - s) := by
  rw [finiteChainKernel, ← Kernel.map_comp_right _
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm.measurable
    (measurable_pi_apply 0)]
  have he : (fun z : Fin (n + 1) → E => z 0) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm = Prod.fst := rfl
  rw [he, ← Kernel.fst_eq, Kernel.fst_compProd]

private theorem initial_law {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK0 : K 0 = Kernel.id) (ν : Measure E) (P : Measure (NNReal → E))
    (hP : ∀ (n : ℕ) (t : Fin n → NNReal), StrictMono t →
      P.map (fun ω i => ω (t i)) = finiteChainKernel K 0 t ∘ₘ ν) :
    P.map (fun ω => ω 0) = ν := by
  have ht : StrictMono (fun _ : Fin 1 => (0 : NNReal)) := by
    intro i j hij
    exact False.elim (by omega)
  have hm : Measurable (fun ω : NNReal → E => fun _ : Fin 1 => ω 0) :=
    Measurable.of_eval fun _ => measurable_pi_apply 0
  calc
    P.map (fun ω => ω 0) = (P.map (fun ω (_ : Fin 1) => ω 0)).map
        (fun z => z 0) := by
      rw [Measure.map_map (measurable_pi_apply 0) hm]
      rfl
    _ = (finiteChainKernel K 0 (fun _ : Fin 1 => 0) ∘ₘ ν).map
        (fun z => z 0) := by rw [hP 1 _ ht]
    _ = K 0 ∘ₘ ν := by
      rw [Measure.map_comp ν (finiteChainKernel K 0 (fun _ : Fin 1 => 0))
        (measurable_pi_apply 0), chain_first]
      simp
    _ = ν := by rw [hK0, Measure.id_comp]

private theorem snoc_joint {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ)
    (τ : Fin (n + 1) → NNReal) (b : NNReal) :
    (finiteChainKernel K 0 (Fin.snoc τ b) ∘ₘ ν).map
        (fun z => (Fin.init z, z (Fin.last (n + 1)))) =
      (finiteChainKernel K 0 τ ∘ₘ ν) ⊗ₘ
        (K (b - τ (Fin.last n))).comap
          (fun w : Fin (n + 1) → E => w (Fin.last n)) (measurable_pi_apply _) := by
  let η := (K (b - τ (Fin.last n))).comap
    (fun w : Fin (n + 1) → E => w (Fin.last n)) (measurable_pi_apply _)
  have hm : Measurable (fun z : Fin (n + 2) → E => (Fin.init z, z (Fin.last (n + 1)))) :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hk : (finiteChainKernel K 0 (Fin.snoc τ b)).map
      (fun z => (Fin.init z, z (Fin.last (n + 1)))) =
      (Kernel.id ×ₖ η) ∘ₖ finiteChainKernel K 0 τ := by
    apply Kernel.ext
    intro x
    rw [Kernel.map_apply (finiteChainKernel K 0 (Fin.snoc τ b)) hm, Kernel.comp_apply]
    exact (map_init_last_finiteChainLaw_snoc K x 0 τ b).trans
      (Measure.compProd_eq_comp_prod _ η)
  rw [Measure.map_comp ν (finiteChainKernel K 0 (Fin.snoc τ b)) hm]
  exact (congrArg (fun κ : Kernel E ((Fin (n + 1) → E) × E) => κ ∘ₘ ν) hk).trans
    ((Measure.comp_assoc).symm.trans (Measure.compProd_eq_comp_prod _ η).symm)

private theorem snoc_strictMono {n : ℕ} (τ : Fin (n + 1) → NNReal)
    (hτ : StrictMono τ) (b : NNReal) (hb : τ (Fin.last n) < b) :
    StrictMono (Fin.snoc τ b) := by
  intro i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hij
      exact False.elim (lt_irrefl _ hij)
    · intro _
      simpa using (hτ.monotone (Fin.le_last i)).trans_lt hb
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hij
      exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
    · intro hij
      simpa using hτ (Fin.castSucc_lt_castSucc_iff.mp hij)

private theorem past_cylinder_integral {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ u, IsMarkovKernel (K u)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (P : Measure (NNReal → E)) [IsProbabilityMeasure P]
    (hP : ∀ (n : ℕ) (τ : Fin n → NNReal), StrictMono τ →
      P.map (fun ω i => ω (τ i)) = finiteChainKernel K 0 τ ∘ₘ ν)
    (t s : NNReal) (hs : 0 < s) (f : E → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C)
    (n : ℕ) (τ : Fin (n + 1) → NNReal) (hτ : StrictMono τ)
    (hτt : τ (Fin.last n) = t) (A : Set (Fin (n + 1) → E)) (hA : MeasurableSet A) :
    ∫ ω in (fun ω i => ω (τ i)) ⁻¹' A, f (ω (t + s)) ∂P =
      ∫ ω in (fun ω i => ω (τ i)) ⁻¹' A, (∫ y, f y ∂K s (ω t)) ∂P := by
  let σ : Fin (n + 2) → NNReal := Fin.snoc τ (t + s)
  let π : (NNReal → E) → Fin (n + 1) → E := fun ω i => ω (τ i)
  let μ := finiteChainKernel K 0 τ ∘ₘ ν
  let η := (K s).comap (fun w : Fin (n + 1) → E => w (Fin.last n))
    (measurable_pi_apply _)
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (τ i)
  have hm : Measurable (fun ω : NNReal → E => (π ω, ω (t + s))) :=
    hπ.prodMk (measurable_pi_apply _)
  have hvec : Measurable (fun ω : NNReal → E => fun i => ω (σ i)) :=
    by fun_prop
  have hz : Measurable (fun z : Fin (n + 2) → E => (Fin.init z, z (Fin.last (n + 1)))) :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hj : P.map (fun ω => (π ω, ω (t + s))) = μ ⊗ₘ η := by
    calc
      P.map (fun ω => (π ω, ω (t + s))) =
          (P.map (fun ω i => ω (σ i))).map
            (fun z => (Fin.init z, z (Fin.last (n + 1)))) := by
        rw [Measure.map_map hz hvec]
        congr 1
        funext ω
        apply Prod.ext
        · funext i
          change ω (τ i) = ω ((Fin.snoc τ (t + s) : Fin (n + 2) → NNReal) i.castSucc)
          rw [Fin.snoc_castSucc]
        · simp [σ]
      _ = (finiteChainKernel K 0 (Fin.snoc τ (t + s)) ∘ₘ ν).map
          (fun z => (Fin.init z, z (Fin.last (n + 1)))) := by
        rw [hP _ _ (snoc_strictMono τ hτ _ (by simpa [hτt] using lt_add_of_pos_right t hs))]
      _ = μ ⊗ₘ η := by
        simpa only [hτt, add_tsub_cancel_left] using snoc_joint K ν n τ (t + s)
  let F : (Fin (n + 1) → E) × E → ℝ :=
    (Prod.fst ⁻¹' A).indicator (fun p => f p.2)
  have hF : Measurable F := (hf.comp measurable_snd).indicator (measurable_fst hA)
  have hFb (p : (Fin (n + 1) → E) × E) : ‖F p‖ ≤ max C 0 := by
    by_cases hp : p.1 ∈ A
    · simpa [F, hp] using (hC p.2).trans (le_max_left C 0)
    · simp [F, hp]
  have hFi : Integrable F (μ ⊗ₘ η) :=
    Integrable.of_bound hF.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall hFb)
  have hR : Measurable (fun w : Fin (n + 1) → E => ∫ y, f y ∂K s (w (Fin.last n))) :=
    (hf.stronglyMeasurable.integral_kernel (κ := K s)).measurable.comp (measurable_pi_apply _)
  calc
    ∫ ω in π ⁻¹' A, f (ω (t + s)) ∂P = ∫ ω, F (π ω, ω (t + s)) ∂P := by
      rw [← integral_indicator (hπ hA)]
      rfl
    _ = ∫ p, F p ∂P.map (fun ω => (π ω, ω (t + s))) :=
      (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ w, ∫ y, F (w, y) ∂η w ∂μ := by
      rw [hj, Measure.integral_compProd hFi]
    _ = ∫ w in A, (∫ y, f y ∂K s (w (Fin.last n))) ∂μ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases hw : w ∈ A <;> simp [F, η, hw]
    _ = ∫ ω in π ⁻¹' A, (∫ y, f y ∂K s (ω t)) ∂P := by
      change (∫ w in A, (∫ y, f y ∂K s (w (Fin.last n)))
        ∂(finiteChainKernel K 0 τ ∘ₘ ν)) = _
      rw [← hP _ τ hτ, setIntegral_map hA hR.aestronglyMeasurable hπ.aemeasurable]
      simp only [π, hτt]

private theorem lifted_cylinder_integral {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ u, IsMarkovKernel (K u)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (P : Measure (NNReal → E)) [IsProbabilityMeasure P]
    (hP : ∀ (n : ℕ) (τ : Fin n → NNReal), StrictMono τ →
      P.map (fun ω i => ω (τ i)) = finiteChainKernel K 0 τ ∘ₘ ν)
    (t s : NNReal) (hs : 0 < s) (f : E → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C)
    (J : Finset (Set.Iic t)) (A : Set (J → E)) (hA : MeasurableSet A) :
    ∫ ω in (fun ω (j : J) => ω (j.val.val)) ⁻¹' A, f (ω (t + s)) ∂P =
      ∫ ω in (fun ω (j : J) => ω (j.val.val)) ⁻¹' A, (∫ y, f y ∂K s (ω t)) ∂P := by
  classical
  let I : Finset NNReal := insert t (J.image Subtype.val)
  have htI : t ∈ I := Finset.mem_insert_self _ _
  have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨t, htI⟩
  let n := I.card - 1
  have hn : I.card = n + 1 := by omega
  let τ : Fin (n + 1) → NNReal := I.orderEmbOfFin hn
  have hτ : StrictMono τ := (I.orderEmbOfFin hn).strictMono
  have hIt : ∀ u ∈ I, u ≤ t := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact le_rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact j.property
  have hτt : τ (Fin.last n) = t := by
    apply le_antisymm
    · exact hIt _ (I.orderEmbOfFin_mem hn _)
    · let i := (I.orderIsoOfFin hn).symm ⟨t, htI⟩
      have hi : τ i = t := congrArg Subtype.val
        ((I.orderIsoOfFin hn).apply_symm_apply ⟨t, htI⟩)
      exact hi ▸ hτ.monotone (Fin.le_last i)
  have hjI (j : J) : j.val.val ∈ I := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩)
  let e : J → Fin (n + 1) := fun j => (I.orderIsoOfFin hn).symm ⟨j.val.val, hjI j⟩
  have he (j : J) : τ (e j) = j.val.val := congrArg Subtype.val
    ((I.orderIsoOfFin hn).apply_symm_apply ⟨j.val.val, hjI j⟩)
  let r : (Fin (n + 1) → E) → J → E := fun z j => z (e j)
  have hr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have h := past_cylinder_integral K ν P hP t s hs f hf C hC n τ hτ hτt
    (r ⁻¹' A) (hr hA)
  have heq : (fun (ω : NNReal → E) i => ω (τ i)) ⁻¹' (r ⁻¹' A) =
      (fun (ω : NNReal → E) (j : J) => ω j.val.val) ⁻¹' A := by
    rw [← Set.preimage_comp]
    apply congrArg (fun q : (NNReal → E) → J → E => q ⁻¹' A)
    funext ω j
    exact congrArg ω (he j)
  simpa only [heq] using h

private theorem markov_condExp {E : Type*} [MeasurableSpace E]
    (K : NNReal → Kernel E E) [∀ u, IsMarkovKernel (K u)]
    (hK0 : K 0 = Kernel.id) (ν : Measure E) [IsProbabilityMeasure ν]
    (P : Measure (NNReal → E)) [IsProbabilityMeasure P]
    (hP : ∀ (n : ℕ) (τ : Fin n → NNReal), StrictMono τ →
      P.map (fun ω i => ω (τ i)) = finiteChainKernel K 0 τ ∘ₘ ν)
    (t s : NNReal) (f : E → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    P[fun ω => f (ω (t + s)) | Filtration.piLE (X := fun _ : NNReal => E) t]
      =ᵐ[P] fun ω => ∫ y, f y ∂K s (ω t) := by
  let m := Filtration.piLE (X := fun _ : NNReal => E) t
  let _ : MeasurableSpace (NNReal → E) := MeasurableSpace.pi
  have hm : m ≤ MeasurableSpace.pi := (Filtration.piLE (X := fun _ : NNReal => E)).le t
  have hcur : Measurable[m] (fun ω : NNReal → E => ω t) :=
    (measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t)).comp
      (comap_measurable (Preorder.restrictLe (π := fun _ : NNReal => E) t))
  have hfint : Integrable (fun ω : NNReal → E => f (ω (t + s))) P :=
    Integrable.of_bound
      (hf.comp (mα := MeasurableSpace.pi) (measurable_pi_apply _)).aestronglyMeasurable
      C (Filter.Eventually.of_forall (fun ω => hC _))
  by_cases hs : s = 0
  · subst s
    have heq := condExp_of_stronglyMeasurable hm
      (hf.comp hcur).stronglyMeasurable (by simpa only [add_zero, Function.comp_def] using hfint)
    apply Filter.Eventually.of_forall
    intro ω
    simp only [add_zero]
    change P[fun ω => f (ω t) | m] ω = _
    rw [show (fun ω : NNReal → E => f (ω t)) = f ∘ (fun ω => ω t) from rfl, heq]
    rw [hK0, Kernel.id_apply]
    exact (integral_dirac' f (ω t) hf.stronglyMeasurable).symm
  have hspos : 0 < s := lt_of_le_of_ne (by simp) (Ne.symm hs)
  let g : (NNReal → E) → ℝ := fun ω => ∫ y, f y ∂K s (ω t)
  have hgm : Measurable[m] g :=
    (hf.stronglyMeasurable.integral_kernel (κ := K s)).measurable.comp hcur
  have hgb (ω : NNReal → E) : ‖g ω‖ ≤ C := by
    simpa [g] using (norm_integral_le_of_norm_le_const
      (μ := K s (ω t)) (Filter.Eventually.of_forall hC))
  have hgint : Integrable g P :=
    Integrable.of_bound (hgm.mono (ma' := MeasurableSpace.pi) hm le_rfl).aestronglyMeasurable
      C (Filter.Eventually.of_forall hgb)
  have hall : ∫ ω, f (ω (t + s)) ∂P = ∫ ω, g ω ∂P := by
    simpa [g] using lifted_cylinder_integral K ν P hP t s hspos f hf C hC
      (∅ : Finset (Set.Iic t)) Set.univ MeasurableSet.univ
  have hgen : m = MeasurableSpace.generateFrom
      (Set.preimage (Preorder.restrictLe (π := fun _ : NNReal => E) t) ''
        measurableCylinders (fun _ : Set.Iic t => E)) := by
    change MeasurableSpace.comap (Preorder.restrictLe (π := fun _ : NNReal => E) t)
      MeasurableSpace.pi = _
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem (Set.preimage (Preorder.restrictLe (π := fun _ : NNReal => E) t) ''
      measurableCylinders (fun _ : Set.Iic t => E)) := by
    convert (isPiSystem_measurableCylinders (α := fun _ : Set.Iic t => E)).comap
      (Preorder.restrictLe (π := fun _ : NNReal => E) t) using 1
    ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hsets : ∀ B, MeasurableSet[m] B →
      ∫ ω in B, f (ω (t + s)) ∂P = ∫ ω in B, g ω ∂P := by
    apply MeasurableSpace.induction_on_inter (C := fun B _ =>
      (∫ ω in B, f (ω (t + s)) ∂P) = ∫ ω in B, g ω ∂P) hgen hpi
    · simp
    · rintro B ⟨S, hS, rfl⟩
      obtain ⟨J, A, hA, rfl⟩ := (mem_measurableCylinders _).mp hS
      exact lifted_cylinder_integral K ν P hP t s hspos f hf C hC J A hA
    · intro B hB ih
      rw [setIntegral_compl (hm _ hB) hfint, setIntegral_compl (hm _ hB) hgint,
        hall, ih]
    · intro B hd hB ih
      rw [integral_iUnion (fun i => hm _ (hB i)) hd hfint.integrableOn,
        integral_iUnion (fun i => hm _ (hB i)) hd hgint.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hfint
    (fun _ _ _ => hgint.integrableOn) (fun B hB _ => (hsets B hB).symm)
    hgm.aestronglyMeasurable).symm

/-- **Markov path measure with a prescribed initial law.** A jointly Borel measurable
Markov transition semigroup on a Polish Borel space, with identity kernel at zero,
determines a unique probability measure on `NNReal → E` with its coordinate sigma-algebra
and the finite-dimensional laws obtained by integrating `finiteChainKernel K 0 t`
against the fixed initial law `ν`. Its coordinate at zero has law `ν`.

The coordinate process is Markov for its entire natural past: `Filtration.piLE t`
is the sigma-algebra generated by all coordinates at times at most `t`. For every
bounded Borel real observable, the conditional expectation of its value at `t + s`
is the `K s`-integral at the current state, including when `s = 0`.

Source: S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
Wiley (1986), Chapter 4, §1, Theorem 1.1, p. 157. -/
public theorem exists_unique_pathMeasure
    {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (K : NNReal → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK0 : K 0 = Kernel.id)
    (hKadd : ∀ s t, K (s + t) = K t ∘ₖ K s)
    (hKmeas : ∀ A : Set E, MeasurableSet A →
      Measurable (fun p : NNReal × E => K p.1 p.2 A))
    (ν : Measure E) [IsProbabilityMeasure ν] :
    ∃ P : Measure (NNReal → E),
      IsProbabilityMeasure P ∧
      (∀ (n : ℕ) (t : Fin n → NNReal), StrictMono t →
        P.map (fun ω i => ω (t i)) = finiteChainKernel K 0 t ∘ₘ ν) ∧
      P.map (fun ω => ω 0) = ν ∧
      (∀ (t s : NNReal) (f : E → ℝ), Measurable f →
        (∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) →
        P[fun ω => f (ω (t + s)) | Filtration.piLE (X := fun _ : NNReal => E) t]
          =ᵐ[P] fun ω => ∫ y, f y ∂(K s (ω t))) ∧
      (∀ Q : Measure (NNReal → E), IsProbabilityMeasure Q →
        (∀ (n : ℕ) (t : Fin n → NNReal), StrictMono t →
          Q.map (fun ω i => ω (t i)) = finiteChainKernel K 0 t ∘ₘ ν) → Q = P)
    := by
  have _ := hKmeas
  let _ : ∀ J, IsProbabilityMeasure (mixedLaw K ν J) := mixedLaw_probability K ν
  obtain ⟨P, hP⟩ :=
    MathlibExt.Probability.KolmogorovExtensionWanted.kolmogorov_extension
      (α := fun _ : NNReal => E) (mixedLaw K ν) (mixedLaw_projective K hKadd ν)
  let _ : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hord := ordered_marginals K hKadd ν P hP
  refine ⟨P, inferInstance, hord, initial_law K hK0 ν P hord, ?_, ?_⟩
  · intro t s f hf ⟨C, hC⟩
    exact markov_condExp K hK0 ν P hord t s f hf C hC
  · intro Q hQ hQm
    exact (limit_of_marginals K ν Q hQm).unique hP

end MathlibExt.Probability.MarkovPathMeasure
