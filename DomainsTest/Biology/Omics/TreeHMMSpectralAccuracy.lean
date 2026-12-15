/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TreeHMMSpectralAccuracy
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Tests for the finite-sample accuracy of product-projection spectral learning for tree HMMs.

* **The model `M₀`.** One node, one hidden state and one observation. Its observation law is
  `1` at the only observation triple `x₀`, the emission matrix, the node moment `P^{u,u}_{1,2}`
  and the path moment `P^{H_u,H_u}_{1,3}` are `1 × 1` matrices with singular value `1`, and
  the time-`2` state law is `1`.
* **The sample.** The one-point probability space with the constant observations `x₀` is
  independent and has law `M₀.obsLaw`.
* **The routine.** The sign routine on one coordinate is a robust decomposer with constants
  `1 / 2` and `0`.
* **Application of `finiteSample`.** With `σ₁ = σ₂ = σ₃ = π_min = ε = 1` and `δ = 1 / 2`, the
  statement gives a sample size `N` for which the event of the conclusion has probability at
  least `1 / 2`, so it contains a sample point; at that point every output of Algorithm 1 on
  the empirical law has permutations with `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ 1` and, at the root, the
  initial-law estimate within `1` of the initial law. The hypotheses of the statement are
  therefore satisfiable by a concrete model, a concrete routine and a concrete sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

namespace DomainsTest.Biology.Omics.TreeHMMSpectralAccuracy

/-- One node, one hidden state, one observation. -/
noncomputable def M₀ : TreeHMM Unit 1 1 where
  root := ()
  parent := fun _ => none
  parent_eq_none_iff := fun _ => by simp
  depth := fun _ => 0
  depth_lt := fun _ _ h => by simp at h
  O := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  T := fun _ _ _ _ => 1
  W := fun _ _ _ => 1
  O_nonneg := fun _ x z => by rw [Matrix.one_apply]; split_ifs <;> norm_num
  sum_O := fun _ z => by rw [Fin.sum_univ_one, Subsingleton.elim 0 z, Matrix.one_apply_eq]
  T_nonneg := fun _ _ _ _ => zero_le_one
  sum_T := fun _ _ _ => by simp
  W_nonneg := fun _ _ _ => zero_le_one
  sum_W := fun _ _ => by simp

private theorem one_fin1 (a b : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := by
  rw [Subsingleton.elim a b, Matrix.one_apply_eq]

/-- The only observation triple. -/
def x₀ : ObsTriple Unit 1 := (fun _ => 0, fun _ => 0, fun _ => 0)

instance : Unique (ObsTriple Unit 1) :=
  ⟨⟨x₀⟩, fun _ => Prod.ext (funext fun _ => Subsingleton.elim _ _)
    (Prod.ext (funext fun _ => Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _))⟩

private theorem obsLaw_M₀ (x : ObsTriple Unit 1) : M₀.obsLaw x = 1 := by
  simp [TreeHMM.obsLaw, TreeHMM.initWeight, TreeHMM.transWeight, TreeHMM.emitWeight, M₀, one_fin1]

private theorem moment_M₀ (f : ObsTriple Unit 1 → ℝ) :
    Domains.Biology.Omics.TreeHMMSpectral.moment M₀.obsLaw f = f x₀ := by
  simp [Domains.Biology.Omics.TreeHMMSpectral.moment, obsLaw_M₀, Unique.eq_default x₀]

private theorem sing_one {κ : Type*} [Fintype κ] [Unique κ] (A : Matrix κ κ ℝ) (hA : ∀ a b, A a b = 1) :
    IsSingularLowerBound A 1 1 := by
  refine ⟨Matrix.of fun _ _ => 1, ?_, fun x => ?_⟩
  · ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    simp [Matrix.mul_apply, Finset.univ_unique]
  · simp [dotProduct, Matrix.mulVec, Finset.univ_unique, hA]

private theorem O_sing (u : Unit) : IsSingularLowerBound (M₀.O u) 1 1 :=
  sing_one _ (fun a b => one_fin1 a b)

private theorem node_sing (u : Unit) : IsSingularLowerBound (nodeMoment12 M₀.obsLaw u) 1 1 :=
  sing_one _ (fun a b => by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp [nodeMoment12, moment_M₀, x₀])

private theorem M₀_W (v : Unit) (o : Option (Fin 1)) (j : Fin 1) : M₀.W v o j = 1 := rfl

private theorem M₀_T (v : Unit) (i : Fin 1) (o : Option (Fin 1)) (j : Fin 1) : M₀.T v i o j = 1 := rfl

private theorem path_card (u : Unit) : Fintype.card (M₀.path u → Fin 1) = 1 := by simp

private theorem path_sing (u : Unit) : IsSingularLowerBound (pathMoment13 M₀.obsLaw (M₀.path u))
    (Fintype.card (M₀.path u → Fin 1)) 1 := by
  rw [path_card]
  refine sing_one _ (fun a b => ?_)
  have e : ((M₀.path u).restrict fun _ => (0 : Fin 1)) = fun _ => 0 := Subsingleton.elim _ _
  simp [pathMoment13, moment_M₀, x₀, Subsingleton.elim a (fun _ => 0),
    Subsingleton.elim b (fun _ => 0), e]

private theorem nodeStateLaw_M₀ (u : Unit) (i : Fin 1) : M₀.nodeStateLaw u i = 1 := by
  have h : ∀ h : M₀.path u → Fin 1, h ⟨u, M₀.mem_path_self u⟩ = i := fun h => Subsingleton.elim _ _
  rw [TreeHMM.nodeStateLaw, Finset.filter_true_of_mem (fun h' _ => h h')]
  simp [TreeHMM.pathStateLaw, TreeHMM.pathInit, TreeHMM.pathTrans, M₀_W, M₀_T, Finset.sum_const]

/-- The sign routine on one coordinate. -/
noncomputable def signRoutine : (Fin 1 → Fin 1 → Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ :=
  fun G _ _ => if 0 ≤ G 0 0 0 then 1 else -1

private theorem signRoutine_robust : IsRobustDecomposer signRoutine (1 / 2) 0 := by
  intro Vm lam G E hV hlam hE hG
  refine ⟨1, fun i => ?_⟩
  fin_cases i
  have hv : Vm 0 0 * Vm 0 0 = 1 := by
    have := congrFun (congrFun hV 0) 0
    simpa [Matrix.mul_apply] using this
  have hE0 : E ≤ lam 0 / 2 := by
    have := hE 0
    simp at this
    linarith
  have hb : |G 0 0 0 - Vm 0 0 * lam 0 * Vm 0 0 * Vm 0 0| ≤ E := by
    have := hG.2 ![1] ![1] ![1]
    simpa [dotProduct, tripleProduct] using this
  have hl := hlam 0
  refine ⟨by simp, ?_⟩
  rcases mul_self_eq_one_iff.mp hv with h | h
  · have hG0 : 0 ≤ G 0 0 0 := by
      rw [h] at hb
      have := (abs_le.mp hb).1
      nlinarith
    simp [signRoutine, hG0, h, dotProduct]
  · have hG0 : ¬ 0 ≤ G 0 0 0 := by
      rw [h] at hb
      have := (abs_le.mp hb).2
      intro h0
      nlinarith
    simp [signRoutine, hG0, h, dotProduct]

private theorem indep_const : iIndepFun (fun (_ : ℕ) (_ : Unit) => x₀) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have hm : ∀ i ∈ S, MeasurableSet ((fun _ : Unit => x₀) ⁻¹' sets i) :=
    fun i hi => measurable_const (hs i hi)
  rw [Measure.dirac_apply' _ (Finset.measurableSet_biInter S hm),
    Finset.prod_congr rfl (fun i hi => Measure.dirac_apply' _ (hm i hi))]
  classical
  simp [Set.indicator_apply, Finset.prod_boole]

private theorem hlaw_M₀ (i : ℕ) (x : ObsTriple Unit 1) :
    (Measure.dirac ()).real {_ω : Unit | (fun (_ : ℕ) (_ : Unit) => x₀) i _ω = x} = M₀.obsLaw x := by
  obtain rfl : x = x₀ := Subsingleton.elim _ _
  simp [obsLaw_M₀]

private theorem exists_of_forall_ge {B : ℝ} {P : ℕ → Prop} (h : ∀ N : ℕ, B ≤ N → P N) : ∃ N, P N :=
  ⟨⌈B⌉₊, h _ (Nat.le_ceil B)⟩

private theorem nonempty_of_real_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Set Ω}
    (h : 0 < P.real S) : S.Nonempty := by
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  simp [hS] at h

/-- `finiteSample` applied to `M₀`, the sign routine and the constant sample. -/
theorem finiteSample_M₀ :
    ∃ N : ℕ, ∃ _ω : Unit, ∀ Ohat : Unit → Matrix (Fin 1) (Fin 1) ℝ,
      M₀.IsAlgorithmOneOutput signRoutine (empiricalLaw (fun _ => x₀) N) Ohat →
        ∃ σ : Unit → Equiv.Perm (Fin 1), ∀ u,
          IsOpNormLE (M₀.O u - (Ohat u).submatrix id (σ u)) 1 ∧
            (u = M₀.root → IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun _ => x₀) N)
              (Ohat u) u (σ u i) - M₀.initLaw u i) 1) := by
  obtain ⟨C, hC, h⟩ := WantedExt.Biology.TreeHMMSpectralWanted.finiteSample (1 / 2) 0 (by norm_num)
  have key := h M₀ signRoutine signRoutine_robust 1 1 1 1 (1 / 2) 1 one_pos one_pos one_pos one_pos
    (by norm_num) (by norm_num) one_pos O_sing node_sing path_sing
    (fun u i => (nodeStateLaw_M₀ u i).ge) (Measure.dirac ()) (fun _ _ => x₀)
    (fun _ => measurable_const) indep_const hlaw_M₀
  obtain ⟨N, hN⟩ := exists_of_forall_ge key
  obtain ⟨ω, hω⟩ := nonempty_of_real_pos (lt_of_lt_of_le (by norm_num) hN)
  exact ⟨N, ω, fun Ohat hout => (hω Ohat hout).imp fun σ hσ u =>
    ⟨(hσ u).1, fun hu => ((hσ u).2.1 hu).1⟩⟩

end DomainsTest.Biology.Omics.TreeHMMSpectralAccuracy
