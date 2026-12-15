/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Strong consistency of finite positive hidden Markov models

Finite observation probabilities separate identifiable parameters. The proof uses a uniform
bound on the affinity of two finite observation distributions, by inserting unobserved gaps
before a distinguishing observation block. Compactness makes the comparison uniform over
parameters outside any fixed neighborhood of the true parameter.

## References

* [R. Douc, É. Moulines and T. Rydén, *Asymptotic properties of the maximum likelihood estimator
  in autoregressive models with Markov regime* (§4, stationary likelihood; §5, (A5) and
  Theorem 1)][doucmoulinesryden2004hmm]. The finite-block likelihood argument for the stationary
  likelihood in the present theorem is derived here.
-/

open Cslib.MachineLearning.Sequence
open Cslib.MachineLearning.Sequence.HiddenMarkov (forward likelihood_eq_sum_forward)
open Set

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.MachineLearning.Sequence.HiddenMarkov (HMM likelihood)

/-- **Finite hidden Markov model family.** On `r` hidden states and `K` symbols, over a parameter
set `Θ ⊆ ℝ^p`: transition weights `P θ`, emission weights `e θ` and initial weights `π θ`, which
may be any reals (all zero, for example). `HMMFamily.Regular` assumes that on `Θ` they are
positive transition and emission probabilities and a stationary initial probability vector,
continuous in `θ`. -/
structure HMMFamily (p r K : ℕ) where
  /-- The parameter set. -/
  Θ : Set (EuclideanSpace ℝ (Fin p))
  /-- Transition weights `P_θ(x, x')`; transition probabilities on `Θ` under `HMMFamily.Regular`. -/
  P : EuclideanSpace ℝ (Fin p) → Fin r → Fin r → ℝ
  /-- Emission weights `e_θ(x, y)`; emission probabilities on `Θ` under `HMMFamily.Regular`. -/
  e : EuclideanSpace ℝ (Fin p) → Fin r → Fin K → ℝ
  /-- Initial weights `π_θ(x)`; a stationary probability vector of `P_θ` on `Θ` under
  `HMMFamily.Regular`. -/
  π : EuclideanSpace ℝ (Fin p) → Fin r → ℝ

/-- The **standing assumptions**: `Θ` is nonempty and compact; on `Θ` the maps are continuous,
all transition and emission probabilities are positive, rows sum to `1`, and `π_θ` is a
stationary probability vector of `P_θ`. -/
structure HMMFamily.Regular {p r K : ℕ} (M : HMMFamily p r K) : Prop where
  /-- `Θ` is nonempty. -/
  nonempty : M.Θ.Nonempty
  /-- `Θ` is compact. -/
  compact : IsCompact M.Θ
  /-- `θ ↦ P_θ(x, x')` is continuous on `Θ`. -/
  contP : ∀ x x', ContinuousOn (fun θ => M.P θ x x') M.Θ
  /-- `θ ↦ e_θ(x, y)` is continuous on `Θ`. -/
  conte : ∀ x y, ContinuousOn (fun θ => M.e θ x y) M.Θ
  /-- `θ ↦ π_θ(x)` is continuous on `Θ`. -/
  contπ : ∀ x, ContinuousOn (fun θ => M.π θ x) M.Θ
  /-- Transition probabilities are positive on `Θ`. -/
  P_pos : ∀ θ ∈ M.Θ, ∀ x x', 0 < M.P θ x x'
  /-- Emission probabilities are positive on `Θ`. -/
  e_pos : ∀ θ ∈ M.Θ, ∀ x y, 0 < M.e θ x y
  /-- Transition rows sum to `1`. -/
  P_sum : ∀ θ ∈ M.Θ, ∀ x, ∑ x', M.P θ x x' = 1
  /-- Emission rows sum to `1`. -/
  e_sum : ∀ θ ∈ M.Θ, ∀ x, ∑ y, M.e θ x y = 1
  /-- `π_θ` is nonnegative. -/
  π_nonneg : ∀ θ ∈ M.Θ, ∀ x, 0 ≤ M.π θ x
  /-- `π_θ` has total mass `1`. -/
  π_sum : ∀ θ ∈ M.Θ, ∑ x, M.π θ x = 1
  /-- `π_θ` is stationary for `P_θ`. -/
  π_stationary : ∀ θ ∈ M.Θ, ∀ x', ∑ x, M.π θ x * M.P θ x x' = M.π θ x'

/-- The raw `HMM` structure built from the parameter weights `M.π θ`, `M.P θ`, and `M.e θ`. When
`M` is regular (`M.Regular`) and `θ ∈ M.Θ`, these weights are stochastic with stationary initial
law `M.π θ`, and `likelihood (M.toHMM θ) y n` is the stationary observation probability
`p̄_θ(y_0, …, y_n)`. -/
def HMMFamily.toHMM {p r K : ℕ} (M : HMMFamily p r K) (θ : EuclideanSpace ℝ (Fin p)) :
    HMM (Fin r) (Fin K) ℝ where
  init := M.π θ
  trans := M.P θ
  emit := M.e θ

/-- Cylinder-measure identity equating the real-valued cylinder measures
`Q.real {ω | ∀ i : Fin (n + 1), ω i = y i}` to `likelihood (M.toHMM θ) y n` for every `n` and
every sequence `y`. When `M` is regular (`M.Regular`), `θ ∈ M.Θ`, and `Q` is a probability
measure, this expresses that `Q` is the stationary observation law of `θ`. -/
def HMMFamily.IsObsLaw {p r K : ℕ} (M : HMMFamily p r K) (θ : EuclideanSpace ℝ (Fin p))
    (Q : Measure (ℕ → Fin K)) : Prop :=
  ∀ (n : ℕ) (y : ℕ → Fin K),
    Q.real {ω | ∀ i : Fin (n + 1), ω i = y i} = likelihood (M.toHMM θ) y n

/-- Raw likelihood equality: `likelihood (M.toHMM θ) y n = likelihood (M.toHMM θ') y n` for every
`n` and every observation sequence `y`. When `M` is regular (`M.Regular`) and `θ, θ' ∈ M.Θ`, this
expresses equality of the stationary observation laws of `θ` and `θ'`. -/
def HMMFamily.Equiv {p r K : ℕ} (M : HMMFamily p r K) (θ θ' : EuclideanSpace ℝ (Fin p)) :
    Prop :=
  ∀ (n : ℕ) (y : ℕ → Fin K), likelihood (M.toHMM θ) y n = likelihood (M.toHMM θ') y n

/-- **Log-likelihood.** `𝓛_n(θ) = log p̄_θ(Y_0, …, Y_n)` of the first `n + 1` observations, the
logarithm of `likelihood (M.toHMM θ) ω n`. `Real.log` sends `0` to `0` (not `-∞`) and `x < 0` to
`log |x|`; on `Θ` under `HMMFamily.Regular` the likelihood is positive. -/
noncomputable def HMMFamily.logLik {p r K : ℕ} (M : HMMFamily p r K)
    (θ : EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : ℕ → Fin K) : ℝ :=
  Real.log (likelihood (M.toHMM θ) ω n)

/-- **Maximum likelihood estimator.** Each `θhat n` depends only on the first `n + 1`
observations (two observation sequences that agree up to index `n` get the same estimate), is
measurable, takes values in `Θ`, and maximizes `𝓛_n` over `Θ`. -/
def HMMFamily.IsMLE {p r K : ℕ} (M : HMMFamily p r K)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ n, (∀ ω ω' : ℕ → Fin K, (∀ i ≤ n, ω i = ω' i) → θhat n ω = θhat n ω') ∧
    Measurable (θhat n) ∧ ∀ ω, θhat n ω ∈ M.Θ ∧
      ∀ θ ∈ M.Θ, M.logLik θ n ω ≤ M.logLik (θhat n ω) n ω


section FiniteWords

open HiddenMarkovLaw (Normalized extend extend_snoc_apply)

private abbrev Weights (S : Type*) := S → ℝ
private abbrev Word (O : Type*) (n : ℕ) := Fin n → O

variable {S O : Type*} [Fintype S] [Fintype O]

private def ProbVec (a : Weights S) : Prop :=
  (∀ s, 0 ≤ a s) ∧ ∑ s, a s = 1

private noncomputable def predict (h : HMM S O ℝ) : Weights S →ₗ[ℝ] Weights S where
  toFun a j := ∑ i, a i * h.trans i j
  map_add' a b := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    change (∑ i, (c * a i) * h.trans i j) = c * ∑ i, a i * h.trans i j
    simp only [Finset.mul_sum, mul_assoc]

private noncomputable def emitStep (h : HMM S O ℝ) (y : O) : Weights S →ₗ[ℝ] Weights S where
  toFun a j := predict h a j * h.emit j y
  map_add' a b := by
    funext j
    change predict h (a + b) j * _ = predict h a j * _ + predict h b j * _
    rw [map_add, Pi.add_apply, add_mul]
  map_smul' c a := by
    funext j
    change predict h (c • a) j * _ = c * (predict h a j * _)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private noncomputable def walk (h : HMM S O ℝ) : List O → Weights S →ₗ[ℝ] Weights S
  | [] => LinearMap.id
  | y :: ys => (walk h ys).comp (emitStep h y)

private noncomputable def wordState (h : HMM S O ℝ) {n : ℕ} (w : Word O n) :=
  walk h (List.ofFn w)

private noncomputable def likelihoodWord (h : HMM S O ℝ) (a : Weights S)
    {n : ℕ} (w : Word O n) : ℝ := ∑ j, wordState h w a j

omit [Fintype O] in
private theorem walk_append (h : HMM S O ℝ) (x y : List O) :
    walk h (x ++ y) = (walk h y).comp (walk h x) := by
  induction x with
  | nil => simp [walk]
  | cons w x ih => simp only [List.cons_append, walk, ih, LinearMap.comp_assoc]

omit [Fintype O] in
private theorem wordState_append (h : HMM S O ℝ) {m n : ℕ} (x : Word O m) (y : Word O n)
    (a : Weights S) : wordState h (Fin.append x y) a = wordState h y (wordState h x a) := by
  unfold wordState
  rw [List.ofFn_add]
  simp only [Fin.append_right, Fin.append_left', walk_append, LinearMap.comp_apply]

omit [Fintype O] in
private theorem wordState_snoc (h : HMM S O ℝ) {n : ℕ} (x : Word O n) (y : O)
    (a : Weights S) : wordState h (Fin.snoc x y) a = emitStep h y (wordState h x a) := by
  unfold wordState
  rw [List.ofFn_succ', List.concat_eq_append, walk_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, walk, LinearMap.comp_apply, LinearMap.id_apply]

private theorem predict_mono (h : HMM S O ℝ) (hN : Normalized h) {a b : Weights S}
    (hab : a ≤ b) : predict h a ≤ predict h b := by
  intro j
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hab i) (hN.trans_nonneg i j)

private theorem predict_nonneg (h : HMM S O ℝ) (hN : Normalized h) {a : Weights S}
    (ha : 0 ≤ a) : 0 ≤ predict h a := by
  simpa only [map_zero] using predict_mono h hN ha

private theorem emitStep_mono (h : HMM S O ℝ) (hN : Normalized h) (y : O) {a b : Weights S}
    (hab : a ≤ b) : emitStep h y a ≤ emitStep h y b :=
  fun j => mul_le_mul_of_nonneg_right (predict_mono h hN hab j) (hN.emit_nonneg j y)

private theorem walk_mono (h : HMM S O ℝ) (hN : Normalized h) {a b : Weights S}
    (hab : a ≤ b) (ys : List O) : walk h ys a ≤ walk h ys b := by
  induction ys generalizing a b with
  | nil => exact hab
  | cons y ys ih => exact ih (emitStep_mono h hN y hab)

private theorem wordState_nonneg (h : HMM S O ℝ) (hN : Normalized h) {a : Weights S}
    (ha : 0 ≤ a) {n : ℕ} (w : Word O n) : 0 ≤ wordState h w a := by
  simpa only [wordState, map_zero] using walk_mono h hN ha (List.ofFn w)

private theorem likelihoodWord_nonneg (h : HMM S O ℝ) (hN : Normalized h)
    {a : Weights S} (ha : 0 ≤ a) {n : ℕ} (w : Word O n) : 0 ≤ likelihoodWord h a w :=
  Finset.sum_nonneg fun j _ => wordState_nonneg h hN ha w j

omit [Fintype O] in
private theorem likelihoodWord_scale (h : HMM S O ℝ) (c : ℝ) (a : Weights S)
    {n : ℕ} (w : Word O n) : likelihoodWord h (c • a) w = c * likelihoodWord h a w := by
  unfold likelihoodWord
  rw [map_smul, Finset.mul_sum]
  rfl

private theorem predict_sum (h : HMM S O ℝ) (hN : Normalized h) (a : Weights S) :
    ∑ j, predict h a j = ∑ j, a j := by
  change (∑ j, ∑ i, a i * h.trans i j) = _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hN.trans_sum, mul_one]

private theorem predict_prob (h : HMM S O ℝ) (hN : Normalized h) {a : Weights S}
    (ha : ProbVec a) : ProbVec (predict h a) :=
  ⟨predict_nonneg h hN ha.1, (predict_sum h hN a).trans ha.2⟩

private theorem sum_append {m n : ℕ} {E : Type*} [AddCommMonoid E]
    (f : Word O (m + n) → E) :
    ∑ z, f z = ∑ x : Word O m, ∑ y : Word O n, f (Fin.append x y) := by
  rw [← (Fin.appendEquiv (α := O) m n).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sum_snoc_word {n : ℕ} {E : Type*} [AddCommMonoid E] (f : Word O (n + 1) → E) :
    ∑ z, f z = ∑ x : Word O n, ∑ y : O, f (Fin.snoc x y) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => O).sum_comp, Fintype.sum_prod_type_right]
  rfl

private theorem pred_iter_sum_state (h : HMM S O ℝ) (hN : Normalized h) (a : Weights S)
    (n : ℕ) : (∑ w : Word O n, wordState h w a) = (predict h)^[n] a := by
  induction n with
  | zero =>
    let : Unique (Word O 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    simp [wordState, walk]
  | succ n ih =>
    rw [sum_snoc_word, Function.iterate_succ_apply', ← ih, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    funext j
    simp only [wordState_snoc, Finset.sum_apply]
    change (∑ y, predict h (wordState h w a) j * h.emit j y) = _
    rw [← Finset.mul_sum, hN.emit_sum j, mul_one]

private theorem pred_iter_prob (h : HMM S O ℝ) (hN : Normalized h) {a : Weights S}
    (ha : ProbVec a) (n : ℕ) : ProbVec ((predict h)^[n] a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact predict_prob h hN ih

private theorem sum_likelihoodWord (h : HMM S O ℝ) (hN : Normalized h) {a : Weights S}
    (ha : ProbVec a) (n : ℕ) : ∑ w : Word O n, likelihoodWord h a w = 1 := by
  unfold likelihoodWord
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (∑ w : Word O n, wordState h w a) j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_apply]
    _ = 1 := by
      rw [pred_iter_sum_state h hN]
      exact (pred_iter_prob h hN ha n).2

private theorem sum_prefix_likelihood (h : HMM S O ℝ) (hN : Normalized h) (a : Weights S)
    (m : ℕ) {k : ℕ} (w : Word O k) :
    ∑ z : Word O m, likelihoodWord h a (Fin.append z w) =
      likelihoodWord h ((predict h)^[m] a) w := by
  unfold likelihoodWord
  simp_rw [wordState_append]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_apply, ← map_sum, pred_iter_sum_state h hN]

omit [Fintype O] in
private theorem wordState_stream (h : HMM S O ℝ) (x : ℕ → O) (hπ : predict h h.init = h.init)
    (n : ℕ) : wordState h (fun i : Fin (n + 1) => x i) h.init = forward h x n := by
  induction n with
  | zero =>
    funext j
    change (predict h h.init j) * h.emit j (x 0) = h.init j * h.emit j (x 0)
    rw [hπ]
  | succ n ih =>
    have he : (fun i : Fin (n + 1 + 1) => x i) =
        Fin.snoc (fun i : Fin (n + 1) => x i) (x (n + 1)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.val_last]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
    rw [he, wordState_snoc, ih]
    rfl

omit [Fintype O] in
private theorem likelihoodWord_stream (h : HMM S O ℝ) (x : ℕ → O)
    (hπ : predict h h.init = h.init) (n : ℕ) :
    likelihoodWord h h.init (fun i : Fin (n + 1) => x i) = likelihood h x n := by
  rw [likelihoodWord, wordState_stream h x hπ n, likelihood_eq_sum_forward]

end FiniteWords

section Mixing

open HiddenMarkovLaw (Normalized)
variable {S O : Type*} [Fintype S] [Fintype O]

private theorem probVec_le_one {a : Weights S} (ha : ProbVec a) (j : S) : a j ≤ 1 := by
  rw [← ha.2]
  exact Finset.single_le_sum (fun i _ => ha.1 i) (Finset.mem_univ j)

private theorem probVec_div {a : Weights S} (ha : 0 ≤ a) (hp : 0 < ∑ j, a j) :
    ProbVec ((∑ j, a j)⁻¹ • a) := by
  refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hp.le) (ha j), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hp.ne']

private theorem likelihoodWord_le_one (h : HMM S O ℝ) (hN : Normalized h)
    {a : Weights S} (ha : ProbVec a) {n : ℕ} (w : Word O n) : likelihoodWord h a w ≤ 1 := by
  rw [← sum_likelihoodWord h hN ha n]
  exact Finset.single_le_sum (fun w _ => likelihoodWord_nonneg h hN ha.1 w) (Finset.mem_univ w)

private theorem likelihoodWord_pos [Nonempty S] (h : HMM S O ℝ) (hN : Normalized h)
    (hP : ∀ i j, 0 < h.trans i j) (he : ∀ j y, 0 < h.emit j y)
    {a : Weights S} (ha : ProbVec a) {n : ℕ} (w : Word O n) : 0 < likelihoodWord h a w := by
  have hp {b : Weights S} (hb : 0 ≤ b) (hm : 0 < ∑ i, b i) (y : O) :
      ∀ j, 0 < emitStep h y b j := by
    intro j
    have he : ∃ i, 0 < b i := by
      by_contra! hb'
      exact hm.not_ge (Finset.sum_nonpos fun i _ => hb' i)
    obtain ⟨i, hi⟩ := he
    change 0 < (∑ i, b i * h.trans i j) * h.emit j y
    exact mul_pos (Finset.sum_pos' (fun k _ => mul_nonneg (hb k) (hN.trans_nonneg k j))
      ⟨i, Finset.mem_univ _, mul_pos hi (hP i j)⟩) (he j y)
  have hwn (ys : List O) {b : Weights S} (hb : 0 ≤ b) (hm : 0 < ∑ i, b i) :
      0 < ∑ i, walk h ys b i := by
    induction ys generalizing b with
    | nil => exact hm
    | cons y ys ih =>
      change 0 < ∑ i, walk h ys (emitStep h y b) i
      exact ih (fun i => (hp hb hm y i).le)
        (Finset.sum_pos (fun i _ => hp hb hm y i) Finset.univ_nonempty)
  have haS : 0 < ∑ i, a i := ha.2 ▸ zero_lt_one
  exact hwn (List.ofFn w) ha.1 haS

private noncomputable def residual (h : HMM S O ℝ) (δ : ℝ) : HMM S O ℝ :=
  { h with trans := fun i j => (h.trans i j - δ * h.init j) / (1 - δ) }

private theorem residual_normalized (h : HMM S O ℝ) (hN : Normalized h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hP : ∀ i j, δ ≤ h.trans i j) :
    Normalized (residual h δ) := by
  have hπ : ProbVec h.init := ⟨hN.init_nonneg, hN.init_sum⟩
  refine ⟨hN.init_nonneg, hN.init_sum, ?_, ?_, hN.emit_nonneg, hN.emit_sum⟩
  · intro i j
    apply div_nonneg _ (sub_pos.mpr hδ1).le
    exact sub_nonneg.mpr ((mul_le_of_le_one_right hδ (probVec_le_one hπ j)).trans (hP i j))
  · intro i
    change (∑ j, (h.trans i j - δ * h.init j) / (1 - δ)) = 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hN.trans_sum, hN.init_sum,
      mul_one, div_self (sub_ne_zero.mpr hδ1.ne')]

omit [Fintype O] in
private theorem predict_split (h : HMM S O ℝ) {δ : ℝ} (hδ : δ < 1)
    {a : Weights S} (ha : ProbVec a) :
    predict h a = δ • h.init + (1 - δ) • predict (residual h δ) a := by
  funext j
  change (∑ i, a i * h.trans i j) = δ * h.init j + (1 - δ) *
    ∑ i, a i * ((h.trans i j - δ * h.init j) / (1 - δ))
  rw [Finset.mul_sum]
  have hs (i : S) : (1 - δ) * (a i * ((h.trans i j - δ * h.init j) / (1 - δ))) =
      a i * h.trans i j - a i * (δ * h.init j) := by
    field_simp [sub_ne_zero.mpr hδ.ne']
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha.2, one_mul, add_sub_cancel]

private theorem forget_init (h : HMM S O ℝ) (hN : Normalized h)
    (hπ : predict h h.init = h.init) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hP : ∀ i j, δ ≤ h.trans i j) {a : Weights S} (ha : ProbVec a) (m : ℕ) :
    ∃ b : Weights S, ProbVec b ∧
      (predict h)^[m] a = (1 - (1 - δ) ^ m) • h.init + (1 - δ) ^ m • b := by
  induction m with
  | zero => exact ⟨a, ha, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb, he⟩ := ih
    let v := predict (residual h δ) b
    refine ⟨v, predict_prob _ (residual_normalized h hN hδ hδ1 hP) hb, ?_⟩
    rw [Function.iterate_succ_apply', he, map_add, map_smul, map_smul, hπ, predict_split h hδ1 hb]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ]
    ring

omit [Fintype O] in
private theorem likelihoodWord_add (h : HMM S O ℝ) (a b : Weights S)
    {n : ℕ} (w : Word O n) : likelihoodWord h (a + b) w =
      likelihoodWord h a w + likelihoodWord h b w := by
  simp only [likelihoodWord, map_add, Pi.add_apply, Finset.sum_add_distrib]

private theorem likelihoodWord_forget (h : HMM S O ℝ) (hN : Normalized h)
    (hπ : predict h h.init = h.init) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hP : ∀ i j, δ ≤ h.trans i j) {a : Weights S} (ha : ProbVec a) (m : ℕ)
    {k : ℕ} (w : Word O k) :
    |(∑ z : Word O m, likelihoodWord h a (Fin.append z w)) - likelihoodWord h h.init w| ≤
      (1 - δ) ^ m := by
  obtain ⟨b, hb, he⟩ := forget_init h hN hπ hδ hδ1 hP ha m
  rw [sum_prefix_likelihood h hN, he, likelihoodWord_add,
    likelihoodWord_scale, likelihoodWord_scale]
  have hpb := likelihoodWord_le_one h hN hb w
  have hp := likelihoodWord_le_one h hN (⟨hN.init_nonneg, hN.init_sum⟩ : ProbVec h.init) w
  have h0b := likelihoodWord_nonneg h hN hb.1 w
  have h0 := likelihoodWord_nonneg h hN hN.init_nonneg w
  have hq : 0 ≤ (1 - δ) ^ m := pow_nonneg (sub_pos.mpr hδ1).le _
  rw [show (1 - (1 - δ) ^ m) * likelihoodWord h h.init w +
      (1 - δ) ^ m * likelihoodWord h b w - likelihoodWord h h.init w =
      (1 - δ) ^ m * (likelihoodWord h b w - likelihoodWord h h.init w) by ring,
      abs_mul, abs_of_nonneg hq]
  exact mul_le_of_le_one_right hq (abs_le.mpr ⟨by linarith, by linarith⟩)

end Mixing

section Affinity

open HiddenMarkovLaw (Normalized)
variable {S O : Type*} [Fintype S] [Fintype O]

private noncomputable def affinity {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

private theorem sqrt_sum_bound {X : Type*} (E : Finset X) (p q : X → ℝ)
    (hp : ∀ x ∈ E, 0 ≤ p x) (hq : ∀ x ∈ E, 0 ≤ q x) :
    (∑ x ∈ E, Real.sqrt (p x * q x)) ≤ Real.sqrt ((∑ x ∈ E, p x) * ∑ x ∈ E, q x) := by
  have hs : 0 ≤ ∑ x ∈ E, Real.sqrt (p x * q x) :=
    Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E hp hq
    (r := fun x => Real.sqrt (p x * q x)) (fun x hx =>
      (Real.sq_sqrt (mul_nonneg (hp x hx) (hq x hx))).le)
  rw [← Real.sqrt_sq hs]
  exact Real.sqrt_le_sqrt h

private theorem affinity_le_one {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ProbVec p) (hq : ProbVec q) : affinity p q ≤ 1 := by
  unfold affinity
  simpa only [hp.2, hq.2, mul_one, Real.sqrt_one] using
    sqrt_sum_bound Finset.univ p q (fun x _ => hp.1 x) (fun x _ => hq.1 x)

private theorem binary_affinity_gap {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (x * y) + Real.sqrt ((1 - x) * (1 - y)) ≤ 1 - (x - y) ^ 2 / 8 := by
  have hx' := Real.sq_sqrt hx.1
  have hy' := Real.sq_sqrt hy.1
  have hxc := Real.sq_sqrt (sub_nonneg.mpr hx.2)
  have hyc := Real.sq_sqrt (sub_nonneg.mpr hy.2)
  have hx1 : Real.sqrt x ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx.2
  have hy1 : Real.sqrt y ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hy.2
  have hadd : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 - (Real.sqrt x + Real.sqrt y)),
      mul_nonneg (show 0 ≤ 2 - (Real.sqrt x + Real.sqrt y) by linarith)
        (show 0 ≤ 2 + (Real.sqrt x + Real.sqrt y) by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hadd (sq_nonneg (Real.sqrt x - Real.sqrt y))
  have he : (x - y) ^ 2 = (Real.sqrt x - Real.sqrt y)^2 * (Real.sqrt x + Real.sqrt y)^2 := by
    calc
      _ = (Real.sqrt x ^ 2 - Real.sqrt y ^ 2)^2 := by rw [hx', hy']
      _ = _ := by ring
  rw [← he] at hmul
  rw [Real.sqrt_mul hx.1, Real.sqrt_mul (sub_nonneg.mpr hx.2)]
  nlinarith [sq_nonneg (Real.sqrt (1 - x) - Real.sqrt (1 - y))]

private theorem affinity_filter_le {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ProbVec p) (hq : ProbVec q) (E : Finset X) :
    affinity p q ≤ 1 - ((∑ x ∈ E, p x) - ∑ x ∈ E, q x) ^ 2 / 8 := by
  classical
  let Ec := Finset.univ \ E
  have hsplit (f : X → ℝ) : (∑ x ∈ E, f x) + (∑ x ∈ Ec, f x) = ∑ x, f x := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
  have hpE : ∑ x ∈ Ec, p x = 1 - ∑ x ∈ E, p x := by linarith [hsplit p, hp.2]
  have hqE : ∑ x ∈ Ec, q x = 1 - ∑ x ∈ E, q x := by linarith [hsplit q, hq.2]
  have hp' : (∑ x ∈ E, p x) ∈ Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg fun x _ => hp.1 x,
    by linarith [hsplit p, hp.2, Finset.sum_nonneg (s := Ec) fun x _ => hp.1 x]⟩
  have hq' : (∑ x ∈ E, q x) ∈ Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg fun x _ => hq.1 x,
    by linarith [hsplit q, hq.2, Finset.sum_nonneg (s := Ec) fun x _ => hq.1 x]⟩
  unfold affinity
  rw [← hsplit]
  refine (add_le_add (sqrt_sum_bound E p q (fun x _ => hp.1 x) (fun x _ => hq.1 x))
    (sqrt_sum_bound Ec p q (fun x _ => hp.1 x) (fun x _ => hq.1 x))).trans ?_
  rw [hpE, hqE]
  exact binary_affinity_gap hp' hq'

open Classical in
private theorem suffix_mass (h : HMM S O ℝ) (a : Weights S) {k : ℕ} (w : Word O k) (m : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Word O (m + k) => (fun i => z (Fin.natAdd m i)) = w),
      likelihoodWord h a z) = ∑ v : Word O m, likelihoodWord h a (Fin.append v w) := by
  classical
  rw [Finset.sum_filter, sum_append]
  simp only [Fin.append_right, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem padded_affinity_le (h g : HMM S O ℝ) (hh : Normalized h) (hg : Normalized g)
    (hπ : predict h h.init = h.init) (gπ : predict g g.init = g.init)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hP : ∀ i j, δ ≤ h.trans i j) (gP : ∀ i j, δ ≤ g.trans i j)
    {k : ℕ} (w : Word O k) (m : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hsep : d + 2 * (1 - δ) ^ m ≤ |likelihoodWord h h.init w - likelihoodWord g g.init w|)
    {a b : Weights S} (ha : ProbVec a) (hb : ProbVec b) :
    affinity (fun z : Word O (m + k) => likelihoodWord h a z) (likelihoodWord g b) ≤
      1 - d ^ 2 / 8 := by
  classical
  let E := Finset.univ.filter (fun z : Word O (m + k) => (fun i => z (Fin.natAdd m i)) = w)
  have hp : ProbVec (fun z : Word O (m + k) => likelihoodWord h a z) :=
    ⟨fun z => likelihoodWord_nonneg h hh ha.1 z, sum_likelihoodWord h hh ha _⟩
  have hq : ProbVec (fun z : Word O (m + k) => likelihoodWord g b z) :=
    ⟨fun z => likelihoodWord_nonneg g hg hb.1 z, sum_likelihoodWord g hg hb _⟩
  refine (affinity_filter_le hp hq E).trans ?_
  let p := ∑ z ∈ E, likelihoodWord h a z
  let q := ∑ z ∈ E, likelihoodWord g b z
  have hpa : |p - likelihoodWord h h.init w| ≤ (1 - δ) ^ m := by
    dsimp only [p, E]
    rw [suffix_mass h a w m]
    exact likelihoodWord_forget h hh hπ hδ hδ1 hP ha m w
  have hqa : |q - likelihoodWord g g.init w| ≤ (1 - δ) ^ m := by
    dsimp only [q, E]
    rw [suffix_mass g b w m]
    exact likelihoodWord_forget g hg gπ hδ hδ1 gP hb m w
  have hpq : d ≤ |p - q| := by
    have H := abs_add_le (likelihoodWord h h.init w - p) (p - q)
    have G := abs_add_le ((likelihoodWord h h.init w - p) + (p - q))
      (q - likelihoodWord g g.init w)
    rw [abs_sub_comm (likelihoodWord h h.init w) p] at H
    rw [show likelihoodWord h h.init w - p + (p - q) + (q - likelihoodWord g g.init w) =
      likelihoodWord h h.init w - likelihoodWord g g.init w by ring] at G
    linarith
  have hs : d ^ 2 ≤ (p - q)^2 := by
    rw [← sq_abs (p - q)]
    exact pow_le_pow_left₀ hd hpq _
  dsimp only [p, q] at hs
  linarith

end Affinity

section Exponential

open HiddenMarkovLaw (Normalized)
variable {S O : Type*} [Fintype S] [Fintype O] [Nonempty S]

omit [Fintype O] [Nonempty S] in
private theorem likelihoodWord_append_factor (h : HMM S O ℝ) {a : Weights S}
    {m n : ℕ} (u : Word O m) (v : Word O n) (hp : 0 < likelihoodWord h a u) :
    likelihoodWord h a (Fin.append u v) = likelihoodWord h a u *
      likelihoodWord h ((likelihoodWord h a u)⁻¹ • wordState h u a) v := by
  rw [likelihoodWord_scale, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  simp only [likelihoodWord, wordState_append]

private theorem affinity_append_le (h g : HMM S O ℝ) (hh : Normalized h) (hg : Normalized g)
    (hP : ∀ i j, 0 < h.trans i j) (gP : ∀ i j, 0 < g.trans i j)
    (he : ∀ i y, 0 < h.emit i y) (ge : ∀ i y, 0 < g.emit i y)
    {a b : Weights S} (ha : ProbVec a) (hb : ProbVec b) (m n : ℕ) {ρ : ℝ}
    (hρ : ∀ u v : Weights S, ProbVec u → ProbVec v →
      affinity (fun w : Word O n => likelihoodWord h u w) (likelihoodWord g v) ≤ ρ) :
    affinity (fun w : Word O (m + n) => likelihoodWord h a w) (likelihoodWord g b) ≤
      affinity (fun w : Word O m => likelihoodWord h a w) (likelihoodWord g b) * ρ := by
  rw [affinity, sum_append, affinity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  let p := likelihoodWord h a u
  let q := likelihoodWord g b u
  have hp : 0 < p := likelihoodWord_pos h hh hP he ha u
  have hq : 0 < q := likelihoodWord_pos g hg gP ge hb u
  let au := p⁻¹ • wordState h u a
  let bu := q⁻¹ • wordState g u b
  have hau : ProbVec au := probVec_div (wordState_nonneg h hh ha.1 u) hp
  have hbu : ProbVec bu := probVec_div (wordState_nonneg g hg hb.1 u) hq
  have hfact (v : Word O n) :
      Real.sqrt (likelihoodWord h a (Fin.append u v) * likelihoodWord g b (Fin.append u v)) =
        Real.sqrt (p * q) * Real.sqrt (likelihoodWord h au v * likelihoodWord g bu v) := by
    rw [likelihoodWord_append_factor h u v hp, likelihoodWord_append_factor g u v hq]
    change Real.sqrt ((p * likelihoodWord h au v) * (q * likelihoodWord g bu v)) = _
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hp.le hq.le)]
  simp_rw [hfact, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hρ au bu hau hbu) (Real.sqrt_nonneg _)

omit [Fintype S] [Fintype O] in
private theorem positive_transition_minorant [Finite S] (h g : HMM S O ℝ)
    (hp : ∀ i j, 0 < h.trans i j) (gp : ∀ i j, 0 < g.trans i j) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (∀ i j, δ ≤ h.trans i j) ∧ (∀ i j, δ ≤ g.trans i j) := by
  let : Fintype S := Fintype.ofFinite S
  let f (p : S × S) := min (h.trans p.1 p.2) (g.trans p.1 p.2)
  obtain ⟨p, _, hpmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let δ := min (1 / 2) (f p)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (hp p.1 p.2) (gp p.1 p.2))
  have hmin (i j : S) : δ ≤ f (i, j) :=
    (min_le_right _ _).trans (hpmin (i, j) (Finset.mem_univ _))
  exact ⟨δ, hδ, (min_le_left _ _).trans_lt (by norm_num),
    fun i j => (hmin i j).trans (min_le_left _ _), fun i j => (hmin i j).trans (min_le_right _ _)⟩

private theorem stationary_affinity_decay (h g : HMM S O ℝ) (hh : Normalized h) (hg : Normalized g)
    (hP : ∀ i j, 0 < h.trans i j) (gP : ∀ i j, 0 < g.trans i j)
    (he : ∀ i y, 0 < h.emit i y) (ge : ∀ i y, 0 < g.emit i y)
    (hπ : predict h h.init = h.init) (gπ : predict g g.init = g.init)
    {k : ℕ} (hk : 0 < k) (w : Word O k)
    (hs : likelihoodWord h h.init w ≠ likelihoodWord g g.init w) :
    ∃ B σ : ℝ, 0 < B ∧ 0 < σ ∧ σ < 1 ∧ ∀ n,
      affinity (fun v : Word O n => likelihoodWord h h.init v) (likelihoodWord g g.init) ≤
        B * σ ^ n := by
  let D := |likelihoodWord h h.init w - likelihoodWord g g.init w|
  have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hs)
  have ha : ProbVec h.init := ⟨hh.init_nonneg, hh.init_sum⟩
  have hb : ProbVec g.init := ⟨hg.init_nonneg, hg.init_sum⟩
  have hD1 : D ≤ 1 := by
    apply abs_le.mpr
    constructor
    · linarith [likelihoodWord_le_one g hg hb w, likelihoodWord_nonneg h hh ha.1 w]
    · linarith [likelihoodWord_le_one h hh ha w, likelihoodWord_nonneg g hg hb.1 w]
  obtain ⟨δ, hδ, hδ1, hδh, hδg⟩ := positive_transition_minorant h g hP gP
  have hlim : Tendsto (fun n : ℕ => (1 - δ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (show 0 < D / 4 by linarith))).exists
  have hm' : (1 - δ) ^ m < D / 4 := hm
  let L := m + k
  have hL : 0 < L := by dsimp [L]; omega
  let ρ := 1 - (D / 2) ^ 2 / 8
  have hρ0 : 0 < ρ := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ D / 2 by linarith)
      (show D / 2 ≤ (1 : ℝ) / 2 by linarith) 2
    dsimp only [ρ]
    linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith [sq_pos_of_pos (show 0 < D / 2 by linarith)]
  let A (n : ℕ) :=
    affinity (fun v : Word O n => likelihoodWord h h.init v) (likelihoodWord g g.init)
  have hstep (n : ℕ) : A (n + L) ≤ A n * ρ :=
    affinity_append_le h g hh hg hP gP he ge ha hb n L (fun _ _ hu hv =>
      padded_affinity_le h g hh hg hπ gπ hδ.le hδ1 hδh hδg w m (by linarith)
        (show D / 2 + 2 * (1 - δ) ^ m ≤ D by linarith) hu hv)
  have hrest (m t : ℕ) : A (m + t) ≤ A m := by
    simpa only [mul_one] using affinity_append_le h g hh hg hP gP he ge ha hb m t
      (ρ := 1) (fun u v hu hv => affinity_le_one
        ⟨fun w => likelihoodWord_nonneg h hh hu.1 w, sum_likelihoodWord h hh hu t⟩
        ⟨fun w => likelihoodWord_nonneg g hg hv.1 w, sum_likelihoodWord g hg hv t⟩)
  have hblocks (j : ℕ) : A (L * j) ≤ ρ ^ j := by
    induction j with
    | zero =>
      simpa only [mul_zero, pow_zero] using affinity_le_one
        (p := fun v : Word O 0 => likelihoodWord h h.init v) (q := likelihoodWord g g.init)
        ⟨fun w => likelihoodWord_nonneg h hh ha.1 w, sum_likelihoodWord h hh ha 0⟩
        ⟨fun w => likelihoodWord_nonneg g hg hb.1 w, sum_likelihoodWord g hg hb 0⟩
    | succ j ih =>
      rw [Nat.mul_succ, pow_succ]
      exact (hstep _).trans (mul_le_mul_of_nonneg_right ih hρ0.le)
  let σ : ℝ := ρ ^ ((L : ℝ)⁻¹)
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hρ0 _
  have hσ1 : σ < 1 := Real.rpow_lt_one hρ0.le hρ1 (inv_pos.mpr (by exact_mod_cast hL))
  have hσL : σ ^ L = ρ := Real.rpow_inv_natCast_pow hρ0.le hL.ne'
  refine ⟨ρ⁻¹, σ, inv_pos.mpr hρ0, hσ0, hσ1, fun n => ?_⟩
  have hn : n ≤ L * (n / L + 1) := by
    rw [Nat.mul_succ]
    exact (Nat.div_add_mod n L).symm.trans_le
      (Nat.add_le_add_left (Nat.mod_lt n hL).le _)
  have hpow : ρ ^ (n / L + 1) ≤ σ ^ n := by
    rw [← hσL, ← pow_mul]
    exact pow_le_pow_of_le_one hσ0.le hσ1.le hn
  have hA : A n ≤ ρ ^ (n / L) := by
    calc
      _ = A (L * (n / L) + n % L) := congrArg A (Nat.div_add_mod n L).symm
      _ ≤ A (L * (n / L)) := hrest _ _
      _ ≤ _ := hblocks _
  calc
    A n ≤ ρ ^ (n / L) := hA
    _ = ρ⁻¹ * ρ ^ (n / L + 1) := by
      rw [pow_succ, mul_left_comm, inv_mul_cancel₀ hρ0.ne', mul_one]
    _ ≤ ρ⁻¹ * σ ^ n := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hρ0.le)

end Exponential

section LikelihoodGeometry

open HiddenMarkovLaw (Normalized extend)
open scoped ENNReal

variable {p r K : ℕ} (M : HMMFamily p r K)

private theorem normalized_family (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    Normalized (M.toHMM θ) :=
  ⟨hM.π_nonneg θ hθ, hM.π_sum θ hθ, fun i j => (hM.P_pos θ hθ i j).le,
    hM.P_sum θ hθ, fun i j => (hM.e_pos θ hθ i j).le, hM.e_sum θ hθ⟩

private theorem family_stationary (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ M.Θ) : predict (M.toHMM θ) (M.π θ) = M.π θ :=
  funext (hM.π_stationary θ hθ)

private theorem init_pos (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (j : Fin r) : 0 < M.π θ j := by
  have hi : ∃ i, 0 < M.π θ i := by
    by_contra! h
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [hM.π_sum θ hθ] at hle
    exact zero_lt_one.not_ge hle
  obtain ⟨i, hi⟩ := hi
  rw [← hM.π_stationary θ hθ j]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hM.π_nonneg θ hθ k) (hM.P_pos θ hθ k j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hM.P_pos θ hθ i j)⟩

private theorem nonempty_states (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    Nonempty (Fin r) := by
  by_contra! hempty
  have h := hM.π_sum θ hθ
  simp at h

open Cslib.MachineLearning.Sequence.HiddenMarkov (pathProb)

private theorem local_weights (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {C : ℝ} (hC : 1 < C) :
    ∃ U : Set (EuclideanSpace ℝ (Fin p)), IsOpen U ∧ θ ∈ U ∧
      ∀ z ∈ U ∩ M.Θ,
        (∀ i j, M.P z i j ≤ C * M.P θ i j) ∧
        (∀ i y, M.e z i y ≤ C * M.e θ i y) ∧
        ∀ i, M.π z i ≤ C * M.π θ i := by
  have hev {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ContinuousOn f M.Θ)
      (hpos : 0 < f θ) : ∀ᶠ z in 𝓝[M.Θ] θ, f z ≤ C * f θ := by
    have hb : f θ < C * f θ := by nlinarith
    exact ((hf θ hθ).eventually (gt_mem_nhds hb)).mono fun _ hz => hz.le
  have hp : ∀ᶠ z in 𝓝[M.Θ] θ, ∀ i j, M.P z i j ≤ C * M.P θ i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hev (hM.contP i j) (hM.P_pos θ hθ i j)
  have he : ∀ᶠ z in 𝓝[M.Θ] θ, ∀ i y, M.e z i y ≤ C * M.e θ i y :=
    eventually_all.mpr fun i => eventually_all.mpr fun y => hev (hM.conte i y) (hM.e_pos θ hθ i y)
  have hπ : ∀ᶠ z in 𝓝[M.Θ] θ, ∀ i, M.π z i ≤ C * M.π θ i :=
    eventually_all.mpr fun i => hev (hM.contπ i) (init_pos M hM hθ i)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hp.and (he.and hπ))
  obtain ⟨U, hUV, hU, hθU⟩ := mem_nhds_iff.mp hV
  exact ⟨U, hU, hθU, fun z hz => hsub ⟨hUV hz.1, hz.2⟩⟩

private theorem likelihood_domination (hM : M.Regular) {θ z : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ M.Θ) (hz : z ∈ M.Θ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ i j, M.P z i j ≤ C * M.P θ i j) (he : ∀ i y, M.e z i y ≤ C * M.e θ i y)
    (hπ : ∀ i, M.π z i ≤ C * M.π θ i) (x : ℕ → Fin K) (n : ℕ) :
    likelihood (M.toHMM z) x n ≤ (C ^ 2) ^ (n + 1) * likelihood (M.toHMM θ) x n := by
  let q := M.toHMM z
  let h := M.toHMM θ
  have hN : q.Nonneg := HiddenMarkovLaw.toNonneg _ _ _ (normalized_family M hM hz)
  have hP : ∀ t (u : Fin (t + 1) → Fin r), pathProb q x t u ≤ (C ^ 2) ^ (t + 1) *
      pathProb h x t u := by
    intro t
    induction t with
    | zero =>
      intro u
      change M.π z (u 0) * M.e z (u 0) (x 0) ≤ (C ^ 2) ^ (0 + 1 : ℕ) *
        (M.π θ (u 0) * M.e θ (u 0) (x 0))
      calc
        _ ≤ (C * M.π θ (u 0)) * (C * M.e θ (u 0) (x 0)) :=
          mul_le_mul (hπ _) (he _ _) (hM.e_pos z hz _ _).le (mul_nonneg hC (hM.π_nonneg θ hθ _))
        _ = _ := by simp only [zero_add, pow_one]; ring
    | succ t ih =>
      intro u
      simp only [Cslib.MachineLearning.Sequence.HiddenMarkov.pathProb]
      have hleft := ih (Fin.init u)
      let i := u (Fin.last t).castSucc
      let j := u (Fin.last (t + 1))
      let o := x (t + 1)
      have hnon := Cslib.MachineLearning.Sequence.HiddenMarkov.pathProb_nonneg x hN t (Fin.init u)
      have hn : 0 ≤ (C ^ 2) ^ (t + 1) * pathProb h x t (Fin.init u) := hnon.trans hleft
      change (pathProb q x t (Fin.init u) * M.P z i j) * M.e z j o ≤
        (C ^ 2) ^ (t + 1 + 1) * ((pathProb h x t (Fin.init u) * M.P θ i j) * M.e θ j o)
      calc
        _ ≤ (((C ^ 2) ^ (t + 1) * pathProb h x t (Fin.init u)) * (C * M.P θ i j)) *
              (C * M.e θ j o) :=
          mul_le_mul (mul_le_mul hleft (hp i j) (hM.P_pos z hz i j).le hn)
            (he j o) (hM.e_pos z hz j o).le (mul_nonneg hn (mul_nonneg hC (hM.P_pos θ hθ i j).le))
        _ = _ := by rw [pow_succ]; ring
  unfold likelihood
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => hP n u

private theorem pick_rate {σ : ℝ} (hs : 0 < σ) (hs1 : σ < 1) : ∃ C : ℝ, 1 < C ∧ C ^ 2 * σ < 1 := by
  let x := (1 + σ) / (2 * σ)
  have hx : 1 < x := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * σ)).2 (by linarith)
  refine ⟨Real.sqrt x, ?_, ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hx
  · rw [Real.sq_sqrt (le_trans zero_le_one hx.le)]
    have he : x * σ = (1 + σ) / 2 := by dsimp [x]; field_simp
    linarith

end LikelihoodGeometry

section Consistency

open HiddenMarkovLaw (Normalized extend)
open scoped ENNReal

variable {p r K : ℕ} (M : HMMFamily p r K)

private def obsPrefix (n : ℕ) (ω : ℕ → Fin K) : Word (Fin K) (n + 1) := fun i => ω i

private theorem measurable_prefix (n : ℕ) : Measurable (obsPrefix (K := K) n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

private theorem prefix_mass (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (Q : Measure (ℕ → Fin K)) (hQ : M.IsObsLaw θ Q) (n : ℕ) (w : Word (Fin K) (n + 1)) :
    Q.real {ω | obsPrefix n ω = w} = likelihoodWord (M.toHMM θ) (M.toHMM θ).init w := by
  have hcut : (fun i : Fin (n + 1) => extend n w i) = w := by
    funext i
    simp [HiddenMarkovLaw.extend, Nat.le_of_lt_succ i.isLt]
  have he : {ω | obsPrefix n ω = w} = {ω | ∀ i : Fin (n + 1), ω i = extend n w i} := by
    ext ω
    change obsPrefix n ω = w ↔ ∀ i : Fin (n + 1), ω i = extend n w i
    refine ⟨fun h i => ?_, fun h => ?_⟩
    · exact (congrFun h i).trans (congrFun hcut i).symm
    · exact (funext h).trans hcut
  rw [he, hQ n (extend n w), ← likelihoodWord_stream _ _ (family_stationary M hM hθ), hcut]

open Classical in
private theorem mass_geometric {X : Type*} [Fintype X] {a b : X → ℝ}
    (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) {T : ℝ} (hT : 1 ≤ T) :
    (∑ w ∈ Finset.univ.filter (fun w => a w ≤ T * b w), a w) ≤ T * affinity a b := by
  classical
  rw [affinity, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun w => T * Real.sqrt (a w * b w)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => by positivity)
  intro w hw
  have hw' : a w ≤ T * b w := (Finset.mem_filter.mp hw).2
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hs : T ≤ T ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hT0]
  have hh : a w ^ 2 ≤ T ^ 2 * (a w * b w) := by
    have h₁ := mul_le_mul_of_nonneg_left hw' (ha w)
    have h₂ := mul_le_mul_of_nonneg_right hs (mul_nonneg (ha w) (hb w))
    nlinarith
  calc
    _ = Real.sqrt (a w ^ 2) := (Real.sqrt_sq (ha w)).symm
    _ ≤ Real.sqrt (T ^ 2 * (a w * b w)) := Real.sqrt_le_sqrt hh
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT0]

private theorem eventually_no_rival (hM : M.Regular) {θstar θ : EuclideanSpace ℝ (Fin p)}
    (hstar : θstar ∈ M.Θ) (hθ : θ ∈ M.Θ) (hneq : ¬M.Equiv θ θstar)
    (Q : Measure (ℕ → Fin K)) [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q) :
    ∃ U : Set (EuclideanSpace ℝ (Fin p)), IsOpen U ∧ θ ∈ U ∧
      ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ∀ z ∈ U ∩ M.Θ, M.logLik z n ω < M.logLik θstar n ω := by
  have : Nonempty (Fin r) := nonempty_states M hM hstar
  let h := M.toHMM θstar
  let g := M.toHMM θ
  have hh : Normalized h := normalized_family M hM hstar
  have hg : Normalized g := normalized_family M hM hθ
  have hπ : predict h h.init = h.init := family_stationary M hM hstar
  have gπ : predict g g.init = g.init := family_stationary M hM hθ
  have hN : ∃ n x, likelihood g x n ≠ likelihood h x n := by
    by_contra! he
    exact hneq he
  obtain ⟨k, w, hw⟩ := hN
  have hsep : likelihoodWord h h.init (obsPrefix k w) ≠
      likelihoodWord g g.init (obsPrefix k w) := by
    change likelihoodWord h h.init (fun i : Fin (k + 1) => w i) ≠
      likelihoodWord g g.init (fun i : Fin (k + 1) => w i)
    rw [likelihoodWord_stream h w hπ, likelihoodWord_stream g w gπ]
    exact hw.symm
  obtain ⟨B, σ, hB, hσ, hσ1, hd⟩ := stationary_affinity_decay h g hh hg
    (hM.P_pos θstar hstar) (hM.P_pos θ hθ) (hM.e_pos θstar hstar) (hM.e_pos θ hθ)
    hπ gπ (Nat.succ_pos k) _ hsep
  obtain ⟨C, hC, hCσ⟩ := pick_rate hσ hσ1
  obtain ⟨U, hU, hθU, hweights⟩ := local_weights M hM hθ hC
  refine ⟨U, hU, hθU, ?_⟩
  let a (n : ℕ) (w : Word (Fin K) (n + 1)) := likelihoodWord h h.init w
  let b (n : ℕ) (w : Word (Fin K) (n + 1)) := likelihoodWord g g.init w
  let T (n : ℕ) : ℝ := (C ^ 2) ^ (n + 1)
  let E (n : ℕ) : Set (ℕ → Fin K) := {ω | a n (obsPrefix n ω) ≤ T n * b n (obsPrefix n ω)}
  have hC0 : 0 ≤ C := (zero_lt_one.trans hC).le
  have hT (n : ℕ) : 1 ≤ T n := one_le_pow₀ (one_le_pow₀ hC.le)
  have hmass (n : ℕ) : Q.real (E n) ≤ B * (C ^ 2 * σ) ^ (n + 1) := by
    classical
    let F := Finset.univ.filter (fun w : Word (Fin K) (n + 1) => a n w ≤ T n * b n w)
    have hE : E n = ⋃ w ∈ F, {ω | obsPrefix n ω = w} := by
      ext ω
      simp [E, F, eq_comm]
    rw [hE, measureReal_biUnion_finset (f := fun w => {ω | obsPrefix n ω = w})]
    · simp_rw [prefix_mass M hM hstar Q hQ n]
      change (∑ w ∈ F, a n w) ≤ _
      calc
        _ ≤ T n * affinity (a n) (b n) := mass_geometric
          (fun w => likelihoodWord_nonneg h hh hh.init_nonneg w)
          (fun w => likelihoodWord_nonneg g hg hg.init_nonneg w) (hT n)
        _ ≤ T n * (B * σ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (hd (n + 1)) (zero_le_one.trans (hT n))
        _ = _ := by dsimp [T]; rw [mul_pow]; ring
    · intro w _ v _ hwv
      exact Set.disjoint_left.mpr fun ω h1 h2 => hwv (h1.symm.trans h2)
    · exact fun w _ => measurable_prefix n (measurableSet_singleton w)
  have hseries : Summable (fun n : ℕ => B * (C ^ 2 * σ) ^ (n + 1)) := by
    have hs := summable_geometric_of_lt_one (show 0 ≤ C ^ 2 * σ by positivity) hCσ
    apply (hs.mul_left (B * (C ^ 2 * σ))).congr
    intro n
    rw [pow_succ]
    ring
  have htotal : (∑' n, Q (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hseries.tsum_ofReal_ne_top
    apply tsum_le_tsum
    intro n
    change Q (E n) ≤ ENNReal.ofReal (B * (C ^ 2 * σ) ^ (n + 1))
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q (E n))]
    exact ENNReal.ofReal_le_ofReal (hmass n)
  filter_upwards [ae_eventually_notMem htotal] with ω hω
  filter_upwards [hω] with n hn z hz
  have hw' : likelihood h ω n > T n * likelihood g ω n := by
    change ¬likelihoodWord h h.init (fun i : Fin (n + 1) => ω i) ≤ T n *
      likelihoodWord g g.init (fun i : Fin (n + 1) => ω i) at hn
    rw [likelihoodWord_stream h ω hπ, likelihoodWord_stream g ω gπ] at hn
    exact lt_of_not_ge hn
  have hdom := likelihood_domination M hM hθ hz.2 hC0 (hweights z hz).1
    (hweights z hz).2.1 (hweights z hz).2.2 ω n
  have hzπ : predict (M.toHMM z) (M.π z) = M.π z := family_stationary M hM hz.2
  have hzpos : 0 < likelihood (M.toHMM z) ω n := by
    rw [← likelihoodWord_stream _ _ hzπ]
    exact likelihoodWord_pos _ (normalized_family M hM hz.2) (hM.P_pos z hz.2)
      (hM.e_pos z hz.2) ⟨hM.π_nonneg z hz.2, hM.π_sum z hz.2⟩ _
  exact Real.log_lt_log hzpos (hdom.trans_lt hw')

private theorem eventually_dist_lt (hM : M.Regular) (θstar : EuclideanSpace ℝ (Fin p))
    (hθ : θstar ∈ M.Θ) (hid : ∀ θ ∈ M.Θ, M.Equiv θ θstar → θ = θstar)
    (Q : Measure (ℕ → Fin K)) [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) (hθhat : M.IsMLE θhat)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, dist (θhat n ω) θstar < ε := by
  classical
  let S := M.Θ \ Metric.ball θstar ε
  have hS : IsCompact S := hM.compact.diff Metric.isOpen_ball
  have hlocal (x : S) : ∃ U : Set (EuclideanSpace ℝ (Fin p)),
      IsOpen U ∧ (x : EuclideanSpace ℝ (Fin p)) ∈ U ∧
      ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ∀ z ∈ U ∩ M.Θ, M.logLik z n ω < M.logLik θstar n ω := by
    apply eventually_no_rival M hM hθ x.property.1 _ Q hQ
    intro he
    have hx := hid x x.property.1 he
    exact x.property.2 (hx.symm ▸ Metric.mem_ball_self hε)
  choose U ho hmem hgood using hlocal
  have hcover : S ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U ho hcover
  have hGood : ∀ᵐ ω ∂Q, ∀ i ∈ s, ∀ᶠ n in atTop,
      ∀ z ∈ U i ∩ M.Θ, M.logLik z n ω < M.logLik θstar n ω :=
    Filter.eventually_all_finset s |>.mpr (fun i _ => hgood i)
  filter_upwards [hGood] with ω hω
  have hc : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ z ∈ U i ∩ M.Θ,
      M.logLik z n ω < M.logLik θstar n ω := Filter.eventually_all_finset s |>.mpr hω
  filter_upwards [hc] with n hn
  by_contra! hnot
  have hz := (hθhat n).2.2 ω
  have hzS : θhat n ω ∈ S := ⟨hz.1, not_lt.mpr hnot⟩
  obtain ⟨i, hi, hUi⟩ := mem_iUnion₂.mp (hs hzS)
  exact (hn i hi (θhat n ω) ⟨hUi, hz.1⟩).not_ge (hz.2 θstar hθ)

end Consistency

/-- **Strong consistency under identifiability** (Douc, Moulines and Rydén 2004, Theorem 1, in
the finite positive model): for a regular finite hidden Markov family (nonempty compact `Θ`;
continuous `P_θ`, `e_θ`, `π_θ` on `Θ`; positive transition and emission probabilities; `π_θ` a
stationary probability vector), a true parameter `θ* ∈ Θ` that is identifiable in `Θ` (every
`θ ∈ Θ` equivalent to `θ*` equals `θ*`), its stationary observation law `Q` (a probability
measure) and any maximum likelihood estimator `θhat`, almost surely `θhat n → θ*`.

Source: Douc, Moulines and Rydén (2004), Theorem 1. -/
public theorem tendsto_mle_of_identifiable {p r K : ℕ} (M : HMMFamily p r K)
    (hM : M.Regular) (θstar : EuclideanSpace ℝ (Fin p)) (hθ : θstar ∈ M.Θ)
    (hid : ∀ θ ∈ M.Θ, M.Equiv θ θstar → θ = θstar)
    (Q : Measure (ℕ → Fin K)) [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) (hθhat : M.IsMLE θhat) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar) := by
  have h (m : ℕ) : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, dist (θhat n ω) θstar < 1 / (↑m + 1) :=
    eventually_dist_lt M hM θstar hθ hid Q hQ θhat hθhat (by positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hω m).mono (fun n hn => hn.trans hm)

end WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted
