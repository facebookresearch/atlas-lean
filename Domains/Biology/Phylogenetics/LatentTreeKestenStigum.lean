/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SubstitutionModels
public import MathlibExt.Combinatorics.Tree.QuartetContrast
public import MathlibExt.Probability.Concentration.GaussianSecondMoment
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced latent-tree experiments

Leaf labels are fixed binary words. A permutation attaches these labels to positions in a
complete dyadic tree; the permutation itself is not the inferential target. A label-preserving
change of left/right conventions preserves every partition of the leaves by prefixes.
-/

@[expose] public section

namespace LatentTree

open Filter MeasureTheory ProbabilityTheory TreeMetric
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped Topology ENNReal

/-- The edge entering a vertex at depth `l+1` of a height-`h` dyadic tree is its nonempty
binary address of length `l+1`, where `l < h`. For `h = 0` there are no edges.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
Definition 2 (arXiv:1109.4668); binary addresses implement the dyadic tree. -/
abbrev Edge (h : ℕ) := (l : Fin h) × (Fin (l.val + 1) → Bool)

/-- A height-`h` dyadic tree has `2^h` fixed labels (binary words of length `h`), a bijection
from labels to leaf positions, and a real weight for each nonroot address. Positivity or
interval constraints on the weights are imposed separately by `InBounds`.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
Definition 2 (arXiv:1109.4668). -/
structure BalancedTree (h : ℕ) where
  /-- The bijection taking each fixed length-`h` binary label to its length-`h` leaf address.

Sources: Mossel, Roch and Sly, Definition 2 (arXiv:1109.4668). -/
  label : Equiv.Perm (Fin h → Bool)
  /-- The branch length at every nonempty binary address of depth at most `h`.

Sources: Mossel, Roch and Sly, Definition 2 (arXiv:1109.4668). -/
  weight : Edge h → ℝ

/-- At index `l < h`, the path to label `i` uses the edge whose address consists of the first
`l+1` bits of the position of `i` in `T`.

Sources: Mossel, Roch and Sly, Definitions 1–2 (arXiv:1109.4668). -/
def pathEdge {h : ℕ} (T : BalancedTree h) (i : Fin h → Bool) (l : Fin h) : Edge h :=
  ⟨l, fun j => T.label i (j.castLE l.isLt)⟩

/-- Every branch of `T` has length strictly between `f` and `g`.

Sources: Mossel, Roch and Sly, Theorems 1–3 (arXiv:1109.4668). -/
def InBounds {h : ℕ} (T : BalancedTree h) (f g : ℝ) : Prop := ∀ e, f < T.weight e ∧ T.weight e < g

/-- Two height-`h` trees have the same rooted labelled topology when at each depth every
pair of labels shares an edge in one tree exactly when it does in the other. Equivalently,
the partitions by ancestral address coincide; sibling order and weights play no role.

Sources: Mossel, Roch and Sly, Definitions 1–2 and §1.2 (arXiv:1109.4668). -/
def SameTopology {h : ℕ} (T U : BalancedTree h) : Prop := ∀ i j l,
  pathEdge T i l = pathEdge T j l ↔ pathEdge U i l = pathEdge U j l

/-- The length of the edge obtained by suppressing the degree-two root: the sum of the
weights at its two child addresses, or zero for a height-zero tree.

Sources: Mossel, Roch and Sly, Definitions 1–4 (arXiv:1109.4668); the two terms are the
root-incident contributions to every path between the two root subtrees. -/
noncomputable def rootEdgeSum {h : ℕ} (T : BalancedTree h) : ℝ :=
  if hh : 0 < h then
    T.weight ⟨⟨0, hh⟩, fun _ => false⟩ + T.weight ⟨⟨0, hh⟩, fun _ => true⟩
  else 0

/-- Recovery at prescribed tolerance `ε` requires the same labelled topology, absolute error
strictly less than `ε` for the root-edge sum, and absolute error strictly less than `ε` for
all edges not incident to the root. These edges are compared at matching depths along paths
to the same leaf label (`l>0` means depth at least two). No split of the root-edge sum is
compared. Both root-edge sums are zero at height zero.

Sources: Mossel, Roch and Sly, Definitions 1–4, §§2.3–2.4 and (6) (arXiv:1109.4668);
length accuracy is expressed after suppressing the degree-two root. -/
def Recovers {h : ℕ} (ε : ℝ) (T U : BalancedTree h) : Prop := SameTopology T U ∧
  |rootEdgeSum U - rootEdgeSum T| < ε ∧
    ∀ i (l : Fin h), 0 < l.val → |U.weight (pathEdge U i l) - T.weight (pathEdge T i l)| < ε

/-- On the edge at depth `l+1` above label `i`, attenuation is `exp(-w)` for its weight `w`.

Sources: Mossel, Roch and Sly, Definition 4 (arXiv:1109.4668). -/
noncomputable def attenuation {h : ℕ} (T : BalancedTree h) (i : Fin h → Bool)
    (l : Fin h) : ℝ := Real.exp (-T.weight (pathEdge T i l))

/-- Given a root innovation at `none` and one innovation at `some e` per edge, the Gaussian
leaf state for `i` is the root innovation times all path attenuations `ρ = exp(-w)`, plus
each path innovation times `√(1-ρ²)` and all subsequent attenuations. This is the unrolled
recursion `child = ρ parent + √(1-ρ²) innovation`; it models the Gaussian process for
positive lengths and independent standard normal innovations.

Sources: Mossel, Roch and Sly, Definition 4 and the following equivalent edge process
(arXiv:1109.4668). -/
noncomputable def gaussianLeaf {h : ℕ} (T : BalancedTree h) (z : Option (Edge h) → ℝ)
    (i : Fin h → Bool) : ℝ :=
  (∏ l, attenuation T i l) * z none + ∑ l : Fin h,
    ((∏ m ∈ Finset.univ.filter (l < ·), attenuation T i m) *
      Real.sqrt (1 - attenuation T i l ^ 2)) * z (some (pathEdge T i l))

/-- The joint law of the root and labelled leaves of `T`: independent standard normal
innovations at the root and all edges, mapped to the root coordinate and `gaussianLeaf`.
For positive edge lengths this is the centered unit-variance Gaussian tree model.

Sources: Mossel, Roch and Sly, Definition 4 (arXiv:1109.4668). -/
noncomputable def gaussianJoint {h : ℕ} (T : BalancedTree h) : Measure (ℝ × ((Fin h → Bool) → ℝ)) :=
  (Measure.pi (fun _ : Option (Edge h) => gaussianReal 0 1)).map fun z => (z none, gaussianLeaf T z)

/-- For any height and real edge weights, the explicit Gaussian root/leaf construction is
a probability measure (including the one-vertex case).

Sources: Mossel, Roch and Sly, Definition 4 (arXiv:1109.4668); derived here. -/
instance gaussianJoint_isProbability {h : ℕ} (T : BalancedTree h) :
    IsProbabilityMeasure (gaussianJoint T) := by
  have hm : Measurable (fun z : Option (Edge h) → ℝ => (z none, gaussianLeaf T z)) := by
    unfold gaussianLeaf
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- A `q`-state GTR law consists of strictly positive stationary frequencies, symmetric
strictly positive off-diagonal exchangeabilities, and spectral normalization: `-1` is a
root of the generator's characteristic polynomial and no negative eigenvalue exceeds it.
The generator is `gtrRate π s`; its diagonal exchangeabilities are immaterial.

Sources: Mossel, Roch and Sly, §1.1, Definition 3 (arXiv:1109.4668); Tavaré (1986). -/
structure GTR (q : ℕ) where
  /-- The root state has probability mass function `π` on the `q` states.

Sources: Mossel, Roch and Sly, Definition 3 (arXiv:1109.4668). -/
  π : PMF (Fin q)
  /-- Every state has strictly positive stationary mass.

Sources: Mossel, Roch and Sly, §1.1 (arXiv:1109.4668). -/
  positive : ∀ i, 0 < π i
  /-- The real exchangeability array; off diagonal, `Q i j = s i j * (π j).toReal`.

Sources: Tavaré (1986), general reversible substitution models. -/
  s : Matrix (Fin q) (Fin q) ℝ
  /-- The exchangeabilities are symmetric for every pair of states.

Sources: Tavaré (1986), general reversible substitution models. -/
  symm : ∀ i j, s i j = s j i
  /-- Every off-diagonal exchangeability is strictly positive.

Sources: Mossel, Roch and Sly, §1.1, class `𝒬_q` (arXiv:1109.4668). -/
  strict : ∀ i j, i ≠ j → 0 < s i j
  /-- The characteristic polynomial of `gtrRate π s` vanishes at `-1`.

Sources: Mossel, Roch and Sly, §1.1, normalization `λ₂ = -1` (arXiv:1109.4668). -/
  unitRoot : (gtrRate (fun j => (π j).toReal) s).charpoly.eval (-1) = 0
  /-- Any negative real root of the characteristic polynomial of `gtrRate π s` is at most `-1`.

Sources: Mossel, Roch and Sly, §1.1, normalization `λ₂ = -1` (arXiv:1109.4668). -/
  gap : ∀ r : ℝ, r < 0 → (gtrRate (fun j => (π j).toReal) s).charpoly.eval r = 0 → r ≤ -1

/-- The child-state probability mass function given parent `i` in a normalized GTR model
with edge length `w` is row `i` of `exp(max(w,0) Q)`. Truncation matters only off-model.

Sources: Mossel, Roch and Sly, Definition 3 (arXiv:1109.4668). -/
noncomputable def transitionRow {q : ℕ} (M : GTR q) (w : ℝ) (i : Fin q) : PMF (Fin q) :=
  let Q := gtrRate (fun j => (M.π j).toReal) M.s
  have hQ : IsRateMatrix Q := isRateMatrix_gtrRate (fun _ => ENNReal.toReal_nonneg)
    fun i j hij => (M.strict i j hij).le
  PMF.ofFintype (fun j => ENNReal.ofReal (ctmcTransition Q (max w 0) i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hQ.ctmcTransition_nonneg (le_max_right _ _) i j),
      hQ.sum_ctmcTransition, ENNReal.ofReal_one])

/-- The GTR leaf law on a dyadic tree: draw the root from `π`. Independently for each edge
and possible parent state draw a child from the corresponding row of `exp(max(w,0) Q)`.
Propagate along each address using its realized parent state; shared prefixes reuse the
same draws. The maximum agrees with `w` on nonnegative lengths.

Sources: Mossel, Roch and Sly, §1.1, Definition 3 (arXiv:1109.4668). -/
noncomputable def gtrLeaves {h q : ℕ} (T : BalancedTree h) (M : GTR q) :
    Measure ((Fin h → Bool) → Fin q) :=
  (M.π.toMeasure.prod (Measure.pi fun ei : Edge h × Fin q =>
    (transitionRow M (T.weight ei.1) ei.2).toMeasure)).map fun p i =>
      (List.ofFn (pathEdge T i)).foldl (fun j e => p.2 (e, j)) p.1

/-- The GTR construction is a probability measure for each normalized model and any
height and edge weights (negative lengths are truncated to zero in `gtrLeaves`).

Sources: Mossel, Roch and Sly, Definition 3 (arXiv:1109.4668); derived here. -/
instance gtrLeaves_isProbability {h q : ℕ} (T : BalancedTree h) (M : GTR q) :
    IsProbabilityMeasure (gtrLeaves T M) := by
  unfold gtrLeaves
  infer_instance

/-- For the height-`h` homogeneous tree with edge weight `w`, the root/leaf mutual information
in nats is the relative entropy of the joint Gaussian law with respect to the product of its
marginals. The extended value includes `+∞` at height zero.

Sources: Mossel, Roch and Sly, Definition 5 and §2.5.2 (arXiv:1109.4668). -/
noncomputable def rootInformation (w : ℝ) (h : ℕ) : ℝ≥0∞ :=
  let P := gaussianJoint (h := h) ⟨Equiv.refl _, fun _ => w⟩
  InformationTheory.klDiv P (P.fst.prod P.snd)

/-- For any real edge length `w`, binary amplification `2 exp(-2w)` exceeds one precisely
when `w < log √2`.

Sources: Mossel, Roch and Sly, §1.2, Remark 2 and Theorem 4 (arXiv:1109.4668). -/
theorem one_lt_amplification_iff (w : ℝ) :
    1 < 2 * Real.exp (-2 * w) ↔ w < Real.log (Real.sqrt 2) := by
  rw [Real.log_sqrt (by norm_num)]
  have he : Real.exp (-2 * w) = (Real.exp (2 * w))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [he, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _),
    ← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro hs <;> linarith

/-- For `0 < ρ < 1`, two square-integrable real siblings of unit first variance and
cross-covariance `ρ²` on a finite measure space give the equal-edge parent estimator
`S=(Y+Z)/(2ρ)` covariance `(1+ρ²)/(2ρ) > ρ` with its own first child `Y`.
The inequality distinguishes overlapping subtrees from the separated pairs used by quartets.

Sources: Mossel, Roch and Sly, Definition 4 and (9) (arXiv:1109.4668); the overlap
calculation is derived here. -/
theorem covariance_parent_estimator_child {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hYY : covariance Y Y μ = 1) (hZY : covariance Z Y μ = ρ ^ 2) :
    let c := covariance (fun ω => (Y ω + Z ω) / (2 * ρ)) Y μ
    c = (1 + ρ ^ 2) / (2 * ρ) ∧ ρ < c := by
  dsimp only
  rw [covariance_fun_div_left]
  change (covariance (Y + Z) Y μ / _ = _ ∧ _ < covariance (Y + Z) Y μ / _)
  rw [covariance_add_left hY hZ hY, hYY, hZY]
  refine ⟨rfl, (lt_div_iff₀ (by positivity)).2 ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hρ₁) (show 0 < 1 + ρ by linarith)]

/-- If products `W i` are pairwise independent and identically distributed, `W 0` is
integrable and has positive mean `m`, the negative logarithm of their empirical mean tends
almost surely to `-log m`. The total real logarithm outside the positive half-line does not
affect this limit. In particular the limiting target is the actual product mean.

Sources: Mossel, Roch and Sly, (1) and Proposition 1 (arXiv:1109.4668); derived here
from the strong law of large numbers. -/
theorem empirical_distance_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : ℕ → Ω → ℝ) (hint : Integrable (W 0) μ)
    (hind : Pairwise (fun i j => IndepFun (W i) (W j) μ))
    (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hm : 0 < ∫ ω, W 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => -Real.log ((∑ i ∈ Finset.range k, W i ω) / k)) atTop
      (𝓝 (-Real.log (∫ ω, W 0 ω ∂μ))) := by
  filter_upwards [strong_law_ae_real W hint hind hid] with ω hω
  exact ((Real.continuousAt_log hm.ne').tendsto.comp hω).neg

/-- For four labels, suppose the true signed four-point contrast is the internal length `t`
and each of its four pair estimates differs from the true distance plus both endpoint biases
by strictly less than `ε/2`. Then the estimated length differs from `t` by less than `ε`.

Sources: Mossel, Roch and Sly, §2.3, Proposition 4 (arXiv:1109.4668). -/
theorem edge_estimate_error {X : Type*} (d s : X → X → ℝ) (u : X → ℝ) (a b c e : X)
    {ε t : ℝ} (hsplit : quartetContrast d a b c e = t)
    (hac : |s a c - (d a c + u a + u c)| < ε / 2) (hbe : |s b e - (d b e + u b + u e)| < ε / 2)
    (hab : |s a b - (d a b + u a + u b)| < ε / 2) (hce : |s c e - (d c e + u c + u e)| < ε / 2) :
    |quartetContrast s a b c e - t| < ε := by
  have hr := abs_quartetContrast_sub_lt d s u a b c e hac hbe hab hce
  rwa [hsplit, show 2 * (ε / 2) = ε by ring] at hr

/-- For two labels, multiply the attenuations on exactly the edges after their paths diverge:
at a level where their prefixes differ, use the product of the two edge attenuations; at a
shared prefix use `1`. The negative logarithm is the sum of both branch lengths over the
divergent levels; the empty path contributes zero. The identity holds for all real weights.

Sources: Mossel, Roch and Sly, Definitions 1 and 4 (arXiv:1109.4668). -/
theorem neg_log_path_product {h : ℕ} (T : BalancedTree h) (i j : Fin h → Bool) :
    -(Real.log (∏ l, if pathEdge T i l = pathEdge T j l then 1
      else attenuation T i l * attenuation T j l)) =
      ∑ l, if pathEdge T i l = pathEdge T j l then 0
        else T.weight (pathEdge T i l) + T.weight (pathEdge T j l) := by
  classical
  rw [Real.log_prod (fun l _ => by split_ifs <;> simp [attenuation, Real.exp_ne_zero]),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp [attenuation, Real.log_mul, Real.exp_ne_zero, add_comm]

/-- For every real `d` and positive bias factors `a,b`, the
negative logarithm of `a b exp(-d)` is `d - log a - log b`. This applies when two
estimators have that product mean, not when their observed subtrees overlap in general.

Sources: Mossel, Roch and Sly, proof of Proposition 1 (arXiv:1109.4668). -/
theorem log_biased_correlation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    -Real.log (a * b * Real.exp (-d)) = d - Real.log a - Real.log b := by
  rw [Real.log_mul (mul_pos ha hb).ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' hb.ne',
    Real.log_exp]
  ring

/-- The exact two-child weights for strictly positive attenuated biases `a,b` are
`u=a/(a²+b²), v=b/(a²+b²)`. They are positive, satisfy `ua+vb=1`, and among all real
pairs `x,y` with `xa+yb=1` they minimize `x²+y²`, attaining `1/(a²+b²)`.

Sources: Mossel, Roch and Sly, §2.1, equations (9)–(10) (arXiv:1109.4668). -/
theorem optimal_child_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let D := a ^ 2 + b ^ 2
    let u := a / D
    let v := b / D
    0 < u ∧ 0 < v ∧ u * a + v * b = 1 ∧ u ^ 2 + v ^ 2 = 1 / D ∧
      ∀ x y : ℝ, x * a + y * b = 1 → 1 / D ≤ x ^ 2 + y ^ 2 := by
  dsimp only
  have hD : 0 < a ^ 2 + b ^ 2 := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · intro x y hxy
    apply (div_le_iff₀ hD).2
    have hsq : (x * a + y * b) ^ 2 = 1 := by rw [hxy]; norm_num
    nlinarith only [hsq, sq_nonneg (x * b - y * a)]

/-- If the three distance inputs in the parent bias estimator have absolute errors below
`ε` and the two edge inputs also have absolute errors below `ε`, the resulting bias error
`(u+v-w-2a-2b)/2` is strictly below `7ε/2` in absolute value.

Sources: Mossel, Roch and Sly, proof of Proposition 2 (arXiv:1109.4668). -/
theorem bias_estimate_error {u v w a b ε : ℝ} (hu : |u| < ε) (hv : |v| < ε) (hw : |w| < ε)
    (ha : |a| < ε) (hb : |b| < ε) : |(u + v - w - 2 * a - 2 * b) / 2| < 7 * ε / 2 := by
  obtain ⟨_, _⟩ := abs_lt.mp hu
  obtain ⟨_, _⟩ := abs_lt.mp hv
  obtain ⟨_, _⟩ := abs_lt.mp hw
  obtain ⟨_, _⟩ := abs_lt.mp ha
  obtain ⟨_, _⟩ := abs_lt.mp hb
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For a resolved quartet with internal length `t>f`, if the computed contrast differs from
`t` by less than `2ε` and `ε<f/4`, then the deep quartet test passes its strict `f/2`
threshold. For a false split with contrast `t≤0` the same error bound puts it below `f/2`.

Sources: Mossel, Roch and Sly, §2.2, deep four-point test (arXiv:1109.4668). -/
theorem quartet_decision_margin {x t f ε : ℝ} (he : |x - t| < 2 * ε) (hf : ε < f / 4) :
    (f < t → f / 2 < x) ∧ (t ≤ 0 → x < f / 2) := by
  obtain ⟨_, _⟩ := abs_lt.mp he
  constructor <;> intro ht <;> linarith

/-- The finite-height scalar log determinant ratio after cancelling nonconstant leaf modes:
`½ log(1+r^h/((1-r/2)∑_{j<h}r^j))`. It represents the source's expression for height
`h>0` and `0<r=2 exp(-2w)<2`. At `h=0` Lean's total division gives zero, not the mutual
information of a root observed exactly. This definition itself is not a probabilistic identity.

Sources: Mossel, Roch and Sly, §2.5.2, proof of Theorem 4 (arXiv:1109.4668). -/
noncomputable def homogeneousLogRatio (r : ℝ) (h : ℕ) : ℝ :=
  Real.log (1 + r ^ h / ((1 - r / 2) * ∑ j ∈ Finset.range h, r ^ j)) / 2

/-- At critical amplification `r=1`, the finite-height log ratio is `½ log(1+2/h)`
and tends to zero as the height tends to infinity. The formula at height zero uses total division.

Sources: Mossel, Roch and Sly, Theorem 4 (arXiv:1109.4668); critical calculation derived here. -/
theorem critical_log_ratio :
    (∀ h : ℕ, homogeneousLogRatio 1 h = Real.log (1 + 2 / (h : ℝ)) / 2) ∧
      Tendsto (homogeneousLogRatio 1) atTop (𝓝 0) := by
  have he (h : ℕ) : homogeneousLogRatio 1 h = Real.log (1 + 2 / (h : ℝ)) / 2 := by
    simp [homogeneousLogRatio, div_eq_mul_inv]
    congr 2
    ring
  refine ⟨he, ?_⟩
  simp_rw [funext he]
  have hlim : Tendsto (fun h : ℕ => 1 + 2 / (h : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).div_const 2

/-- For `0<r<1`, the homogeneous Gaussian log determinant ratio divided by `r^h` tends
to `(1-r)/(2-r)`. This computes the exact subcritical leading coefficient of the finite
matrix expression, rather than just its exponential rate.

Sources: Mossel, Roch and Sly, Theorem 4, (12), and its determinant calculation
(arXiv:1109.4668). -/
theorem subcritical_log_ratio {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun h : ℕ => homogeneousLogRatio r h / r ^ h) atTop (𝓝 ((1 - r) / (2 - r))) := by
  let D := fun h : ℕ => (1 - r / 2) * ∑ j ∈ Finset.range h, r ^ j
  let d := (1 - r / 2) * (1 - r)⁻¹
  have hd : 0 < d := mul_pos (by linarith : 0 < 1 - r / 2) (inv_pos.mpr (by linarith))
  have hD : Tendsto D atTop (𝓝 d) :=
    (hasSum_geometric_of_lt_one hr.le hr₁).tendsto_sum_nat.const_mul _
  have hp : Tendsto (fun h : ℕ => r ^ h / D h) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).div hD hd.ne'
  have hpos (h : ℕ) (hh : 0 < h) : 0 < D h := by
    apply mul_pos (by linarith : 0 < 1 - r / 2)
    exact Finset.sum_pos (fun _ _ => pow_pos hr _) ⟨0, Finset.mem_range.mpr hh⟩
  have hp' : Tendsto (fun h : ℕ => r ^ h / D h) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with h hh using (div_pos (pow_pos hr h) (hpos h hh)).ne'
  have hlog : Tendsto (fun x : ℝ => x⁻¹ * Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
  have htotal := ((hlog.comp hp').div hD hd.ne').div_const 2
  have hrhs : 1 / d / 2 = (1 - r) / (2 - r) := by
    dsimp [d]
    field_simp [show 1 - r / 2 ≠ 0 by linarith, show 2 - r ≠ 0 by linarith]
  rw [← hrhs]
  refine htotal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  change (r ^ h / D h)⁻¹ * Real.log (1 + r ^ h / D h) / D h / 2 =
    Real.log (1 + r ^ h / D h) / 2 / r ^ h
  field_simp [(hpos h hh).ne', (pow_pos hr h).ne']

/-- For `1<r<2`, the homogeneous log determinant ratio converges to the strictly positive
number `½ log(r/(2-r))`. Together with its critical and subcritical scalings this identifies
the transition in the determinant calculation, independently of its Gaussian interpretation.

Sources: Mossel, Roch and Sly, proof of Theorem 4 (arXiv:1109.4668). -/
theorem supercritical_log_ratio {r : ℝ} (hr : 1 < r) (hr₂ : r < 2) :
    Tendsto (homogeneousLogRatio r) atTop (𝓝 (Real.log (r / (2 - r)) / 2)) ∧
      0 < Real.log (r / (2 - r)) / 2 := by
  have hr₀ : 0 < r := by linarith
  have hC : 0 < 1 - r / 2 := by linarith
  have hR : 0 < r - 1 := by linarith
  let D := fun h : ℕ => (1 - r / 2) * ((1 - (r⁻¹) ^ h) / (r - 1))
  let d := (1 - r / 2) * (1 / (r - 1))
  have hd : 0 < d := mul_pos hC (one_div_pos.mpr hR)
  have hgeom (h : ℕ) : (∑ j ∈ Finset.range h, r ^ j) / r ^ h =
      (1 - (r⁻¹) ^ h) / (r - 1) := by
    rw [inv_pow]
    field_simp [hR.ne', (pow_pos hr₀ h).ne']
    linarith only [mul_geom_sum r h]
  have hratio (h : ℕ) : homogeneousLogRatio r h = Real.log (1 + (D h)⁻¹) / 2 := by
    dsimp only [homogeneousLogRatio, D]
    rw [← hgeom]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    congr 2
    ring
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr₀.le)
    (inv_lt_one_of_one_lt₀ hr)
  have hD : Tendsto D atTop (𝓝 d) := by
    simpa only [sub_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (r - 1)).const_mul (1 - r / 2)
  have hvalue : 1 + d⁻¹ = r / (2 - r) := by
    dsimp [d]
    field_simp [hC.ne', hR.ne', show 2 - r ≠ 0 by linarith]
    ring
  have hbase : Tendsto (fun h => 1 + (D h)⁻¹) atTop (𝓝 (r / (2 - r))) := by
    rw [← hvalue]
    exact (hD.inv₀ hd.ne').const_add 1
  have hgt : 1 < r / (2 - r) := (one_lt_div (by linarith)).2 (by linarith)
  refine ⟨?_, div_pos (Real.log_pos hgt) (by norm_num)⟩
  have hlog := (Real.continuousAt_log (lt_trans zero_lt_one hgt).ne').tendsto.comp hbase
  exact (hlog.div_const 2).congr fun h => (hratio h).symm

/-- If the empirical product mean `x` is within `m(1−exp(−ε))` of a positive population
mean `m` (the radius condition forces `ε>0`), then `x>0` and the negative logarithms differ
by less than `ε`.

Sources: Mossel, Roch and Sly, proof of Proposition 1 (arXiv:1109.4668); the explicit
relative-error radius is derived here. -/
theorem log_distance_of_product_error {x m ε : ℝ} (hm : 0 < m)
    (he : |x - m| < m * (1 - Real.exp (-ε))) :
    0 < x ∧ |-Real.log x - -Real.log m| < ε := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp he
  have hl : m * Real.exp (-ε) < x := by linarith
  have hx : 0 < x := (mul_pos hm (Real.exp_pos _)).trans hl
  have hsum : 2 ≤ Real.exp ε + Real.exp (-ε) := by
    linarith [Real.add_one_le_exp ε, Real.add_one_le_exp (-ε)]
  have hu : x < m * Real.exp ε := by nlinarith only [hhi, mul_le_mul_of_nonneg_left hsum hm.le]
  have h₁ := Real.log_lt_log (mul_pos hm (Real.exp_pos _)) hl
  have h₂ := Real.log_lt_log hx hu
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁ h₂
  exact ⟨hx, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Fix positive `m₀,C,ε,γ`. For a pair with positive projection second moments `v,w`, let
`m=(v−w)/4≥m₀` and `(v+w)/4≤C`. Assume the two sequences of squared projections
`(Xᵢ+Yᵢ)²/v` and `(Xᵢ−Yᵢ)²/w` are each measurable, independent across sites and distributed
as standard-normal squares. There is `κ>0` depending only on `m₀,C,ε,γ` such that for
`n>0`, `k>0`, `κ log n ≤ k`, the probability of error at least `ε` in the negative log
of the empirical product mean about `−log m` is at most `4 n^(−γ)`. The projections need
not be independent. Independent sites with centered Gaussian projections of second moments
`v,w` suffice for the square-law hypotheses. Nonpositive empirical means count as failures too.

Sources: Mossel, Roch and Sly, proof of Proposition 1 and (11) (arXiv:1109.4668);
polarization and the explicit failure event are derived here. -/
theorem log_distance_concentration {m₀ C ε γ : ℝ} (hm₀ : 0 < m₀) (hC : 0 < C) (hε : 0 < ε)
    (hγ : 0 < γ) : ∃ κ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X Y : ℕ → Ω → ℝ) (v w : ℝ), 0 < v → 0 < w →
      m₀ ≤ (v - w) / 4 → (v + w) / 4 ≤ C →
      let P := fun i ω => (X i ω + Y i ω) ^ 2 / v
      let M := fun i ω => (X i ω - Y i ω) ^ 2 / w
      (∀ i, Measurable (P i)) → (∀ i, Measurable (M i)) → iIndepFun P μ → iIndepFun M μ →
      (∀ i, IdentDistrib (P i) (fun z : ℝ => z ^ 2) μ (gaussianReal 0 1)) →
      (∀ i, IdentDistrib (M i) (fun z : ℝ => z ^ 2) μ (gaussianReal 0 1)) →
      ∀ n k : ℕ, 0 < n → 0 < k → κ * Real.log n ≤ k →
      let A := fun ω => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω * Y i ω
      μ.real {ω | A ω ≤ 0 ∨ ε ≤ |-Real.log (A ω) - -Real.log ((v - w) / 4)|} ≤
        4 * (n : ℝ) ^ (-γ) := by
  let a := 1 - Real.exp (-ε)
  have ha : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
  let δ := min (1 / 2 : ℝ) (m₀ * a / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hm₀ ha) hC)
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδC : δ * C ≤ m₀ * a := (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨c, hc, hbound⟩ := gaussian_product_deviation hδ hδ₁
  refine ⟨γ / c, div_pos hγ hc, ?_⟩
  intro Ω _ μ _ X Y v w hv hw hm hsize P M hp hn hip hin hdp hdn n k hn' hk hbudget A
  have htail := hbound μ X Y v w hv hw hp hn hip hin hdp hdn k hk
  have herr : δ * (v + w) / 4 ≤ ((v - w) / 4) * a := by
    calc δ * (v + w) / 4 = δ * ((v + w) / 4) := by ring
         _ ≤ δ * C := mul_le_mul_of_nonneg_left hsize hδ.le
         _ ≤ m₀ * a := hδC
         _ ≤ _ := mul_le_mul_of_nonneg_right hm ha.le
  refine le_trans (measureReal_mono (s₂ := {ω | δ * (v + w) / 4 ≤ |A ω - (v - w) / 4|}) ?_)
    (htail.trans ?_)
  · intro ω hω
    change A ω ≤ 0 ∨ ε ≤ _ at hω
    change δ * (v + w) / 4 ≤ _
    by_contra! hsmall
    have hg := log_distance_of_product_error (hm₀.trans_le hm) (hsmall.trans_le herr)
    exact hω.elim (not_le_of_gt hg.1) (not_le_of_gt hg.2)
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    rw [Real.rpow_def_of_pos hnR]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hscaled := mul_le_mul_of_nonneg_right hbudget hc.le
    field_simp [hc.ne'] at hscaled
    linarith

/-- If both edge lengths `x,y` are at most `g < log √2`, the sum of squares of the unbiased
minimum-norm weights is `1/(exp(-x)²+exp(-y)²) < 1`. This inequality does not require
positive lengths; positivity is a separate hypothesis of the tree model.

Sources: Mossel, Roch and Sly, proof of Proposition 3 and (9) (arXiv:1109.4668). -/
theorem child_norm_contraction {x y g : ℝ} (hx : x ≤ g) (hy : y ≤ g)
    (hg : g < Real.log (Real.sqrt 2)) :
    1 / (Real.exp (-x) ^ 2 + Real.exp (-y) ^ 2) < 1 := by
  have h := (one_lt_amplification_iff g).2 hg
  have eqn (t : ℝ) : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [eqn, eqn]
  apply (div_lt_one (by positivity)).2
  have hx' : Real.exp (-2 * g) ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr (by linarith)
  have hy' : Real.exp (-2 * g) ≤ Real.exp (-2 * y) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- On a finite measure space, if two square-integrable child estimators each have variance
at most `C` and their covariance cross term `2uv cov(Y,Z)` is at most `(1-u²-v²)C`,
the linear parent estimator `uY+vZ` also has variance at most `C`. The covariance need
not vanish; the multiplication by two is retained in the expansion.

Sources: Mossel, Roch and Sly, proof of Proposition 3 (arXiv:1109.4668); derived here
from the variance-of-a-sum identity. -/
theorem variance_invariant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) {C u v : ℝ}
    (h₁ : variance Y μ ≤ C) (h₂ : variance Z μ ≤ C)
    (hc : 2 * u * v * covariance Y Z μ ≤ (1 - u ^ 2 - v ^ 2) * C) :
    variance (u • Y + v • Z) μ ≤ C := by
  have hU : MemLp (u • Y) 2 μ := hY.const_mul u
  have hV : MemLp (v • Z) 2 μ := hZ.const_mul v
  rw [variance_add hU hV, variance_smul, variance_smul, covariance_smul_left,
    covariance_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg v), hc]

/-- An estimator maps `k` observations of all `2^h` fixed leaf labels to a labelled weighted
height-`h` dyadic tree, for each height and sample size. It has no access to latent states
or the generating tree and its parameters.

Sources: Mossel, Roch and Sly, §1.1–1.2 (arXiv:1109.4668). -/
abbrev Estimator (A : Type) :=
  ∀ (h k : ℕ), (Fin k → (Fin h → Bool) → A) → BalancedTree h

/-- For leaf law `P`, sample size `k`, estimator `a`, accuracy relation `ok` and generating
tree `T`, a measurable set of `k` i.i.d. leaf samples of probability at least `1-δ` consists
entirely of inputs on which the estimated tree satisfies `ok T`. This formulation does
not assign probabilities to arbitrary nonmeasurable success sets.

Sources: Mossel, Roch and Sly, §1.2 (arXiv:1109.4668). -/
def Succeeds {A : Type} [MeasurableSpace A] {h : ℕ} (P : Measure ((Fin h → Bool) → A))
    (k : ℕ) (a : Estimator A) (ok : BalancedTree h → BalancedTree h → Prop) (T : BalancedTree h)
    (δ : ℝ) : Prop := ∃ E, MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin k => P).real E ∧
      ∀ x ∈ E, ok T (a h k x)

/-- The integer sample budget at height `h` with coefficient `κ` is the natural ceiling
of `κ(log n)²`, where `n=2^h`. The real logarithm is natural.

Sources: Mossel, Roch and Sly, §1.2, Theorems 1 and 3 (arXiv:1109.4668). -/
noncomputable def sampleBudget (κ : ℝ) (h : ℕ) : ℕ := ⌈κ * Real.log ((2 : ℝ) ^ h) ^ 2⌉₊

end LatentTree
