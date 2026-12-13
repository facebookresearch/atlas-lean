/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphTriangleThreshold
public import MathlibExt.Probability.ChenSteinConditionalMeans
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Poisson law for the number of triangles

The three edges in a marked triple can be forced on without changing any other edge.
The original indicator is independent of the resulting graph. Planting the triangle
usually adds just one to its count: an exception requires the original triangle, or a
neighbour sharing one edge whose other two edges are present. This gives a uniform
bound on the Poisson Stein equation for every event of counts, hence on total variation.
We use a coarse bounded solution of that equation; no optimal Stein factor is claimed.

`critical_law` treats the window $np_n\to c>0$, where the limiting Poisson mean is
$c^3/6$. `sparse_rate` compares to the exact finite-$n$ mean at rate $O_C(1/n)$ for
$np\le C$. Neither the strictly balanced subgraph theorem for general patterns nor
the general dependency-graph approximation is asserted here.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF,
§5.2, Thm. 5.6, p. 86 and §32.3, Thm. 32.12, p. 709. The former credits Bollobás and
Karoński–Ruciński; the latter credits Barbour, Holst and Janson. The explicit
triangle-forcing estimate and its nonoptimal constant are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.RandomGraphTriangleThreshold
open scoped ENNReal NNReal Topology _root_.unitInterval

namespace MathlibExt.Combinatorics.RandomGraphTrianglePoisson

-- Center an event indicator and solve the Poisson Stein recurrence backwards using the
-- tail of its weighted sum. The factorial bound controls the solution uniformly in k.
private lemma stein_test (r : ℝ≥0) (hr : 0 < r) (A : Set ℕ) :
    ∃ f : ℕ → ℝ, (∀ k, |f k| ≤ exp r) ∧ ∀ k,
      r * f (k + 1) - k * f k = A.indicator 1 k - (poissonMeasure r).real A := by
  classical
  let μ := poissonMeasure r
  let m (k : ℕ) := μ.real {k}
  let h (k : ℕ) := A.indicator (1 : ℕ → ℝ) k - μ.real A
  have pos k : 0 < m k := poissonMeasure_real_singleton_pos k hr
  have bh k : |h k| ≤ 1 := by
    dsimp only [h]
    by_cases hk : k ∈ A <;>
      simp [hk, abs_le, measureReal_le_one, measureReal_nonneg] <;>
      linarith [measureReal_le_one (μ := μ) (s := A), measureReal_nonneg (μ := μ) (s := A)]
  have intH : Integrable h μ :=
    Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable 1 (ae_of_all _ bh)
  have mean : ∫ k, h k ∂μ = 0 := by
    change (∫ k, A.indicator (fun _ ↦ (1 : ℝ)) k - μ.real A ∂μ) = 0
    rw [integral_sub (integrable_const (1 : ℝ) |>.indicator (Set.to_countable A).measurableSet)
      (integrable_const _), integral_const]
    change (∫ k, A.indicator (1 : ℕ → ℝ) k ∂μ) - _ = 0
    rw [integral_indicator_one (Set.to_countable A).measurableSet]; simp
  have zsum : HasSum (fun k ↦ m k * h k) 0 := by
    rw [← mean]
    simpa [m, μ, poissonMeasure_real_singleton, smul_eq_mul] using
      hasSum_integral_poissonMeasure intH
  let t (k : ℕ) := ∑' j : ℕ, m (j + k) * h (j + k)
  have summ k : Summable (fun j ↦ m (j + k) * h (j + k)) :=
    (summable_nat_add_iff k).mpr zsum.summable
  have t0 : t 0 = 0 := by simpa [t] using zsum.tsum_eq
  have tail_rec k : t k = m k * h k + t (k + 1) := by
    simpa [t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (summ k).tsum_eq_zero_add
  have mass k : (r : ℝ) * m k = (k + 1 : ℕ) * m (k + 1) := by
    simp only [m, μ, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  have bound (k : ℕ) : |t k| ≤ m k * exp r := by
    have s := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    have mj (j : ℕ) : m (j + k) ≤ m k * ((r : ℝ) ^ j / j.factorial) := by
      simp only [m, μ, poissonMeasure_real_singleton, pow_add]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := Nat.le_of_dvd (Nat.factorial_pos (j + k))
        (Nat.factorial_mul_factorial_dvd_factorial_add j k)
      have cr : (j.factorial : ℝ) * k.factorial ≤ (j + k).factorial := by exact_mod_cast hh
      calc
        _ = (exp (-(r : ℝ)) * (r : ℝ) ^ k * (r : ℝ) ^ j) * ((j.factorial : ℝ) * k.factorial) :=
          by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left cr (by positivity)
    calc |t k| ≤ ∑' j, |m (j + k) * h (j + k)| := by exact norm_tsum_le_tsum_norm (summ k).norm
         _ ≤ ∑' j, m k * ((r : ℝ) ^ j / j.factorial) :=
           (summ k).abs.tsum_le_tsum (fun j ↦ by
             rw [abs_mul, abs_of_pos (pos _)]
             exact ((mul_le_mul_of_nonneg_left (bh _) (pos _).le).trans
               (by simpa using mj j))) (s.summable.mul_left _)
         _ = _ := by rw [tsum_mul_left, s.tsum_eq, Real.exp_eq_exp_ℝ]
  let f (k : ℕ) := -t k / ((k : ℝ) * m k)
  refine ⟨f, ?_, ?_⟩
  · intro k; cases k with
    | zero => simp [f, exp_nonneg]
    | succ k =>
      dsimp only [f]
      rw [abs_div, abs_neg, abs_of_pos (mul_pos (by positivity) (pos _)),
        div_le_iff₀ (mul_pos (by positivity) (pos _))]
      apply (bound _).trans; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (mul_nonneg (pos (k + 1)).le (exp_pos (r : ℝ)).le)]
  · intro k
    have a : (r : ℝ) * f (k + 1) = -t (k + 1) / m k := by
      dsimp [f]; rw [← mass]
      field_simp [ne_of_gt (pos k), show (r : ℝ) ≠ 0 from (show 0 < (r : ℝ) from hr).ne']
    have b : (k : ℝ) * f k = -t k / m k := by cases k with
      | zero => simp [f, t0]
      | succ k => dsimp [f]; field_simp
    rw [a, b]; change _ = h k; field_simp [ne_of_gt (pos k)]; linarith [tail_rec k]

variable {n : ℕ}
local notation "Ω" => Pair n → Bool
local notation "G" => fun (p : I) ↦ randomSubsetLaw (fun _ : Pair n ↦ p)

/-- **Triangle indicator.** This $0$–$1$ count tests all three edges of the given
vertex triple in the binomial random graph. Triples are unordered.

Source: Frieze and Karoński, *Introduction to Random Graphs*,
[§5.2, proof of Thm. 5.6, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96), for triangles. -/
@[expose] public def triangle (T : Triple n) (w : Ω) : ℕ := by
  classical exact if w ∈ containsEvent (pairsIn T.val) then 1 else 0

/-- **Number of triangles.** Count vertex triples spanning triangles, not ordered
embeddings; a complete three-vertex graph contributes one, not six.

Source: Frieze and Karoński,
[§5.2, Thm. 5.6, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
@[expose] public def triangleCount (w : Ω) : ℕ := ∑ T : Triple n, triangle T w

/-- **Plant a given triangle.** Turn on the three edges of $T$ while leaving every
other coordinate unchanged. Under independent edge sampling this has the law obtained
by conditioning on $T$ when the conditioning event has positive probability.

Source: triangle coupling constructed here in the indicator framework of Frieze and
Karoński, [§32.3, Thm. 32.12, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719). -/
@[expose] public def plant (T : Triple n) (w : Ω) (e : Pair n) : Bool :=
  if e ∈ pairsIn T.val then true else w e

private lemma tri_prob (T : Triple n) (p : I) :
    (G p).real (containsEvent (pairsIn T.val)) = (p : ℝ) ^ 3 := by
  rw [randomSubsetLaw_real_containsEvent]; simp [card_pairsIn_triple]

private lemma int_tri (p : I) (T : Triple n) : (∫ w, (triangle T w : ℝ) ∂(G p)) = (p : ℝ) ^ 3 := by
  classical
  have eq : (fun w ↦ (triangle T w : ℝ)) = (containsEvent (pairsIn T.val)).indicator 1 := by
    funext w; simp [triangle, Set.indicator]
  rw [eq, integral_indicator_one (measurableSet_containsEvent _), tri_prob]

/-- **Triangle means in the Chen–Stein parametrization.** Each `ChenStein.pr` is $p^3$,
and the expected number of triangles is $\binom n3p^3$. The formula includes $p=0$
and graphs of fewer than three vertices.

Source: the triangle instance of Frieze and Karoński,
[§5.2, Thm. 5.6, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
public theorem means (p : I) : (∀ T : Triple n,
    (ChenStein.pr (G p) triangle T).toReal = (p : ℝ) ^ 3) ∧
    (∫ w, (triangleCount w : ℝ) ∂(G p)) = (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := by
  constructor
  · intro T
    rw [← int_tri p T, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ ↦ Nat.cast_nonneg _))
      (measurable_of_finite _).aestronglyMeasurable]
    simp [ChenStein.pr]
  · simp only [triangleCount, Nat.cast_sum, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      int_tri, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]

private lemma plant_independent (p : I) (T : Triple n) :
    IndepFun (triangle T) (plant T) (G p) := by
  classical
  let S := pairsIn T.val
  let inside (v : S → Bool) : ℕ := if ∀ e, v e = true then 1 else 0
  let outside (v : (Sᶜ : Finset (Pair n)) → Bool) (e : Pair n) :=
    if h : e ∈ S then true else v ⟨e, Finset.mem_compl.mpr h⟩
  have ind : iIndepFun (fun e (w : Ω) ↦ w e) (G p) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have ij := ind.indepFun_finset S Sᶜ disjoint_compl_right (fun e ↦ measurable_pi_apply e)
  have a : triangle T = inside ∘ (fun (w : Ω) (e : S) ↦ w e) := by
    funext w; simp [inside, triangle, containsEvent, S, Subtype.forall]
  rw [a]; exact ij.comp (measurable_of_finite inside) (measurable_of_finite outside)

/-- **Forcing identity.** Multiplying a test function on graphs by the triangle indicator
and taking expectation is $p^3$ times its expectation after planting the triangle. No
division by $p^3$ occurs, so the identity is also valid at zero density.

Source: coupling proved here using the independent coordinates of the binomial graph;
compare Frieze and Karoński, [§32.3, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719). -/
public theorem forcing (p : I) (T : Triple n) (g : Ω → ℝ) :
    (∫ w, (triangle T w : ℝ) * g w ∂(G p)) = (p : ℝ) ^ 3 * ∫ w, g (plant T w) ∂(G p) := by
  classical
  have ij := (plant_independent p T).comp (measurable_of_countable (fun k : ℕ ↦ (k : ℝ)))
    (measurable_of_finite g)
  have ht (w : Ω) : (triangle T w : ℝ) * g w = (triangle T w : ℝ) * g (plant T w) := by
    by_cases hit : w ∈ containsEvent (pairsIn T.val)
    · have same : plant T w = w := by
        funext e; by_cases he : e ∈ pairsIn T.val
        · exact (ite_eq_left he).trans (hit e he).symm
        · exact ite_eq_right he
      rw [same]
    · simp [triangle, hit] at *
  have e := ij.integral_mul_eq_mul_integral (μ := G p)
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
  simp only [Pi.mul_apply, Function.comp_apply] at e
  simp_rw [ht]; rw [e, int_tri]

private lemma eq_on_other (T U : Triple n) (w : Ω) (notAdj : ¬ (shareEdge n).Adj T U) (ne : T ≠ U) :
    triangle U (plant T w) = triangle U w := by
  have dis : Disjoint (pairsIn T.val) (pairsIn U.val) := by by_contra h; exact notAdj ⟨ne, h⟩
  have eq : plant T w ∈ containsEvent (pairsIn U.val) ↔ w ∈ containsEvent (pairsIn U.val) := by
    constructor <;> intro h e he
    · have v := h e he; simpa [plant, Finset.disjoint_right.mp dis he] using v
    · simpa [plant, Finset.disjoint_right.mp dis he] using h e he
  by_cases hw : w ∈ containsEvent (pairsIn U.val)
  · simp [triangle, hw, eq.mpr hw]
  · simp [triangle, hw, mt eq.mp hw]

/-- **No outside dependence for triangles.** In the Chen–Stein setting take the closed
neighbourhood of a triple to be itself and the other triples sharing an edge. Then
$b_3=0$: even conditioning on *all* outside triangle indicators leaves the conditional
mean unchanged. Vertex-sharing without a shared edge creates no dependence.

Source: the dependency graph of Frieze and Karoński,
[§32.3, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719), specialized here to
triangles using the conditional-mean coefficient of Arratia, Goldstein and Gordon (1989). -/
public theorem outside_error_zero (p : I) : ChenStein.b₃ (G p) triangle
    (fun T ↦ {U | U = T ∨ (shareEdge n).Adj T U}) = 0 := by
  classical
  let B (T : Triple n) := {U | U = T ∨ (shareEdge n).Adj T U}
  let μ := G p
  unfold ChenStein.b₃; apply tsum_eq_zero_iff.mpr; intro T
  let m := ChenStein.outsideSigma triangle B T
  let _ : MeasurableSpace Ω := MeasurableSpace.pi
  have sub : m ≤
      (@MeasurableSpace.pi (Pair n) (fun _ ↦ Bool) (fun _ ↦ inferInstance)).comap (plant T) := by
    unfold m ChenStein.outsideSigma; apply iSup₂_le; intro U hu
    have ne : T ≠ U := fun eq ↦ hu (Or.inl eq.symm)
    have na : ¬(shareEdge n).Adj T U := fun a ↦ hu (Or.inr a)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (triangle U) (measurable_of_finite _)
      (funext fun w ↦ (eq_on_other T U w na ne).symm)
  have hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Pair n → Bool)) :=
    sub.trans (measurable_of_finite (plant T)).comap_le
  have ind := indep_of_indep_of_le_right (plant_independent p T) sub
  let center (k : ℕ) := (k : ℝ) - (ChenStein.pr μ triangle T).toReal
  have ms := (measurable_of_countable center).comp (comap_measurable (triangle T))
  have ae := condExp_indep_eq (measurable_of_finite (triangle T)).comap_le hm
    ms.stronglyMeasurable ind
  change ∫⁻ w, ‖μ[fun w ↦ (triangle T w : ℝ) - (ChenStein.pr μ triangle T).toReal | m] w‖ₑ ∂μ = 0
  have e : (∫ w, (triangle T w : ℝ) - (ChenStein.pr μ triangle T).toReal ∂μ) = 0 := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, int_tri,
      (means p).1 T]; simp
  rw [← lintegral_zero (μ := μ)]; apply lintegral_congr_ae; filter_upwards [ae] with w hw
  change μ[fun w ↦ (triangle T w : ℝ) - (ChenStein.pr μ triangle T).toReal | m] w =
      ∫ w, (triangle T w : ℝ) - (ChenStein.pr μ triangle T).toReal ∂μ at hw
  rw [hw, e]; simp

private def mismatch (T : Triple n) := {w : Ω | triangleCount (plant T w) ≠ triangleCount w + 1}

/-- **Coupling error for a planted triangle.** Except on an event of probability at most
$p^3+3np^2$, planting $T$ increases the triangle count by exactly one. Only the original
triangle and other triples sharing one of its edges can cause an exception.

Source: bounded here from the shared-edge dependency graph, as in Frieze and Karoński,
[§32.3, Thm. 32.12, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719). -/
public theorem plant_error (p : I) (T : Triple n) :
    (G p).real {w | triangleCount (plant T w) ≠ triangleCount w + 1} ≤
      (p : ℝ) ^ 3 + 3 * n * (p : ℝ) ^ 2 := by
  classical
  let N := univ.filter fun U ↦ (shareEdge n).Adj T U
  let A (U : Triple n) := containsEvent ((pairsIn U.val) \ (pairsIn T.val))
  have sub : mismatch T ⊆ containsEvent (pairsIn T.val) ∪ ⋃ U ∈ N, A U := by
    intro w bad; by_contra no
    have orig : w ∉ containsEvent (pairsIn T.val) := fun h ↦ no (Or.inl h)
    have none (U : Triple n) (adj : (shareEdge n).Adj T U) : w ∉ A U :=
      fun h ↦ no (Or.inr (Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, adj⟩) h))
    have same (U : Triple n) (ne : U ≠ T) : triangle U (plant T w) = triangle U w := by
      by_cases a : (shareEdge n).Adj T U
      · have v := none U a
        have old : w ∉ containsEvent (pairsIn U.val) :=
          fun h ↦ v (fun e he ↦ h e (mem_sdiff.mp he).1)
        have new : plant T w ∉ containsEvent (pairsIn U.val) :=
          fun h ↦ v (fun e he ↦ by
            simpa [plant, (mem_sdiff.mp he).2] using h e (mem_sdiff.mp he).1)
        simp [triangle, old, new]
      · exact eq_on_other T U w a ne.symm
    apply bad
    have hit : plant T w ∈ containsEvent (pairsIn T.val) := fun e he ↦ by simp [plant, he]
    unfold triangleCount
    rw [← sum_erase_add _ _ (mem_univ T),
      ← sum_erase_add _ (fun U ↦ triangle U w) (mem_univ T)]
    rw [sum_congr rfl (fun U hu ↦ same U (ne_of_mem_erase hu))]; simp [triangle, orig, hit]
  have prob (U : Triple n) (adj : (shareEdge n).Adj T U) : (G p).real (A U) ≤ (p : ℝ) ^ 2 := by
    have cards := card_sdiff_add_card_inter (pairsIn U.val) (pairsIn T.val)
    have cap := card_union_add_card_inter (pairsIn U.val) (pairsIn T.val)
    have hu := five_le_card_union adj.1.symm
    change 5 ≤ ((pairsIn U.val) ∪ (pairsIn T.val)).card at hu
    rw [show (pairsIn U.val).card = 3 from card_pairsIn_triple U] at cards cap
    rw [show (pairsIn T.val).card = 3 from card_pairsIn_triple T] at cap
    rw [show (G p).real (A U) = (p : ℝ) ^ (((pairsIn U.val) \ (pairsIn T.val)).card)
      by simp [A, randomSubsetLaw_real_containsEvent]]
    exact pow_le_pow_of_le_one p.2.1 p.2.2 (by omega)
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_union_le ..).trans; rw [tri_prob]; apply add_le_add_right
  apply (measureReal_biUnion_finset_le ..).trans
  calc ∑ U ∈ N, (G p).real (A U) ≤ ∑ _U ∈ N, (p : ℝ) ^ 2 :=
        sum_le_sum (fun U h ↦ prob U (mem_filter.mp h).2)
       _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast card_shareEdge_le T

private lemma biased (p : I) (f : ℕ → ℝ) :
    (∫ w, (triangleCount w : ℝ) * f (triangleCount w) ∂(G p)) =
      ∑ T : Triple n, (p : ℝ) ^ 3 * ∫ w, f (triangleCount (plant T w)) ∂(G p) := by
  calc _ = ∫ w, ∑ T : Triple n, (triangle T w : ℝ) * f (triangleCount w) ∂(G p) := by
         apply integral_congr_ae; filter_upwards with w
         rw [← sum_mul]; congr 1; simp [triangleCount]
       _ = _ := by
         rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
         exact sum_congr rfl (fun T _ ↦ forcing p T (fun w ↦ f (triangleCount w)))

private lemma forced_test (p : I) (T : Triple n) {B : ℝ} {f : ℕ → ℝ} (bound : ∀ k, |f k| ≤ B) :
    |(∫ w, f (triangleCount w + 1) ∂(G p)) - ∫ w, f (triangleCount (plant T w)) ∂(G p)| ≤
      2 * B * ((p : ℝ) ^ 3 + 3 * n * (p : ℝ) ^ 2) := by
  classical
  let μ := G p
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  calc _ ≤ ∫ w, |f (triangleCount w + 1) - f (triangleCount (plant T w))| ∂μ :=
        abs_integral_le_integral_abs
       _ ≤ ∫ w, 2 * B * (mismatch T).indicator (1 : Ω → ℝ) w ∂μ := by
         apply integral_mono Integrable.of_finite Integrable.of_finite
         intro w; dsimp only; by_cases bad : w ∈ mismatch T
         · rw [Set.indicator_of_mem bad, Pi.one_apply, mul_one]
           linarith [abs_sub (f (triangleCount w + 1)) (f (triangleCount (plant T w))),
             bound (triangleCount w + 1), bound (triangleCount (plant T w))]
         · have eq : triangleCount (plant T w) = triangleCount w + 1 :=
             by simpa [mismatch] using bad
           simp [eq, Set.indicator_of_notMem bad]
       _ ≤ _ := by
         rw [integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet]
         exact mul_le_mul_of_nonneg_left (plant_error p T)
           (mul_nonneg (by norm_num) ((abs_nonneg _).trans (bound 0)))

private lemma event_bound (p : I) (r : ℝ≥0) (hr : 0 < r) (A : Set ℕ) :
    |(G p).real (triangleCount ⁻¹' A) - (poissonMeasure r).real A| ≤
      exp r * |(r : ℝ) - (n.choose 3 : ℝ) * (p : ℝ) ^ 3| +
      2 * exp r * ((n.choose 3 : ℝ) * (p : ℝ) ^ 3) * ((p : ℝ) ^ 3 + 3 * n * (p : ℝ) ^ 2) := by
  classical
  obtain ⟨f, bd, stein⟩ := stein_test r hr A
  let μ := G p
  let q := (n.choose 3 : ℝ) * (p : ℝ) ^ 3
  let F := ∫ w, f (triangleCount w + 1) ∂μ
  let D (T : Triple n) := F - ∫ w, f (triangleCount (plant T w)) ∂μ
  have hF : |F| ≤ exp r := by
    apply (abs_integral_le_integral_abs ..).trans
    simpa using integral_mono (μ := μ) (f := fun w ↦ |f (triangleCount w + 1)|)
      (g := fun _ ↦ exp r)
      Integrable.of_finite Integrable.of_finite (fun w ↦ bd _)
  have ident : μ.real (triangleCount ⁻¹' A) - (poissonMeasure r).real A =
      ((r : ℝ) - q) * F + ∑ T : Triple n, (p : ℝ) ^ 3 * D T := by
    have e (w : Ω) : (triangleCount ⁻¹' A).indicator (1 : Ω → ℝ) w =
      A.indicator 1 (triangleCount w) := rfl
    calc _ = ∫ w, (triangleCount ⁻¹' A).indicator (1 : Ω → ℝ) w - (poissonMeasure r).real A ∂μ := by
           rw [integral_sub Integrable.of_finite Integrable.of_finite,
             integral_indicator_one (Set.toFinite _).measurableSet, integral_const]; simp
         _ = ∫ w, (r : ℝ) * f (triangleCount w + 1) -
             (triangleCount w : ℝ) * f (triangleCount w) ∂μ := by
           apply integral_congr_ae; exact ae_of_all _ (fun w ↦ by dsimp only; rw [e, stein])
         _ = _ := by
           rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
             biased (n := n)]
           dsimp only [D]
           simp_rw [mul_sub]
           rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin,
             nsmul_eq_mul]
           dsimp [F, q, μ]; ring
  rw [ident]; apply (abs_add_le ..).trans; apply add_le_add
  · rw [abs_mul, mul_comm (exp _)]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
  · apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _T : Triple n, (p : ℝ) ^ 3 * (2 * exp r * ((p : ℝ) ^ 3 + 3 * n * (p : ℝ) ^ 2)) := by
           apply sum_le_sum; intro T _
           rw [abs_mul, abs_of_nonneg (pow_nonneg p.2.1 _)]
           exact mul_le_mul_of_nonneg_left (forced_test p T bd) (pow_nonneg p.2.1 _)
         _ = _ := by
           simp only [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin,
             nsmul_eq_mul]; ring

/-- **Finite triangle-count Poisson approximation.** With $q=\binom n3p^3$ and an
arbitrary positive comparison rate $r$, the total variation error is at most
$e^r|r-q|+2e^r q(p^3+3np^2)$. In particular, at $r=q>0$ only the planted-triangle
error remains. This uses a bounded Stein solution, not the optimal Stein factor.

Source: triangle-specific bound derived here; compare Frieze and Karoński,
[§32.3, Thm. 32.12, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719)
for the stronger general dependency-graph inequality. -/
public theorem totalVariation_le (p : I) (r : ℝ≥0) (hr : 0 < r) :
    totalVariationDist ((G p).map triangleCount) (poissonMeasure r) ≤
      exp r * |(r : ℝ) - (n.choose 3 : ℝ) * (p : ℝ) ^ 3| +
      2 * exp r * ((n.choose 3 : ℝ) * (p : ℝ) ^ 3) * ((p : ℝ) ^ 3 + 3 * n * (p : ℝ) ^ 2) := by
  apply ciSup_le; intro A; change |((G p).map triangleCount).real A.val - _| ≤ _
  rw [map_measureReal_apply (measurable_of_finite _) A.property]; exact event_bound p r hr A.val

open Classical in
/-- **Connection to graph cliques.** The random-subset triangle count is the cardinality
of the three-clique finset of the sampled simple graph.

Source: graph interpretation of the indicator count in Frieze and Karoński,
[§5.2, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
public theorem count_eq_cliques (w : Ω) :
    triangleCount w = ((pairGraph w).cliqueFinset 3).card := by
  classical
  simp only [triangleCount, triangle, sum_boole]
  apply Finset.card_bij (fun (T : Triple n) _ ↦ T.val)
  · intro T ht
    exact SimpleGraph.mem_cliqueFinset_iff.mpr
      ((mem_containsEvent_iff_isNClique w _ T.2).mp (mem_filter.mp ht).2)
  · intro i _ j _ eq; exact Subtype.ext eq
  · intro S hS; have h := SimpleGraph.mem_cliqueFinset_iff.mp hS
    exact ⟨⟨S, h.2⟩, mem_filter.mpr ⟨mem_univ _,
      (mem_containsEvent_iff_isNClique w _ h.2).mpr h⟩, rfl⟩

/-- **Finite-size rate in the sparse triangle regime.** If $3\le n$, $0<p$ and
$np\le C$, comparison with the Poisson law of the exact mean $q$ costs at most
$2e^{C^3/6}(C^3/6)(C+3C^2)/n$ in total variation. The constant is not sharp.

Source: consequence derived here of the planted-triangle bound. Compare Frieze and
Karoński, [§32.3, p. 709](https://www.math.cmu.edu/~af1p/Book.pdf#page=719). -/
public theorem sparse_rate (hn : 3 ≤ n) (p : I) (hp : 0 < (p : ℝ)) (C : ℝ) (cap : (n : ℝ) * p ≤ C) :
    let q : ℝ≥0 := ⟨(n.choose 3 : ℝ) * (p : ℝ) ^ 3, by positivity⟩
    totalVariationDist ((G p).map triangleCount) (poissonMeasure q) ≤
      (2 * exp (C ^ 3 / 6) * (C ^ 3 / 6) * (C + 3 * C ^ 2)) / n := by
  intro q; have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cc : 0 ≤ C := (mul_nonneg npos.le hp.le).trans cap
  have qpos : 0 < q := by
    change 0 < (n.choose 3 : ℝ) * (p : ℝ) ^ 3
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn)) (pow_pos hp _)
  have qle : (q : ℝ) ≤ C ^ 3 / 6 := by
    have cho := Nat.choose_le_pow_div (α := ℝ) 3 n; norm_num [Nat.factorial] at cho
    change _ * _ ≤ _; calc
      _ ≤ ((n : ℝ) ^ 3 / 6) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_right cho (by positivity)
      _ = ((n : ℝ) * p) ^ 3 / 6 := by ring
      _ ≤ _ := by gcongr
  have h := totalVariation_le (n := n) p q qpos
  have val : (q : ℝ) = (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := rfl
  rw [← val, sub_self, abs_zero, mul_zero, zero_add] at h; apply h.trans
  rw [mul_div_assoc]
  refine mul_le_mul (b := 2 * exp (C ^ 3 / 6) * (C ^ 3 / 6))
    (d := (C + 3 * C ^ 2) / n) ?_ ?_ (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr qle) (by norm_num))
      qle q.2 (by positivity)
  · rw [le_div_iff₀ npos]
    have p3 : (p : ℝ) ^ 3 ≤ p :=
      by simpa using pow_le_pow_of_le_one p.2.1 p.2.2 (show 1 ≤ 3 by decide)
    calc
      _ ≤ ((p : ℝ) + 3 * n * (p : ℝ) ^ 2) * n := by gcongr
      _ = (n : ℝ) * p + 3 * ((n : ℝ) * p) ^ 2 := by ring
      _ ≤ _ := by gcongr

private lemma algebra (n : ℕ) (hn : 2 ≤ n) (p : ℝ) :
    (n.choose 3 : ℝ) * p ^ 3 = ((n : ℝ) * p) * ((n : ℝ) * p - p) * ((n : ℝ) * p - 2 * p) / 6 := by
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_mul, Nat.cast_sub hn,
    Nat.cast_sub (show 1 ≤ n by omega)] at h
  linear_combination - (p ^ 3 / 6) * h

private lemma limit_error (p : ℕ → I) (c : ℝ≥0)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 (c : ℝ))) :
    let r := (c : ℝ) ^ 3 / 6
    Tendsto (fun n ↦ exp r*|r - (n.choose 3 : ℝ) * (p n : ℝ) ^ 3|+
      2 * exp r * ((n.choose 3 : ℝ) * (p n : ℝ) ^ 3) * ((p n : ℝ) ^ 3 + 3 * n * (p n : ℝ) ^ 2))
        atTop (𝓝 0) := by
  intro r
  have zero : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have h := hp.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)); rw [mul_zero] at h
    apply h.congr'; filter_upwards [eventually_gt_atTop 0] with n hn; field_simp
  have mean : Tendsto (fun n ↦ (n.choose 3 : ℝ) * (p n : ℝ) ^ 3) atTop (𝓝 r) := by
    have h := ((hp.mul (hp.sub zero)).mul (hp.sub (zero.const_mul 2))).div_const 6
    simp only [mul_zero, sub_zero] at h; rw [show (c : ℝ) * c * c / 6 = r by dsimp [r]; ring] at h
    apply h.congr'; filter_upwards [eventually_ge_atTop 2] with n hn; exact (algebra n hn _).symm
  have err : Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ 3 + 3 * n * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := (zero.pow 3).add ((hp.mul zero).const_mul 3)
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at h
    apply h.congr; intro n; ring
  have z := (((tendsto_const_nhds (x := r)).sub mean).abs.const_mul (exp r)).add
    ((mean.const_mul (2 * exp r)).mul err)
  simpa using z

/-- **Critical triangle-count law in total variation.** If $np_n\to c>0$, the number
of triangles in $G(n,p_n)$ tends in total variation to a Poisson variable of mean
$c^3/6$. The factor six is the automorphism count of an unordered triangle.

Source: Frieze and Karoński,
[§5.2, Thm. 5.6, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96)
for the strictly balanced subgraph limit in distribution. The triangle case in total
variation is proved here by forcing its edges, using the setting of §32.3, Thm. 32.12. -/
public theorem critical_law (p : ℕ → I) {c : ℝ≥0} (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun n ↦ totalVariationDist ((randomSubsetLaw (fun _ : Pair n ↦ p n)).map triangleCount)
      (poissonMeasure (c ^ 3 / 6))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n ↦ totalVariationDist_nonneg)
    (fun n ↦ totalVariation_le (n := n) (p n) (c ^ 3 / 6) (by positivity))
  simpa using limit_error p c hp

/-- **Critical probability of being triangle-free.** If $np_n\to c>0$, the probability
that the sampled graph is triangle-free tends to $\exp(-c^3/6)$.

Source: zero-count case of Frieze and Karoński,
[§5.2, Thm. 5.6, p. 86](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
public theorem critical_void (p : ℕ → I) {c : ℝ≥0} (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | (pairGraph w).CliqueFree 3})
      atTop (𝓝 (exp (-((c : ℝ) ^ 3 / 6)))) := by
  classical
  have abs0 := squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ event_bound (n := n) (p n) (c ^ 3 / 6) (by positivity) {0})
    (by simpa using limit_error p c hp)
  have eq (n : ℕ) : (triangleCount (n := n)) ⁻¹' {0} = {w | (pairGraph w).CliqueFree 3} := by
    ext w; change triangleCount w = 0 ↔ _
    rw [count_eq_cliques, card_eq_zero, SimpleGraph.cliqueFinset_eq_empty_iff]
    rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [Real.dist_eq, eq, poissonMeasure_real_singleton] using abs0

end MathlibExt.Combinatorics.RandomGraphTrianglePoisson
