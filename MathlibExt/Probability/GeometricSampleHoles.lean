/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Holes in an iid geometric sample

Labels start at zero. For a nonempty sample the span is one plus its maximum, so its number
of unobserved labels below the maximum is the span minus the number of distinct observations.
Working with finite sets also gives an empty span for an empty sample.
-/

namespace ProbabilityTheory.GeometricSample

open MeasureTheory Finset Filter
open scoped unitInterval Topology ENNReal

/-- **Unoccupied labels below the sample maximum.** In a sample $x_0,\ldots,x_{n-1}$ of
nonnegative integer labels, take the labels reached or passed by an observation and discard
those actually observed. The empty sample has no holes.

Source: Ben-Hamou, Boucheron and Ohannessian, *Concentration inequalities in the infinite urn
scheme for occupancy counts and the missing mass, with applications*,
[§4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19), use
one-based labels and the difference between the sample maximum and the occupied count.
Louchard and Prodinger, [*The number of gaps in sequences of geometrically distributed
random variables*, §1, p. 2](https://www.math.tugraz.at/~prodinger/gaps10.pdf#page=2),
call each missing label below the last occupied urn a gap in the weak sense. -/
@[expose] public def holes {n : ℕ} (x : Fin n → ℕ) : Finset ℕ :=
  (univ.biUnion fun i ↦ range (x i + 1)) \ univ.image x

private abbrev hit (n : ℕ) (x : ℝ) := 1 - (1 - x) ^ n

private lemma hit_bounds (n : ℕ) {x : ℝ} (h : x ∈ Set.Icc 0 1) :
    hit n x ∈ Set.Icc 0 (n * x) := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h.2) (by linarith [h.1])), ?_⟩
  have bern := one_add_mul_le_pow (show -2 ≤ -x by linarith [h.2]) n
  simp only [hit, sub_eq_add_neg]; linarith [show (1 + -x) ^ n = (1 - x) ^ n by rfl]

private lemma hit_mono (n : ℕ) {x y : ℝ} (le : x ≤ y) (hy : y ≤ 1) : hit n x ≤ hit n y :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy) (by linarith) n) _

private lemma hit_concave (n : ℕ) {x y u v : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (one : u + v = 1) :
    u * hit n x + v * hit n y ≤ hit n (u * x + v * y) := by
  have H := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.mpr (sub_nonneg.mpr hx))
    (Set.mem_Ici.mpr (sub_nonneg.mpr hy)) hu hv one
  simp only [smul_eq_mul] at H
  have eq : u * (1 - x) + v * (1 - y) = 1 - (u * x + v * y) := by linarith
  rw [eq] at H; unfold hit; linarith

private lemma series (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (h1 : a < 1) (hc : c ∈ Set.Icc 0 1) :
    Summable (fun j : ℕ ↦ hit n (c * a ^ j)) := by
  have H := (summable_geometric_of_lt_one ha h1).mul_left ((n : ℝ) * c)
  apply Summable.of_nonneg_of_le _ _ H
  · intro j; apply (hit_bounds _ ⟨mul_nonneg hc.1 (pow_nonneg ha j),
      (mul_le_of_le_one_right hc.1 (pow_le_one₀ ha h1.le)).trans hc.2⟩).1
  · intro j; rw [mul_assoc]; exact (hit_bounds _ ⟨mul_nonneg hc.1 (pow_nonneg ha j),
      (mul_le_of_le_one_right hc.1 (pow_le_one₀ ha h1.le)).trans hc.2⟩).2

private lemma pow_series (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    Summable (fun j : ℕ ↦ hit n (a ^ j)) := by
  simpa only [one_mul] using series n ha h1 (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)

private lemma unit_bounds {q : unitInterval} (hq : q ≠ 0) :
    0 ≤ 1 - (q : ℝ) ∧ 1 - (q : ℝ) < 1 := by
  have H : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.mpr hq
  exact ⟨sub_nonneg.mpr q.property.2, by linarith⟩

/-- **Geometric hole profile.** For geometric success parameter $q>0$, put $a=1-q$ and
$H_n(x)=1-(1-x)^n$. The expected number of holes is the sum over labels $j\ge0$ of
$H_n(a^j)-H_n(q a^j)$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§1, p. 3; §4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19),
for the occupancy expectation and maximum comparison. The series subtracts the chance
of observing label $j$ from the chance of reaching or passing it. -/
@[expose] public noncomputable def holeProfile (q : unitInterval) (n : ℕ) : ℝ :=
  ∑' j : ℕ, ((1 - (1 - (1 - (q : ℝ)) ^ j) ^ n) - (1 - (1 - q * (1 - (q : ℝ)) ^ j) ^ n))

private lemma profile_diff (q : unitInterval) (hq : q ≠ 0) (n : ℕ) :
    holeProfile q n = (∑' j : ℕ, hit n ((1 - (q : ℝ)) ^ j)) -
      ∑' j : ℕ, hit n ((q : ℝ) * (1 - q) ^ j) := by
  obtain ⟨a0, a1⟩ := unit_bounds hq
  exact (pow_series n a0 a1).tsum_sub (series n a0 a1 q.property)

private lemma geom_below (q : unitInterval) (hq : q ≠ 0) (j : ℕ) :
    (geometricMeasure q).real (Set.Iio j) = 1 - (1 - (q : ℝ)) ^ j := by
  rw [show Set.Iio j = (range j : Set ℕ) by ext; simp, ← sum_measureReal_singleton]
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih, geometricMeasure_real_singleton hq, pow_succ]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma no_draw {n : ℕ} (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ) (ν : Measure ℕ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (s : Set ℕ) :
    μ.real (⋂ i, X i ⁻¹' s) = ν.real s ^ n := by
  have ms := s.to_countable.measurableSet
  have e : (⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' s) = ⋂ i, X i ⁻¹' s := by simp
  rw [measureReal_def, ← e, hi.measure_inter_preimage_eq_mul univ (fun _ _ ↦ ms),
    ENNReal.toReal_prod]
  simp [fun i ↦ (hx i).measure_preimage ms.nullMeasurableSet, measureReal_def]

omit [MeasurableSpace Ω] in
private lemma hole_event {n : ℕ} (X : Fin n → Ω → ℕ) (j : ℕ) :
    {ω | j ∈ holes (fun i : Fin n ↦ X i ω)} =
      (⋂ i, X i ⁻¹' ({j}ᶜ : Set ℕ)) \ (⋂ i, X i ⁻¹' Set.Iio j) := by
  ext ω
  change j ∈ holes (fun i : Fin n ↦ X i ω) ↔ _
  simp [holes]; grind

/-- **Mean number of holes in independent geometric draws.** The expected count of missing
labels below the maximum in $n$ iid zero-based geometric draws is the geometric hole profile.
The expected count for $n=0$ is zero. Independence and the common law concern only the
$n$ observed coordinates.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19), for the
comparison of the two expectations. This formula uses finite independent draws. -/
public theorem integral_card_holes (q : unitInterval) (hq : q ≠ 0) {n : ℕ} (X : Fin n → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ (geometricMeasure q)) :
    (∫ ω, ((holes (fun i : Fin n ↦ X i ω)).card : ℝ) ∂μ) = holeProfile q n := by
  have := hi.isProbabilityMeasure
  let E (j : ℕ) := {ω | j ∈ holes (fun i : Fin n ↦ X i ω)}
  let atom (j : ℕ) := (E j).indicator (fun _ ↦ (1 : ℝ))
  have ms (s : Set ℕ) : MeasurableSet (⋂ i, X i ⁻¹' s) :=
    MeasurableSet.iInter fun i ↦ (hx i).measurable s.to_countable.measurableSet
  have he j : MeasurableSet (E j) := by
    rw [show E j = _ from hole_event X j]; exact (ms _).diff (ms _)
  have prob j : μ.real (E j) = hit n ((1 - q : ℝ) ^ j) - hit n ((q : ℝ) * (1 - q) ^ j) := by
    have sub : (⋂ i, X i ⁻¹' Set.Iio j) ⊆ ⋂ i, X i ⁻¹' ({j}ᶜ : Set ℕ) := by
      intro ω h; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio] at h
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun i ↦ (h i).ne
    rw [show E j = _ from hole_event X j, measureReal_sdiff sub (ms _), no_draw X hi _ hx,
      no_draw X hi _ hx, geom_below q hq, probReal_compl_eq_one_sub (measurableSet_singleton _),
      geometricMeasure_real_singleton hq]; unfold hit; rw [mul_comm ((1 - (q : ℝ)) ^ j)]; ring
  have integral (j) : (∫ ω, atom j ω ∂μ) = μ.real (E j) := integral_indicator_one (he j)
  have hn j ω : 0 ≤ atom j ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have S : Summable (fun j ↦ μ.real (E j)) := by
    simp_rw [prob]; obtain ⟨a0, a1⟩ := unit_bounds hq
    exact (pow_series n a0 a1).sub (series n a0 a1 q.property)
  have H := integral_tsum_of_summable_integral_norm (μ := μ) (F := atom)
    (fun j ↦ (integrable_const (1 : ℝ)).indicator (he j)) (by
      simpa only [Real.norm_of_nonneg (hn _ _), integral] using S)
  have count (ω) : ∑' j, atom j ω = ((holes (fun i : Fin n ↦ X i ω)).card : ℝ) := by
    let s := holes (fun i : Fin n ↦ X i ω)
    have E0 (j) (hj : j ∉ s) : atom j ω = 0 := Set.indicator_of_notMem (s := E j) hj _
    have E1 (j) (hj : j ∈ s) : atom j ω = 1 := Set.indicator_of_mem (s := E j) hj _
    rw [tsum_eq_sum (s := s) E0]; exact (sum_congr rfl E1).trans (by simp [s])
  simp_rw [count] at H; rw [← H]; unfold holeProfile; simp_rw [integral, prob]

private lemma hit_le_one (n : ℕ) {x : ℝ} (hx : x ≤ 1) : hit n x ≤ 1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr hx) _)

-- Split the first m levels from a geometrically scaled discovery series.
private lemma shift (n m : ℕ) {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    (∑' j : ℕ, hit n (a ^ j)) - (∑' j : ℕ, hit n (a ^ m * a ^ j)) =
      ∑ j ∈ range m, hit n (a ^ j) := by
  have h := (pow_series n ha h1).sum_add_tsum_nat_add m
  simp only [pow_add, mul_comm (a ^ _) (a ^ m)] at h; linarith

private lemma scale_mono (n : ℕ) {a x y : ℝ} (ha : 0 ≤ a) (h1 : a < 1)
    (hx : 0 ≤ x) (hy : y ≤ 1) (xy : x ≤ y) :
    (∑' j : ℕ, hit n (x * a ^ j)) ≤ ∑' j : ℕ, hit n (y * a ^ j) := by
  apply (series n ha h1 ⟨hx, xy.trans hy⟩).tsum_le_tsum _ (series n ha h1 ⟨hx.trans xy, hy⟩)
  intro j; exact hit_mono n (mul_le_mul_of_nonneg_right xy (pow_nonneg ha _))
    ((mul_le_of_le_one_right (hx.trans xy) (pow_le_one₀ ha h1.le)).trans hy)

/-- **Geometric maximum versus distinct labels.** For $n$ independent geometric draws with
success probability $0<q\le1$, the expected number of holes lies between zero and
$(a/q^2)(1-a^n)$, where $a=1-q$. In particular the difference
between the expected one-based maximum and the expected distinct count never exceeds $a/q^2$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19), for the uniform
bound when $0<q<1$. The finite-sample factor and the endpoint $q=1$ are proved here. -/
public theorem holeProfile_bounds (q : unitInterval) (hq : q ≠ 0) (n : ℕ) :
    0 ≤ holeProfile q n ∧ holeProfile q n ≤ (1 - (q : ℝ)) / q ^ 2 * (1 - (1 - (q : ℝ)) ^ n) := by
  let a := 1 - (q : ℝ)
  let d := a / (q : ℝ) ^ 2
  obtain ⟨ha, h1⟩ := unit_bounds hq
  have qp : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.mpr hq
  have dn : 0 ≤ d := div_nonneg ha (sq_nonneg _)
  have dp : 0 < 1 + d := by linarith
  have S := pow_series n ha h1
  have T := series n ha h1 q.property
  let f (j : ℕ) := hit n (a ^ j)
  let g (j : ℕ) := hit n ((q : ℝ) * a ^ j)
  change Summable f at S; change Summable g at T
  have next : Summable (fun j ↦ g (j + 1)) := (summable_nat_add_iff 1).2 T
  have term (j : ℕ) : f j - g j ≤ d * (g j - g (j + 1)) := by
    let x := a ^ j
    have x1 : x ≤ 1 := pow_le_one₀ ha h1.le
    have y1 : (q : ℝ) * a * x ≤ 1 := (mul_le_of_le_one_right (mul_nonneg qp.le ha) x1).trans
      ((mul_le_of_le_one_right qp.le h1.le).trans q.property.2)
    have sum : 1 / (1 + d) + d / (1 + d) = 1 := by field_simp [dp.ne']
    have scale : 1 / (1 + d) * x + d / (1 + d) * ((q : ℝ) * a * x) = (q : ℝ) * x := by
      field_simp [dp.ne']; dsimp [d, a]; field_simp [qp.ne']; ring
    have h := hit_concave n x1 y1 (by positivity : 0 ≤ 1 / (1 + d)) (div_nonneg dn dp.le) sum
    rw [scale] at h
    change hit n x - hit n ((q : ℝ) * x) ≤ d * (hit n ((q : ℝ) * x) - hit n ((q : ℝ) * a ^ (j + 1)))
    rw [show (q : ℝ) * a ^ (j + 1) = (q : ℝ) * a * x by dsimp [x]; rw [pow_succ]; ring]
    generalize hit n x = X at h ⊢
    generalize hit n ((q : ℝ) * a * x) = Y at h ⊢
    generalize hit n ((q : ℝ) * x) = Z at h ⊢
    field_simp [dp.ne'] at h; linarith
  rw [profile_diff q hq n]; change 0 ≤ (∑' i, f i) - ∑' i, g i ∧ _
  refine ⟨sub_nonneg.mpr (T.tsum_le_tsum (fun j ↦ hit_mono n
    (mul_le_of_le_one_left (pow_nonneg ha j) q.property.2) (pow_le_one₀ ha h1.le)) S), ?_⟩
  have bound := (S.sub T).tsum_le_tsum term ((T.sub next).mul_left d)
  rw [S.tsum_sub T, tsum_mul_left, T.tsum_sub next] at bound
  have tel := T.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at tel
  change (∑' i, f i) - (∑' i, g i) ≤ d * hit n q
  have e0 : g 0 = hit n q := by simp [g]
  rw [← e0]; rwa [show (∑' i, g i) - (∑' i, g (i + 1)) = g 0 by linarith] at bound

/-- **Bounds from shifting the geometric tail.** Put $a=1-q$. When $a^{m+1}\le q\le a^m$,
the expected hole count lies between the first $m$ and the first $m+1$ terms of the span
series $\sum_{j\ge0}[1-(1-a^j)^n]$. In particular it is at most $m+1$ for every sample size.

Source: derived here from the geometric frequencies in Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19). -/
public theorem holeProfile_shift_bounds (q : unitInterval) (hq : q ≠ 0) (n m : ℕ)
    (lo : (1 - (q : ℝ)) ^ (m + 1) ≤ q) (hi : (q : ℝ) ≤ (1 - q) ^ m) :
    (∑ j ∈ range m, (1 - (1 - (1 - (q : ℝ)) ^ j) ^ n)) ≤ holeProfile q n ∧
      holeProfile q n ≤ ∑ j ∈ range (m + 1), (1 - (1 - (1 - (q : ℝ)) ^ j) ^ n) := by
  obtain ⟨ha, h1⟩ := unit_bounds hq
  rw [profile_diff q hq, ← shift n m ha h1, ← shift n (m + 1) ha h1]
  exact ⟨sub_le_sub_left (scale_mono n ha h1 q.property.1 (pow_le_one₀ ha h1.le) hi) _,
    sub_le_sub_left (scale_mono n ha h1 (pow_nonneg ha _) q.property.2 lo) _⟩

/-- **Exact shift identity.** If $q=(1-q)^m$, the expected hole count is exactly the sum
of the first $m$ terms $1-(1-(1-q)^j)^n$. As the sample size tends to infinity this mean
tends to $m$.

Source: integer shifts telescope in the geometric model of Ben-Hamou, Boucheron and
Ohannessian, [§4.3.1, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19). For the one-step
case, the mean one also follows from Louchard and Prodinger, [§2.2.3, (18), p. 14](https://www.math.tugraz.at/~prodinger/gaps10.pdf#page=14). -/
public theorem holeProfile_exact_shift (q : unitInterval) (hq : q ≠ 0) (m : ℕ)
    (res : (q : ℝ) = (1 - q) ^ m) :
    (∀ n, holeProfile q n = ∑ j ∈ range m, (1 - (1 - (1 - (q : ℝ)) ^ j) ^ n)) ∧
      Tendsto (holeProfile q) atTop (𝓝 (m : ℝ)) := by
  obtain ⟨ha, h1⟩ := unit_bounds hq
  have E (n) := shift n m ha h1
  have exact' (n) : holeProfile q n = ∑ j ∈ range m, hit n ((1 - (q : ℝ)) ^ j) := by
    rw [profile_diff q hq]; convert E n using 1; congr 2; funext j
    rw [show (q : ℝ) * (1 - q) ^ j = (1 - q) ^ m * (1 - q) ^ j from congrArg (· * _) res]
  refine ⟨exact', ?_⟩
  by_cases h : (q : ℝ) = 1
  · have hm : m = 0 := by by_contra! ne; simp [h, zero_pow ne] at res
    subst m
    have zero : holeProfile q = fun _ ↦ (0 : ℝ) := funext fun n ↦ by simpa using exact' n
    rw [zero]; simp
  have a : 0 < 1 - (q : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.property.2 h)
  have lim (j : ℕ) : Tendsto (fun n ↦ hit n ((1 - (q : ℝ)) ^ j)) atTop (𝓝 1) := by
    have pow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr (pow_le_one₀ ha h1.le (n := j)))
      (by linarith [pow_pos a j] : 1 - (1 - (q : ℝ)) ^ j < 1)
    simpa [hit] using (tendsto_const_nhds (x := (1 : ℝ))).sub pow
  have L : Tendsto (fun n ↦ ∑ j ∈ range m, hit n ((1 - (q : ℝ)) ^ j)) atTop (𝓝 (m : ℝ)) := by
    simpa using tendsto_finsetSum (range m) (fun j _ ↦ lim j)
  exact L.congr fun n ↦ (exact' n).symm

/-- **Interpolated shift bound.** Write $a=1-q$. If $q=(1-w)a^m+w a^{m+1}$ with $0\le w\le1$,
then the mean hole count is at most $\sum_{j<m} H_n(a^j)+w H_n(a^m)$, where
$H_n(x)=1-(1-x)^n$. In particular it is at most $m+w$ uniformly in $n$.

Source: derived here using the geometric frequencies in Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19). -/
public theorem holeProfile_interpolated (q : unitInterval) (hq : q ≠ 0) (n m : ℕ) (w : ℝ)
    (hw : w ∈ Set.Icc 0 1) (mix : (q : ℝ) = (1 - w) * (1 - q) ^ m + w * (1 - q) ^ (m + 1)) :
    holeProfile q n ≤ (∑ j ∈ range m, (1 - (1 - (1 - (q : ℝ)) ^ j) ^ n)) +
      w * (1 - (1 - (1 - (q : ℝ)) ^ m) ^ n) ∧
      holeProfile q n ≤ m + w := by
  let a := 1 - (q : ℝ)
  obtain ⟨a0, a1⟩ := unit_bounds hq
  let F (k : ℕ) (j : ℕ) := hit n (a ^ k * a ^ j)
  let G (j : ℕ) := hit n ((q : ℝ) * a ^ j)
  have pow01 (k : ℕ) : a ^ k ∈ Set.Icc 0 1 := ⟨pow_nonneg a0 _, pow_le_one₀ a0 a1.le⟩
  have fs (k : ℕ) : Summable (F k) := series n a0 a1 (pow01 k)
  have gs : Summable G := series n a0 a1 q.property
  have term j : (1 - w) * F m j + w * F (m + 1) j ≤ G j := by
    have B k : a ^ k * a ^ j ≤ 1 :=
      (mul_le_of_le_one_right (pow01 k).1 (pow01 j).2).trans (pow01 k).2
    have E : (1 - w) * (a ^ m * a ^ j) + w * (a ^ (m + 1) * a ^ j) = (q : ℝ) * a ^ j := by
      calc _ = ((1 - w) * a ^ m + w * a ^ (m + 1)) * a ^ j := by ring
           _ = _ := congrArg (· * a ^ j) mix.symm
    simpa only [F, G, E] using hit_concave n (B m) (B (m + 1)) (sub_nonneg.2 hw.2) hw.1 (by ring)
  have H := (((fs m).mul_left (1 - w)).add ((fs (m + 1)).mul_left w)).tsum_le_tsum term gs
  rw [((fs m).mul_left (1 - w)).tsum_add ((fs (m + 1)).mul_left w),
    tsum_mul_left, tsum_mul_left] at H
  let S := ∑' j : ℕ, hit n (a ^ j)
  let pre := ∑ j ∈ range m, hit n (a ^ j)
  have X : S - (∑' j, F m j) = pre := shift n m a0 a1
  have Y : S - (∑' j, F (m + 1) j) = pre + hit n (a ^ m) := by
    rw [← sum_range_succ]; exact shift n (m + 1) a0 a1
  have Z : holeProfile q n = S - ∑' j, G j := profile_diff q hq n
  have b : holeProfile q n ≤ pre + w * hit n (a ^ m) := by
    rw [Z]; nlinarith only [H, congrArg ((1 - w)* ·) X, congrArg (w* ·) Y]
  have pre_le : pre ≤ m := by
    calc _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum (fun j _ ↦ hit_le_one n (pow01 j).2)
         _ = _ := by simp
  exact ⟨b, b.trans (add_le_add pre_le (mul_le_of_le_one_right hw.1 (hit_le_one n (pow01 m).2)))⟩

private lemma profile_one (q : unitInterval) (hq : q ≠ 0) :
    holeProfile q 1 = (1 - (q : ℝ)) / q := by
  obtain ⟨a0, a1⟩ := unit_bounds hq
  have qp : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.mpr hq
  rw [profile_diff q hq]; simp only [hit, pow_one, sub_sub_cancel, tsum_mul_left]
  rw [tsum_geometric_of_lt_one a0 a1]; field_simp [qp.ne']; ring

/-- **Sharp uniform bound for geometric success at least one half.** If $q\ge1/2$, every
sample size has mean hole count at most $(1-q)/q$, and a single draw attains the bound.

Source: derived here for the model of Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19), whose bound is
$(1-q)/q^2$. -/
public theorem holeProfile_large_success (q : unitInterval) (h : (1 / 2 : ℝ) ≤ q) :
    (∀ n, holeProfile q n ≤ (1 - (q : ℝ)) / q) ∧ holeProfile q 1 = (1 - (q : ℝ)) / q := by
  let a := 1 - (q : ℝ)
  have pos : 0 < (q : ℝ) := by linarith
  have hq : q ≠ 0 := (unitInterval.pos_iff_ne_zero).mp pos
  obtain ⟨a0, a1⟩ := unit_bounds hq
  have w : a / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg a0 pos.le, (div_le_one pos).mpr (by dsimp [a]; linarith)⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · have H := (holeProfile_interpolated q hq n 0 (a / q) w (by
      dsimp [a]; field_simp [pos.ne']; ring)).2
    simpa using H
  · exact profile_one q hq

private lemma span_eq {n : ℕ} (x : Fin n → ℕ) :
    (univ.sup (fun i ↦ x i + 1)) = (holes x).card + (univ.image x).card := by
  let S := univ.biUnion (fun i ↦ range (x i + 1))
  have sub : univ.image x ⊆ S := by
    intro j hj; obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_range.mpr (Nat.lt_succ_self _)⟩
  have eq : S = range (univ.sup fun i ↦ x i + 1) := by
    ext j; simp [S, Finset.lt_sup_iff]
  have hc := card_sdiff_add_card_eq_card sub
  change _ = (S \ univ.image x).card + _; rw [hc, eq, card_range]

/-- **Expected one-based maximum and number of occupied labels.** In $n$ independent geometric
draws with common success probability $0<q\le1$, both quantities are integrable. The
difference of their means is the geometric hole profile, between zero and
$((1-q)/q^2)(1-(1-q)^n)$. Thus it is at most $(1-q)/q^2$. The empty sample has maximum zero.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3.1, Proposition 4.7, p. 19](https://arxiv.org/pdf/1412.8652v3#page=19), for positive
sample size and $0<q<1$. -/
public theorem mean_max_sub_distinct (q : unitInterval) (hq : q ≠ 0) {n : ℕ} (X : Fin n → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ (geometricMeasure q)) :
    let M (ω : Ω) : ℝ := (univ.sup (fun i : Fin n ↦ X i ω + 1) : ℕ)
    let K (ω : Ω) : ℝ := (univ.image (fun i : Fin n ↦ X i ω)).card
    Integrable M μ ∧ Integrable K μ ∧
      (∫ ω, M ω ∂μ) - (∫ ω, K ω ∂μ) = holeProfile q n ∧
      (∫ ω, K ω ∂μ) ≤ (∫ ω, M ω ∂μ) ∧
      (∫ ω, M ω ∂μ) - (∫ ω, K ω ∂μ) ≤ (1 - (q : ℝ)) / q ^ 2 * (1 - (1 - (q : ℝ)) ^ n) ∧
      (∫ ω, M ω ∂μ) - (∫ ω, K ω ∂μ) ≤ (1 - (q : ℝ)) / q ^ 2 := by
  dsimp only
  have := hi.isProbabilityMeasure
  let M (ω : Ω) : ℝ := (univ.sup (fun i : Fin n ↦ X i ω + 1) : ℕ)
  let K (ω : Ω) : ℝ := (univ.image (fun i : Fin n ↦ X i ω)).card
  have comp (g : (Fin n → ℕ) → ℝ) : Measurable (fun ω ↦ g (fun i ↦ X i ω)) :=
    (measurable_of_countable g).comp (Measurable.of_eval fun i ↦ (hx i).measurable)
  obtain ⟨a0, a1⟩ := unit_bounds hq
  have gI : Integrable (fun j : ℕ ↦ (j : ℝ)) (geometricMeasure q) := by
    rw [integrable_geometricMeasure_iff hq]
    have geom := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg a0])
    have H := geom.mul_right (q : ℝ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using H
  let T (ω : Ω) : ℝ := ∑ i : Fin n, ((X i ω : ℝ) + 1)
  have tI : Integrable T μ := integrable_finsetSum _ fun i _ ↦
    ((hx i).integrable_comp_of_integrable gI).add (integrable_const 1)
  have mI : Integrable M μ := tI.mono'
    (comp (fun x ↦ (univ.sup (fun i ↦ x i + 1) : ℕ))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      change ‖((univ.sup (fun i : Fin n ↦ X i ω + 1) : ℕ) : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have b : univ.sup (fun i : Fin n ↦ X i ω + 1) ≤ ∑ i : Fin n, (X i ω + 1) :=
        Finset.sup_le fun i _ ↦ single_le_sum (f := fun j : Fin n ↦ X j ω + 1)
          (fun j _ ↦ Nat.zero_le _) (mem_univ i)
      simpa [T] using (Nat.cast_le (α := ℝ)).mpr b)
  have kI : Integrable K μ := (integrable_const (μ := μ) (n : ℝ)).mono'
    (comp (fun x ↦ ((univ.image x).card : ℝ))).aestronglyMeasurable (.of_forall fun ω ↦ by
      change ‖((univ.image (fun i : Fin n ↦ X i ω)).card : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast
        (show (univ.image (fun i : Fin n ↦ X i ω)).card ≤ n by
          simpa using (card_image_le (s := univ) (f := fun i : Fin n ↦ X i ω))))
  have E : (∫ ω, M ω ∂μ) - (∫ ω, K ω ∂μ) = holeProfile q n := by
    rw [← integral_sub mI kI, ← integral_card_holes q hq X hi hx]
    apply integral_congr_ae; filter_upwards with ω; dsimp only [M, K]
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast span_eq (fun i : Fin n ↦ X i ω)
  change Integrable M μ ∧ Integrable K μ ∧ _
  obtain ⟨non, top⟩ := holeProfile_bounds q hq n
  exact ⟨mI, kI, E, sub_nonneg.mp (E ▸ non), E.le.trans top, E.le.trans (top.trans
    (mul_le_of_le_one_right (div_nonneg a0 (sq_nonneg _)) (hit_le_one n q.property.2)))⟩

/-- **When the mean number of holes is sample-size invariant.** For a positive geometric
success probability $q$, the mean is the same for every nonempty sample exactly when
$q=1/2$ or $q=1$. In the first case it is one and in the second it is zero. Comparing
sample sizes one and two suffices to distinguish all other parameters.

Source: Louchard and Prodinger, [§2.2.3, (18), p. 14 and Theorem 2, p. 18](https://www.math.tugraz.at/~prodinger/gaps10.pdf#page=14),
give the exact law in the half-success case, hence the mean one. The converse compares
one and two draws here. -/
public theorem holeProfile_constant_iff (q : unitInterval) (hq : q ≠ 0) :
    (∀ n : ℕ, 0 < n → holeProfile q n = holeProfile q 1) ↔ (q : ℝ) = 1 / 2 ∨ (q : ℝ) = 1 := by
  let a := 1 - (q : ℝ)
  obtain ⟨a0, a1⟩ := unit_bounds hq
  have qp : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.mpr hq
  constructor
  · intro same
    have asq : a ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr a1) (show 0 < 1 + a by dsimp [a]; linarith)]
    have h1 := (hasSum_geometric_of_lt_one a0 a1).mul_left (2 * a)
    have h2 := (hasSum_geometric_of_lt_one (sq_nonneg a) asq).mul_left (1 - (q : ℝ) ^ 2)
    have formula : holeProfile q 2 = 2 * a * (1 - a)⁻¹ - (1 - (q : ℝ) ^ 2) * (1 - a ^ 2)⁻¹ := by
      exact (h1.sub h2).congr_fun (fun j ↦ by
        change _ = 2 * a * a ^ j - (1 - (q : ℝ) ^ 2) * (a ^ 2) ^ j
        rw [show (a ^ 2) ^ j = (a ^ j) ^ 2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
        dsimp [a]; ring) |>.tsum_eq
    have E := (same 2 (by decide)); rw [formula, profile_one q hq] at E
    have den : 1 - a ^ 2 ≠ 0 := (sub_pos.mpr asq).ne'
    have da : 1 - a = (q : ℝ) := by dsimp [a]; ring
    rw [da] at E; field_simp [qp.ne', den] at E
    have Z : (1 - (q : ℝ)) * (2 * (q : ℝ) - 1) = 0 := by
      dsimp [a] at E
      apply (mul_eq_zero.mp (show ((1 - (q : ℝ)) * (2 * (q : ℝ) - 1)) * (q : ℝ) = 0 by
        nlinarith only [E])).resolve_right qp.ne'
    rcases mul_eq_zero.mp Z with z | z <;> first | left; linarith | right; linarith
  · rintro (h | h) n hn
    · have H := (holeProfile_exact_shift q hq 1 (by rw [pow_one]; linarith)).1
      simp [H, hn.ne']
    · have H := (holeProfile_exact_shift q hq 0 (by simpa using h)).1
      simp [H]

end ProbabilityTheory.GeometricSample
