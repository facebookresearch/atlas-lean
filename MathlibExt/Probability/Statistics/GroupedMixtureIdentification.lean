/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-!
# Identifying a nonparametric mixture from groups of repeated observations

The group shares a single latent component, then draws independently from it. This is not
the product of the one-observation mixture. No topology or density on the sample space is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
namespace ProbabilityTheory.GroupedMixture
variable {Ω : Type*} [MeasurableSpace Ω]
private abbrev P := ProbabilityMeasure Ω
private abbrev W := ProbabilityMeasure Ω →₀ ℝ≥0

/-- **Law of a group sharing a mixture component.** With finitely supported weights on
probability laws, mix the $n$-fold iid product laws using those weights. Multiple labels
for the same law are represented by their combined weight; the weights need not sum to one.

Source: R. Vandermeulen and C. Scott, *An Operator Theoretic Approach to Nonparametric Mixture
Models*, [§3, pp. 4–5](https://arxiv.org/pdf/1607.00071v2#page=4), for the grouped observation
law $V_n$ of a normalized mixture at positive group size. Here size zero and unnormalized
weights are allowed as well. -/
@[expose] public def groupLaw (n : ℕ) (p : ProbabilityMeasure Ω →₀ ℝ≥0) : Measure (Fin n → Ω) :=
  p.sum fun μ w ↦ w • Measure.pi (fun _ : Fin n ↦ (μ : Measure Ω))

private lemma restrict_pi {n : ℕ} {β : Type*} [Fintype β] (e : β ↪ Fin n) (μ : P (Ω := Ω)) :
    (Measure.pi (fun _ : Fin n ↦ (μ : Measure Ω))).map (fun x i ↦ x (e i)) =
      Measure.pi (fun _ : β ↦ (μ : Measure Ω)) := by
  have hi : iIndepFun (fun i (x : Fin n → Ω) ↦ x i) (Measure.pi fun _ ↦ (μ : Measure Ω)) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  exact ((hi.precomp e.injective).hasLaw_pi (fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ (μ : Measure Ω)) (e i)).hasLaw)).map_eq

private lemma tested {n : ℕ} (p : W (Ω := Ω)) (D : Finset (ProbabilityMeasure Ω))
    (hd : p.support ⊆ D)
    {β : Type*} [Fintype β] (e : β ↪ Fin n) (f : β → Ω → ℝ)
    (hf : ∀ i (μ : ProbabilityMeasure Ω), Integrable (f i) (μ : Measure Ω)) :
    ∫ x, (∏ i, f i (x i)) ∂((groupLaw n p).map (fun x i ↦ x (e i))) =
      ∑ μ ∈ D, (p μ : ℝ) * ∏ i, ∫ x, f i x ∂(μ : Measure Ω) := by
  have hm : Measurable (fun (x : Fin n → Ω) i ↦ x (e i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e i)
  rw [groupLaw, p.sum_of_support_subset hd _ (by simp), Measure.map_finset_sum hm.aemeasurable]
  simp_rw [Measure.map_smul _ hm.aemeasurable, restrict_pi e]
  rw [integral_finsetSum_measure (fun μ _ ↦
    (Integrable.fintype_prod (fun i ↦ hf i μ)).smul_measure_nnreal)]
  apply sum_congr rfl; intro μ _
  rw [integral_smul_nnreal_measure, integral_fintype_prod_eq_prod]; rfl

private lemma moments {n : ℕ} {p q : W (Ω := Ω)} (eq : groupLaw n p = groupLaw n q)
    {D : Finset (ProbabilityMeasure Ω)} (hp : p.support ⊆ D) (hq : q.support ⊆ D)
    {β : Type*} [Fintype β] (hn : Fintype.card β ≤ n) (A : β → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (b : β → ℝ) :
    ∑ μ ∈ D, (p μ : ℝ) * ∏ i, ((μ : Measure Ω).real (A i) - b i) =
      ∑ μ ∈ D, (q μ : ℝ) * ∏ i, ((μ : Measure Ω).real (A i) - b i) := by
  classical
  let f i (x : Ω) := (A i).indicator (1 : Ω → ℝ) x - b i
  have hg i (μ : ProbabilityMeasure Ω) : Integrable ((A i).indicator (1 : Ω → ℝ)) (μ : Measure Ω) :=
    (integrable_const _).indicator (hA i)
  have hf i (μ : ProbabilityMeasure Ω) : Integrable (f i) (μ : Measure Ω) :=
    (hg i μ).sub (integrable_const _)
  have val i (μ : ProbabilityMeasure Ω) :
      ∫ x, f i x ∂(μ : Measure Ω) = (μ : Measure Ω).real (A i) - b i := by
    simp [f, integral_sub (hg i μ) (integrable_const _), integral_indicator_one (hA i)]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := β) (β := Fin n) (by simpa using hn)
  simp_rw [← val]; rw [← tested p D hp e f hf, ← tested q D hq e f hf, eq]

private lemma event {μ ν : P (Ω := Ω)} (hne : μ ≠ ν) :
    ∃ A : Set Ω, MeasurableSet A ∧ (μ : Measure Ω).real A ≠ (ν : Measure Ω).real A := by
  by_contra! h; apply hne; apply ProbabilityMeasure.toMeasure_injective; ext1 A hA
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h A hA)

open scoped Classical in
/-- **Identification from a bounded union of component supports.** If two finite mixtures
have at most $n+1$ distinct component laws between them, equality of their $n$-observation
group laws is equivalent to equality of every mixing weight. In particular $2m-1$ observations
suffice when both mixtures have at most $m$ components. The sample space is arbitrary.

Source: R. Vandermeulen and C. Scott, [*An Operator Theoretic Approach to Nonparametric Mixture Models*, Lemma 5.3, p. 10, applied in the proof of Theorem 4.1 on p. 13](https://arxiv.org/pdf/1607.00071v2#page=13). Their tensor-power independence for $r$ distinct component densities already gives the union-size criterion at $r-1$ observations. Here it is expressed directly for unnormalized weights, using products of centered event indicators and including group size zero. -/
public theorem groupLaw_eq_iff_of_card_union {n : ℕ} (p q : ProbabilityMeasure Ω →₀ ℝ≥0)
    (hn : (p.support ∪ q.support).card ≤ n + 1) : groupLaw n p = groupLaw n q ↔ p = q := by
  classical
  refine ⟨fun h ↦ ?_, congrArg _⟩; apply Finsupp.ext; intro μ
  let D := p.support ∪ q.support
  have hp : p.support ⊆ D := subset_union_left
  have hq : q.support ⊆ D := subset_union_right
  by_cases hμ : μ ∈ D
  · let s := D.erase μ
    have hs : Fintype.card s ≤ n := by simp [s, card_erase_of_mem hμ]; omega
    choose A hA hne using fun j : s ↦ event (μ := μ) (ν := j.1) (mem_erase.1 j.2).1.symm
    let g (ν : ProbabilityMeasure Ω) :=
      ∏ j : s, ((ν : Measure Ω).real (A j) - (j.1 : Measure Ω).real (A j))
    have nz : g μ ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 (hne j)
    have kill (ν) (hν : ν ∈ D) (h : ν ≠ μ) : g ν = 0 :=
      prod_eq_zero (i := (⟨ν, mem_erase.2 ⟨h, hν⟩⟩ : s)) (mem_univ _) (sub_self _)
    have H := moments h hp hq hs A hA (fun j ↦ (j.1 : Measure Ω).real (A j))
    have isolate (w : W (Ω := Ω)) : ∑ ν ∈ D, (w ν : ℝ) * g ν = w μ * g μ :=
      sum_eq_single μ (fun ν hν hne ↦ by rw [kill ν hν hne, mul_zero]) (by simp [hμ])
    have e := (isolate p).symm.trans (H.trans (isolate q))
    exact_mod_cast mul_right_cancel₀ nz e
  · have h₁ := Finsupp.notMem_support_iff.1 (fun e ↦ hμ (hp e))
    have h₂ := Finsupp.notMem_support_iff.1 (fun e ↦ hμ (hq e))
    exact h₁.trans h₂.symm

/-- **Identification among mixtures of bounded order.** If each mixing distribution has at
most $m$ components, its grouped observation law at size $2m-1$ determines every weight and
component. More generally any larger group size suffices, on any measurable sample space.

Source: Vandermeulen and Scott, *An Operator Theoretic Approach to Nonparametric Mixture
Models*, [§4, Theorem 4.1 and Lemma 4.1, p. 5](https://arxiv.org/pdf/1607.00071v2#page=5),
for normalized weights. The finite unnormalized statement follows from the union bound here. -/
public theorem groupLaw_eq_iff_of_bounded_order {m n : ℕ} (p q : ProbabilityMeasure Ω →₀ ℝ≥0)
    (hp : p.support.card ≤ m) (hq : q.support.card ≤ m) (hn : 2 * m - 1 ≤ n) :
    groupLaw n p = groupLaw n q ↔ p = q := by
  classical
  apply groupLaw_eq_iff_of_card_union
  exact (card_union_le ..).trans (by omega)

/-- **Determination without bounding the competitor's order.** If the first mixture has $m$
component laws, equality of group laws at any size $n\ge 2m$ identifies it among *all*
finite mixtures, without any bound on the support size of the second mixture.

Source: Vandermeulen and Scott, *An Operator Theoretic Approach to Nonparametric Mixture
Models*, [§4, Theorem 4.3 and Lemma 4.3, p. 6](https://arxiv.org/pdf/1607.00071v2#page=6),
for normalized mixing weights. Extension to finite nonnegative weights is derived here. -/
public theorem groupLaw_eq_iff_of_twice_card {n : ℕ} (p q : ProbabilityMeasure Ω →₀ ℝ≥0)
    (hn : 2 * p.support.card ≤ n) : groupLaw n p = groupLaw n q ↔ p = q := by
  classical
  refine ⟨fun h ↦ ?_, congrArg _⟩
  suffices incl : q.support ⊆ p.support by
    exact (groupLaw_eq_iff_of_card_union p q (by rw [union_eq_left.2 incl]; omega)).1 h
  intro μ hq; by_contra hμ
  let D := p.support ∪ q.support
  have inc : p.support ⊆ D := subset_union_left
  have inc' : q.support ⊆ D := subset_union_right
  choose A hA hne using fun j : p.support ↦ event (μ := μ) (ν := j.1) (fun e ↦ hμ (e ▸ j.2))
  let g (ν : ProbabilityMeasure Ω) :=
    ∏ j : p.support, ((ν : Measure Ω).real (A j) - (j.1 : Measure Ω).real (A j))
  have kill (ν) (hν : ν ∈ p.support) : g ν = 0 :=
    prod_eq_zero (i := (⟨ν, hν⟩ : p.support)) (mem_univ _) (sub_self _)
  have nz : g μ ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 (hne j)
  have H := moments h inc inc' (β := Bool × p.support) (by simpa using hn)
    (fun j ↦ A j.2) (fun j ↦ hA j.2) (fun j ↦ (j.2.1 : Measure Ω).real (A j.2))
  simp only [Fintype.prod_prod_type, Fintype.prod_bool] at H
  change ∑ ν ∈ D, (p ν : ℝ) * (g ν * g ν) = ∑ ν ∈ D, (q ν : ℝ) * (g ν * g ν) at H
  have left : ∑ ν ∈ D, (p ν : ℝ) * (g ν * g ν) = 0 := sum_eq_zero fun ν _ ↦ by
    by_cases hv : ν ∈ p.support
    · rw [kill ν hv]; ring
    · simp [Finsupp.notMem_support_iff.1 hv]
  have pos := (sum_eq_zero_iff_of_nonneg (fun ν (_ : ν ∈ D) ↦
    mul_nonneg (q ν).2 (mul_self_nonneg (g ν)))).1 (H.symm.trans left) μ (inc' hq)
  exact (mul_ne_zero (NNReal.coe_ne_zero.2 (Finsupp.mem_support_iff.1 hq)) (mul_ne_zero nz nz)) pos

private abbrev Idx (k : ℕ) := Fin (k + 1)
private def coef (k r : ℕ) (i : Idx k) : ℝ≥0 :=
  if (i : ℕ) % 2 = r then (k.choose i : ℝ≥0) else 0

private lemma alternating {k : ℕ} (Q : Polynomial ℝ) (hQ : Q.natDegree < k) :
    ∑ i : Idx k, (coef k 0 i : ℝ) * Q.eval ((i : ℕ) : ℝ) =
      ∑ i : Idx k, (coef k 1 i : ℝ) * Q.eval ((i : ℕ) : ℝ) := by
  have H := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range] at H
  change (∑ i : Idx k, ((-1 : ℤ) ^ (k - i) * k.choose i) • Q.eval (0 + (i : ℕ) • 1)) = 0 at H
  apply sub_eq_zero.1; rw [← sum_sub_distrib]
  have e := congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ k * x) H
  rw [mul_sum, mul_zero] at e; refine Eq.trans ?_ e; apply sum_congr rfl; intro i _
  have hk : (i : ℕ) ≤ k := by have := i.isLt; omega
  have sign : (-1 : ℝ) ^ k * (-1) ^ (k - i) = (-1) ^ (i : ℕ) := by
    rw [← pow_add, show k + (k - i) = (i : ℕ) + 2 * (k - i) by omega, pow_add, pow_mul]; norm_num
  rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; simp only [mul_one, zero_add]
  rw [← mul_assoc, ← mul_assoc, sign]
  by_cases he : Even (i : ℕ)
  · have h₀ := Nat.even_iff.1 he; simp [coef, h₀, he.neg_one_pow]
  · have h₁ : (i : ℕ) % 2 = 1 := by rw [Nat.even_iff] at he; omega
    simp [coef, h₁, (Nat.not_even_iff_odd.1 he).neg_one_pow]

private def probAt (k : ℕ) (hk : 0 < k) (i : Idx k) : unitInterval :=
  ⟨(i : ℕ) / (k : ℝ), div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
private def coin (k : ℕ) (hk : 0 < k) (i : Idx k) : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false (probAt k hk i), inferInstance⟩
private lemma atom (k : ℕ) (hk : 0 < k) (i : Idx k) (b : Bool) :
    ((coin k hk i : Measure Bool).real {b}) =
      if b then (i : ℕ) / (k : ℝ) else 1 - (i : ℕ) / (k : ℝ) := by
  change (bernoulliMeasure true false _).real _ = _
  cases b <;> simp [probAt]
private def grid (k : ℕ) (hk : 0 < k) : Idx k ↪ ProbabilityMeasure Bool :=
  ⟨coin k hk, fun i j he ↦ by
    have eq := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool).real {true}) he
    simp only [atom, ite_true] at eq
    apply Fin.ext; exact_mod_cast (div_left_inj₀ (by positivity : (k : ℝ) ≠ 0)).1 eq⟩

private def mix (k : ℕ) (hk : 0 < k) (r : ℕ) (z : ℝ≥0) : ProbabilityMeasure Bool →₀ ℝ≥0 :=
  Finsupp.embDomain (grid k hk) (Finsupp.equivFunOnFinite.symm (fun i ↦ coef k r i / z))

private lemma mix_sum {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : 0 < k) (r : ℕ) (z : ℝ≥0)
    (g : ProbabilityMeasure Bool → ℝ≥0 → M) (hg : ∀ μ, g μ 0 = 0) :
    (mix k hk r z).sum g = ∑ i : Idx k, g (coin k hk i) (coef k r i / z) := by
  rw [mix, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ hg _)]; rfl

private lemma mix_support (k : ℕ) (hk : 0 < k) (r : ℕ) {z : ℝ≥0} (hz : z ≠ 0) :
    (mix k hk r z).support = (univ.filter (fun i : Idx k ↦ (i : ℕ) % 2 = r)).map (grid k hk) := by
  classical
  rw [mix, Finsupp.support_embDomain]; congr 1; ext i
  have hpos := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  simp only [Finsupp.mem_support_iff, mem_filter,
    mem_univ, true_and]
  change coef k r i / z ≠ 0 ↔ _
  by_cases hi : (i : ℕ) % 2 = r <;> simp [coef, hi, hz, hpos.ne']

private lemma card_parity (k r : ℕ) (hr : r ≤ 1) :
    (univ.filter (fun i : Idx k ↦ (i : ℕ) % 2 = r)).card = (k + 2 - r) / 2 := by
  have count := Nat.count_modEq_card (k + 1) (show 0 < 2 by decide) r
  rw [Nat.count_eq_card_filter_range] at count
  have card : (univ.filter (fun i : Idx k ↦ (i : ℕ) % 2 = r)).card =
      ((range (k + 1)).filter (fun i ↦ i ≡ r [MOD 2])).card := by
    have eq : (univ.filter (fun i : Idx k ↦ (i : ℕ) % 2 = r)).map Fin.valEmbedding =
        (range (k + 1)).filter (fun i ↦ i ≡ r [MOD 2]) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map]
      congr 1; ext i; simp [Nat.ModEq, Nat.mod_eq_of_lt (show r < 2 by omega)]
    rw [← eq, card_map]
  rw [card, count]; split <;> omega

private lemma mix_atom (k : ℕ) (hk : 0 < k) (r : ℕ) (z : ℝ≥0) {n : ℕ} (x : Fin n → Bool) :
    (groupLaw n (mix k hk r z)).real {x} = ∑ i : Idx k, (coef k r i : ℝ) / z *
      ∏ j, (if x j then (i : ℕ) / (k : ℝ) else 1 - (i : ℕ) / (k : ℝ)) := by
  rw [groupLaw, mix_sum _ _ _ _ _ (by simp), measureReal_def, _root_.sum_apply,
    ENNReal.toReal_sum (by intros; finiteness)]
  apply sum_congr rfl; intro i _
  rw [← measureReal_def, measureReal_nnreal_smul_apply, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]; simp only [NNReal.coe_div]; congr 1
  apply prod_congr rfl; intro j _; exact atom k hk i _

/-- **Sharp Bernoulli counterexamples at every group size.** For $k>0$ there are two normalized
mixtures with disjoint component supports of sizes $\lfloor(k+1)/2\rfloor$ and
$\lfloor k/2\rfloor+1$ whose group laws agree at every size below $k$. For $k=2m-1$ these
are two $m$-component mixtures; for $k=2m$ the sizes are $m$ and $m+1$. Thus neither the
$2m-1$ bounded-order threshold nor the $2m$ unrestricted-competitor threshold can be reduced.

Sources:
- R. Vandermeulen and C. Scott, [Theorems 4.2 and 4.4, pp. 5–6, and Lemma 6.5, p. 14](https://arxiv.org/pdf/1607.00071v2#page=14), construct indistinguishable normalized mixtures on two points, for both thresholds. Their lemma allows arbitrary distinct grid points and gives existence of weights.
- Y. Rabani, L. Schulman and C. Swamy, [*Learning Mixtures of Arbitrary Distributions over Large Discrete Domains*, Theorems 6.1(i) and 6.2, pp. 22–24, especially (7)](https://arxiv.org/pdf/1212.1527v3#page=23), use the two parities of a scaled equally spaced grid for the bounded-order example.
- W. Kong and G. Valiant, [*Spectrum Estimation from Samples*, §4.2, Lemma 2 and the construction immediately following it, p. 19](https://arxiv.org/pdf/1602.00061v5#page=19), split the signed weights $1/P'(x_i)$ at simple roots into normalized positive and negative parts. On the grid $i/k$ these are exactly the parity-separated binomial weights. The proof here uses finite differences to verify equality of the ordered group laws, including group size zero. -/
public theorem exists_disjoint_bernoulli_mixtures (k : ℕ) (hk : 0 < k) :
    ∃ p q : ProbabilityMeasure Bool →₀ ℝ≥0,
      p.support.card = (k + 1) / 2 ∧ q.support.card = k / 2 + 1 ∧ Disjoint p.support q.support ∧
      p.sum (fun _ a ↦ a) = 1 ∧ q.sum (fun _ a ↦ a) = 1 ∧
      ∀ n < k, groupLaw n p = groupLaw n q := by
  classical
  let z := ∑ i : Idx k, coef k 0 i
  have he : (∑ i : Idx k, coef k 1 i) = z := by
    have H := alternating (1 : Polynomial ℝ) (k := k) (by simpa using hk)
    simp only [Polynomial.eval_one, mul_one] at H; exact_mod_cast H.symm
  have hz : z ≠ 0 := by
    have h := single_le_sum (f := coef k 0) (fun _ _ ↦ zero_le) (mem_univ (0 : Idx k))
    have v : coef k 0 0 = 1 := by simp [coef]
    rw [v] at h; exact ne_of_gt (lt_of_lt_of_le zero_lt_one h)
  refine ⟨mix k hk 1 z, mix k hk 0 z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mix_support _ _ _ hz, card_map, card_parity _ _ (by decide)]; omega
  · rw [mix_support _ _ _ hz, card_map, card_parity _ _ (by decide)]; omega
  · rw [mix_support _ _ _ hz, mix_support _ _ _ hz, disjoint_left]
    intro μ h₁ h₂; obtain ⟨i, hi, rfl⟩ := mem_map.1 h₁; obtain ⟨j, hj, e⟩ := mem_map.1 h₂
    obtain rfl := (grid k hk).injective e; have := (mem_filter.1 hi).2; have := (mem_filter.1 hj).2
    omega
  · rw [mix_sum _ _ _ _ _ (by simp), ← sum_div, he, div_self hz]
  · rw [mix_sum _ _ _ _ _ (by simp), ← sum_div, div_self hz]
  · intro n hn; apply Measure.ext_of_singleton; intro x
    let Q (j : Fin n) : Polynomial ℝ := if x j then Polynomial.X * Polynomial.C (k : ℝ)⁻¹
      else 1 - Polynomial.X * Polynomial.C (k : ℝ)⁻¹
    have deg (j : Fin n) : (Q j).natDegree ≤ 1 := by
      dsimp only [Q]; split
      · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
      · exact (Polynomial.natDegree_sub_le ..).trans (by
          simp only [max_le_iff]; exact ⟨by simp, (Polynomial.natDegree_mul_le ..).trans (by simp)⟩)
    have d := (Polynomial.natDegree_prod_le univ Q).trans (sum_le_sum (fun j _ ↦ deg j))
    have H := alternating (∏ j, Q j) (lt_of_le_of_lt (by simpa using d) hn)
    have ev (i : Idx k) : (∏ j, Q j).eval ((i : ℕ) : ℝ) =
        ∏ j, (if x j then (i : ℕ) / (k : ℝ) else 1 - (i : ℕ) / (k : ℝ)) := by
      rw [Polynomial.eval_prod]; apply prod_congr rfl; intro j _; dsimp [Q]
      split <;> simp [div_eq_mul_inv] <;> ring
    simp_rw [ev] at H
    apply (measureReal_eq_measureReal_iff
      (by rw [groupLaw, mix_sum _ _ _ _ _ (by simp)]; finiteness)
      (by rw [groupLaw, mix_sum _ _ _ _ _ (by simp)]; finiteness)).1
    rw [mix_atom, mix_atom]
    simpa only [div_mul_eq_mul_div, ← sum_div] using congrArg (· / (z : ℝ)) H.symm

end ProbabilityTheory.GroupedMixture
