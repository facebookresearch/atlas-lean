/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential tilts of size-conditioned Galton–Watson explorations

The observations are ordered offspring tuples, not just generation sizes or total progeny.
A queue started from $k$ ancestors stays positive at all strict prefixes and empties at step
$n$, so its offspring sum is $n-k$. When both laws allow leaves and unary vertices,
star-to-chain odds recover the degree ratios. Without unary vertices a nontrivial chain has
zero weight; the converse instead compares equal-size words of two supported branching degrees.
-/

noncomputable section

namespace MathlibExt.Probability.GaltonWatson

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

/-- **Ordered exploration conditioned on total progeny.** Sample $n$ offspring counts from
the given law and condition the queue with $k$ initial ancestors to empty for the first time
at $n$. This gives the whole ordered list of offspring counts, with the zero measure on an
impossible size. For one root this list encodes the ordered tree.

Source: S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations
and condensation*,
[§14, Lemma 14.2, (14.3)–(14.4), p. 62](https://arxiv.org/pdf/1112.0510v1#page=62);
the forest uses the queue convention of `IsFirstPassage`. -/
@[expose] public def sizeConditioned (ν : Measure ℕ) (k n : ℕ) : Measure (Fin n → ℕ) :=
  cond (Measure.pi fun _ : Fin n ↦ ν) {x | ∑ i, x i + k = n ∧ IsFirstPassage k n x}

private abbrev event (k n : ℕ) := {x : Fin n → ℕ | ∑ i, x i + k = n ∧ IsFirstPassage k n x}
private abbrev draws (ν : Measure ℕ) (n : ℕ) := Measure.pi fun _ : Fin n ↦ ν
private abbrev atom (ν : Measure ℕ) (j : ℕ) := ν.real {j}
private abbrev mass {n : ℕ} (p : ℕ → ℝ) (x : Fin n → ℕ) := ∏ i, p (x i)

private lemma product_tilt {R : Type*} [CommSemiring R] (p : ℕ → R) (a b : R) {n d : ℕ}
    (x : Fin n → ℕ) (sum : ∑ i, x i = d) :
    (∏ i, (a * b ^ (x i) * p (x i))) = (a ^ n * b ^ d) * ∏ i, p (x i) := by
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, sum]

/-- **Change in the total-progeny mass.** Replacing offspring weights $p_j$ by $ab^j p_j$
multiplies the hitting weight of a $k$-root forest with $n$ vertices by $a^n b^{n-k}$.
The formula includes empty or infeasible sets of explorations and allows zero weights.

Source: Janson,
[§4, (4.1)–(4.3), p. 9, and §10, Lemma 10.3, p. 33](https://arxiv.org/pdf/1112.0510v1#page=9).
Janson credits the forward invariance for branching processes to D. P. Kennedy,
*The Galton–Watson process conditioned on the total progeny* (1975). Here the product
identity uses $n-k$ offspring edges for a forest rather than $n-1$ for a tree. -/
public theorem hittingWeight_tilt {R : Type*} [CommSemiring R] (p : ℕ → R) (a b : R) (k n : ℕ) :
    hittingWeight (fun j ↦ a * b ^ j * p j) k n = a ^ n * b ^ (n - k) * hittingWeight p k n := by
  unfold hittingWeight; rw [mul_sum]; apply sum_congr rfl; intro x hx
  have h := (mem_filter.mp hx).2.1; exact product_tilt p a b x (by omega)

private lemma real_tuple (ν : Measure ℕ) [IsFiniteMeasure ν] {n : ℕ} (x : Fin n → ℕ) :
    (draws ν n).real {x} = mass (atom ν) x := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma restricted_tilt (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : ∀ j ≤ n - k, atom ν j = a * b ^ j * atom μ j) :
    (draws ν n).restrict (event k n) =
      ENNReal.ofReal (a ^ n * b ^ (n - k)) • (draws μ n).restrict (event k n) := by
  apply Measure.ext_of_singleton; intro x
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : x ∈ event k n
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h),
      ← ofReal_measureReal (μ := draws ν n) (s := {x}),
      ← ofReal_measureReal (μ := draws μ n) (s := {x}), real_tuple, real_tuple,
      ← ENNReal.ofReal_mul (by positivity)]
    have sum : ∑ i, x i = n - k := by have H := h.1; omega
    have small i : x i ≤ n - k :=
      sum ▸ Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    exact congrArg ENNReal.ofReal
      ((prod_congr rfl (fun i _ ↦ eq _ (small i))).trans (product_tilt _ _ _ _ sum))
  · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)]; simp

/-- **A positive exponential tilt preserves the entire size-conditioned forest law.**
For finite offspring measures the two models give the same conditional measure on ordered tuples,
not merely the same degree histogram. For this size it suffices that their masses agree
up to $ab^j$ for $j\le n-k$; higher degrees are unobservable. Impossible sizes are allowed.

Source: Janson,
[§4, (4.1)–(4.3), p. 9; §10, Lemma 10.3, p. 33](https://arxiv.org/pdf/1112.0510v1#page=9).
The $k$-ancestor and truncated-degree versions follow from the same product identity. -/
public theorem sizeConditioned_of_tilt (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : ∀ j ≤ n - k, ν.real {j} = a * b ^ j * μ.real {j}) :
    sizeConditioned ν k n = sizeConditioned μ k n := by
  let c := ENNReal.ofReal (a ^ n * b ^ (n - k))
  have nz : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have finite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have R := restricted_tilt μ ν k n ha hb eq
  have W : draws ν n (event k n) = c * draws μ n (event k n) := by
    have H := congrArg (fun L : Measure (Fin n → ℕ) ↦ L univ) R
    simpa only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul] using H
  change (draws ν n (event k n))⁻¹ • (draws ν n).restrict (event k n) = _
  rw [W, R, smul_smul, ENNReal.mul_inv (Or.inl nz) (Or.inl finite)]
  change (c⁻¹ * _ * c) • _ = _
  rw [mul_right_comm, ENNReal.inv_mul_cancel nz finite, one_mul]; rfl

/-- **Star observation of size $d+1$.** Its root has $d$ children and every child has zero.
When both leaves and unary vertices have positive mass, a chain of the same size provides
a positive reference for comparing the star weights.

Source: the degree-sequence representation in Janson,
[§14, Lemma 14.2, p. 62](https://arxiv.org/pdf/1112.0510v1#page=62). -/
@[expose] public def starDegrees (d : ℕ) (i : Fin (d + 1)) : ℕ := if i = 0 then d else 0

/-- **Chain observation of size $d+1$.** There are $d$ successive one-child vertices
followed by a leaf. This observation has positive weight at every size if both zero and
one are possible offspring counts.

Source: the degree-sequence representation in Janson,
[§14, Lemma 14.2, p. 62](https://arxiv.org/pdf/1112.0510v1#page=62); used here as reference. -/
@[expose] public def chainDegrees (d : ℕ) (i : Fin (d + 1)) : ℕ := if i = Fin.last d then 0 else 1

private lemma star_mem (d : ℕ) : starDegrees d ∈ event 1 (d + 1) := by
  constructor
  · simp [starDegrees]
  · intro j hj; have le := mem_range.mp hj; by_cases z : j = 0
    · subst j; simp
    · have incl : (0 : Fin (d + 1)) ∈ univ.filter (fun i : Fin (d + 1) ↦ i.val < j) := by
        simp; omega
      simp [starDegrees, incl]; omega
private lemma chain_mem (d : ℕ) : chainDegrees d ∈ event 1 (d + 1) := by
  constructor
  · simp [chainDegrees, Fin.sum_univ_castSucc]
  · intro j hj; have le := mem_range.mp hj
    let v : Fin (d + 1) := ⟨j, le⟩
    have e : univ.filter (fun i : Fin (d + 1) ↦ i.val < j) = Finset.Iio v := by ext; simp [v]; rfl
    rw [e]; have one (i : Fin (d + 1)) (hi : i ∈ Finset.Iio v) : chainDegrees d i = 1 := by
      have h := Finset.mem_Iio.mp hi
      have ne : i ≠ Fin.last d := by intro eq; subst i; change d < j at h; omega
      simp [chainDegrees, ne]
    rw [sum_congr rfl one, sum_const, Fin.card_Iio]; simp [v]

private lemma star_weight (p : ℕ → ℝ) (d : ℕ) : mass p (starDegrees d) = p d * (p 0) ^ d := by
  simp [mass, starDegrees, Fin.prod_univ_succ]
private lemma chain_weight (p : ℕ → ℝ) (d : ℕ) : mass p (chainDegrees d) = (p 1) ^ d * p 0 := by
  simp [mass, chainDegrees, Fin.prod_univ_castSucc]

private lemma conditional_atom {k n : ℕ} (ν : Measure ℕ) [IsFiniteMeasure ν] {x : Fin n → ℕ}
    (mem : x ∈ event k n) :
    (sizeConditioned ν k n).real {x} = mass (atom ν) x / (draws ν n).real (event k n) := by
  rw [sizeConditioned, measureReal_def, cond_apply' (measurableSet_singleton _) _,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr mem), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, real_tuple]; ring

/-- **Star-to-chain odds recover the degree ratios.** For positive masses at zero and one,
the odds of the star against the chain at size $d+1$ are
$\frac{p_d}{p_0}(\frac{p_0}{p_1})^d$. Every denominator is nonzero, including the
chain probability. A missing degree gives zero odds; it is not excluded by conditioning.

Source: derived here from Janson,
[§2, (2.3)–(2.4) and §4, (4.1)–(4.3), pp. 6, 9](https://arxiv.org/pdf/1112.0510v1#page=9),
by evaluating the normalized product weights on these two observations. -/
public theorem star_chain_odds (ν : Measure ℕ) [IsFiniteMeasure ν] (p0 : 0 < ν.real {0})
    (p1 : 0 < ν.real {1}) (d : ℕ) :
    let Q := sizeConditioned ν 1 (d + 1)
    0 < Q.real {chainDegrees d} ∧ Q.real {starDegrees d} / Q.real {chainDegrees d} =
      ν.real {d} / ν.real {0} * (ν.real {0}/ν.real {1}) ^ d := by
  have h : 0 < (draws ν (d + 1)).real (event 1 (d + 1)) := by
    have w := measureReal_mono (μ := draws ν (d + 1)) (Set.singleton_subset_iff.mpr (chain_mem d))
    rw [real_tuple, chain_weight] at w; exact lt_of_lt_of_le (mul_pos (pow_pos p1 _) p0) w
  change 0 < (sizeConditioned ν 1 (d + 1)).real _ ∧ _
  rw [conditional_atom ν (chain_mem d), conditional_atom ν (star_mem d), chain_weight, star_weight]
  constructor
  · exact div_pos (mul_pos (pow_pos p1 _) p0) h
  · rw [div_pow]; field_simp [h.ne', p0.ne', p1.ne']

private lemma solve_odds {p q : ℕ → ℝ} (p0 : 0 < p 0) (p1 : 0 < p 1) (q0 : 0 < q 0) (q1 : 0 < q 1)
    (d : ℕ) (rel : q d / q 0 * (q 0 / q 1) ^ d = p d / p 0 * (p 0 / p 1) ^ d) :
    q d = (q 0 / p 0) * ((p 0 * q 1) / (p 1 * q 0)) ^ d * p d := by
  have K := rel; rw [div_pow, div_pow] at K; field_simp [p0.ne', p1.ne', q0.ne', q1.ne'] at K
  rw [div_pow, mul_pow, mul_pow]; field_simp [p0.ne', p1.ne', q0.ne', q1.ne']; linear_combination K

/-- **Finite-size identifiability up to exponential tilting.** Assume only that both offspring
laws give positive mass to zero and one, not to all degrees. Equality of the one-root laws
at sizes $1$ through $D+1$ is equivalent to a single positive tilt on degrees $0$ through $D$.
For such sizes no hypothesis is needed above $D$. The proof reads the necessary ratios from
the star and chain probabilities at each size.

Source: finite-window converse derived here for the equivalence in Janson,
[§4, (4.1)–(4.3), p. 9 and §14, Lemma 14.2, p. 62](https://arxiv.org/pdf/1112.0510v1#page=9). -/
public theorem sizeConditioned_prefix_iff (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p0 : 0 < μ.real {0}) (p1 : 0 < μ.real {1}) (q0 : 0 < ν.real {0}) (q1 : 0 < ν.real {1})
    (D : ℕ) :
    (∀ d ≤ D, sizeConditioned ν 1 (d + 1) = sizeConditioned μ 1 (d + 1)) ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ j ≤ D, ν.real {j} = a * b ^ j * μ.real {j} := by
  constructor
  · intro same; refine ⟨atom ν 0 / atom μ 0,
       (atom μ 0 * atom ν 1) / (atom μ 1 * atom ν 0), div_pos q0 p0,
      div_pos (mul_pos p0 q1) (mul_pos p1 q0), ?_⟩
    intro j hj; have h := (star_chain_odds ν q0 q1 j).2; rw [same j hj] at h
    exact solve_odds (p := atom μ) (q := atom ν) p0 p1 q0 q1 j
      (h.symm.trans (star_chain_odds μ p0 p1 j).2)
  · rintro ⟨a, b, ha, hb, tilt⟩ d hd; apply sizeConditioned_of_tilt μ ν 1 (d + 1) ha hb
    intro j hj; exact tilt j (by omega)

private lemma star_pos (μ : Measure ℕ) [IsFiniteMeasure μ] (p0 : 0 < atom μ 0) (d : ℕ) :
    0 < (sizeConditioned μ 1 (d + 1)).real {starDegrees d} ↔ 0 < atom μ d := by
  rw [conditional_atom μ (star_mem d), star_weight]; constructor
  · intro h; by_contra! hd; have z := hd.antisymm measureReal_nonneg; simp [z] at h
  · intro hd; have num := mul_pos hd (pow_pos p0 d)
    have h := measureReal_mono (μ := draws μ (d + 1)) (Set.singleton_subset_iff.mpr (star_mem d))
    rw [real_tuple, star_weight] at h; exact div_pos num (num.trans_le h)

-- A breadth-first word with c internal vertices of degree d, followed by leaves.
private def brush (c d : ℕ) {n : ℕ} (i : Fin n) := if i.val < c then d else 0
private lemma card_initial {n m : ℕ} (h : m ≤ n) :
    (univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  rcases h.lt_or_eq with lt | rfl
  · let v : Fin n := ⟨m, lt⟩
    have e : univ.filter (fun i : Fin n ↦ i.val < m) = Finset.Iio v := by ext; simp; rfl
    rw [e, Fin.card_Iio]
  · simp
private lemma brush_sum {n c d : ℕ} (h : c ≤ n) : ∑ i : Fin n, brush c d i = c * d := by
  simp only [brush, ← sum_filter, sum_const, card_initial h, nsmul_eq_mul, Nat.cast_id]
private lemma brush_mem {n c d : ℕ} (dpos : 0 < d) (size : c * d + 1 = n) :
    brush c d ∈ event 1 n := by
  have cn : c ≤ n := by nlinarith
  refine ⟨by rw [brush_sum cn, size], ?_⟩
  intro j hj; have jn := mem_range.mp hj
  let L := univ.filter (fun i : Fin n ↦ i.val < j)
  change j < 1 + ∑ i ∈ L, brush c d i
  have e : L.filter (fun i ↦ i.val < c) = univ.filter fun i : Fin n ↦ i.val < min j c := by
    ext; simp [L]
  simp only [brush, ← sum_filter, e, sum_const, card_initial ((min_le_left j c).trans jn.le),
    nsmul_eq_mul, Nat.cast_id]
  rcases le_total j c with le | le
  · rw [min_eq_left le]; nlinarith
  · rw [min_eq_right le]; omega
private lemma brush_mass {n c d : ℕ} (cn : c ≤ n) (p : ℕ → ℝ) :
    mass p (brush c d : Fin n → ℕ) = (p d) ^ c * (p 0) ^ (n - c) := by
  have card := card_filter_add_card_filter_not (s := univ) (fun i : Fin n ↦ i.val < c)
  rw [card_initial cn, card_univ, Fintype.card_fin] at card
  unfold mass brush; simp only [apply_ite p]; rw [prod_ite]; simp only [prod_const, card_initial cn]
  congr 2; omega

private lemma brush_ratio {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {n c d : ℕ} (dp : 0 < d) (size : c * d + 1 = n) {a u : ℝ}
    (p0 : 0 < atom μ 0) (pd : 0 < atom μ d)
    (q0 : 0 < atom ν 0) (qd : 0 < atom ν d) (zero : atom ν 0 = a * atom μ 0)
    (deg : atom ν d = a * u * atom μ d) (same : sizeConditioned ν 1 n = sizeConditioned μ 1 n) :
    (draws ν n).real (event 1 n) / (draws μ n).real (event 1 n) = a ^ n * u ^ c := by
  have cn : c ≤ n := by nlinarith
  let x : Fin n → ℕ := brush c d
  have mem : x ∈ event 1 n := brush_mem dp size
  have mp : 0 < mass (atom μ) x := by
    rw [show mass (atom μ) x = _ from brush_mass cn (atom μ) (d := d)]; positivity
  have mq : 0 < mass (atom ν) x := by
    rw [show mass (atom ν) x = _ from brush_mass cn (atom ν) (d := d)]; positivity
  have lower (P : Measure ℕ) [IsFiniteMeasure P] :=
    measureReal_mono (μ := draws P n) (Set.singleton_subset_iff.mpr mem)
  have wp := lower μ; have wq := lower ν; rw [real_tuple] at wp wq
  have wμ := mp.trans_le wp; have wν := mq.trans_le wq
  have obs := congrArg (fun P : Measure (Fin n → ℕ) ↦ P.real {x}) same
  change (sizeConditioned ν 1 n).real {x} = (sizeConditioned μ 1 n).real {x} at obs
  rw [conditional_atom ν mem, conditional_atom μ mem] at obs
  have factor : mass (atom ν) x = a ^ n * u ^ c * mass (atom μ) x := by
    change mass (atom ν) (brush c d : Fin n → ℕ) =
      a ^ n * u ^ c * mass (atom μ) (brush c d : Fin n → ℕ)
    rw [brush_mass cn, brush_mass cn, deg, zero, mul_pow, mul_pow, mul_pow]
    rw [show a ^ n = a ^ c * a ^ (n - c) by rw [← pow_add, show c + (n - c) = n by omega]]; ring
  rw [factor] at obs
  have clear := (div_eq_div_iff wν.ne' wμ.ne').mp obs
  apply (div_eq_iff wμ.ne').mpr
  exact mul_left_cancel₀ mp.ne' (by linear_combination -clear)

/-- **All finite-size one-root laws characterize an exponential tilt.** Positive leaf mass
in both finite measures suffices: unary vertices need not occur, and the support may be periodic or
have gaps. Equal observations recover the support from star probabilities. Comparing two
regular branching words of equal size then shows the masses are related by a positive
exponential tilt. The parameters need not be unique. The criterion implies equality for
every number of initial ancestors.

Source: Janson,
[§4, (4.1)–(4.3), p. 9; §14, Lemma 14.2, p. 62](https://arxiv.org/pdf/1112.0510v1#page=9),
for the forward invariance, credited there to Kennedy. The converse with gaps and the forest
consequence are derived here from ordered explorations. -/
public theorem sizeConditioned_iff (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p0 : 0 < μ.real {0}) (q0 : 0 < ν.real {0}) :
    ((∀ n, sizeConditioned ν 1 n = sizeConditioned μ 1 n) ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ j, ν.real {j} = a * b ^ j * μ.real {j}) ∧
    ((∀ n, sizeConditioned ν 1 n = sizeConditioned μ 1 n) →
      ∀ k n, sizeConditioned ν k n = sizeConditioned μ k n) := by
  let p := atom μ; let q := atom ν; let a := q 0 / p 0
  have ap : 0 < a := div_pos q0 p0
  have zero : q 0 = a * p 0 := (div_mul_cancel₀ _ p0.ne').symm
  have iff : (∀ n, sizeConditioned ν 1 n = sizeConditioned μ 1 n) ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ j, q j = a * b ^ j * p j := by
    constructor
    · intro same
      have support j : 0 < q j ↔ 0 < p j := by
        rw [← star_pos ν q0 j, ← star_pos μ p0 j, same]
      let u j := q j / (a * p j)
      have up j (h : 0 < p j) : 0 < u j := div_pos ((support j).mpr h) (mul_pos ap h)
      have eq j (h : 0 < p j) : q j = a * u j * p j := by unfold u; field_simp [h.ne', ap.ne']
      have zeros j (h : ¬ 0 < p j) : p j = 0 ∧ q j = 0 :=
        ⟨(not_lt.mp h).antisymm measureReal_nonneg,
          (not_lt.mp (fun H ↦ h ((support j).mp H))).antisymm measureReal_nonneg⟩
      by_cases has : ∃ r, 0 < r ∧ 0 < p r
      · obtain ⟨r, rpos, pr⟩ := has
        let b := (u r) ^ ((r : ℝ)⁻¹)
        have bp : 0 < b := Real.rpow_pos_of_pos (up r pr) _
        have root : b ^ r = u r := Real.rpow_inv_natCast_pow (up r pr).le rpos.ne'
        refine ⟨a, b, ap, bp, ?_⟩; intro j; rcases Nat.eq_zero_or_pos j with rfl | jp
        · simpa using zero
        by_cases pj : 0 < p j
        · let n := r * j + 1
          have v := brush_ratio (μ := μ) (ν := ν) (c := r) jp (show r * j + 1 = n from rfl)
            p0 pj q0 ((support j).mpr pj) zero (eq j pj) (same n)
          have w := brush_ratio (μ := μ) (ν := ν) (c := j) rpos
            (show j * r + 1 = n by dsimp [n]; rw [Nat.mul_comm])
            p0 pr q0 ((support r).mpr pr) zero (eq r pr) (same n)
          have powers := mul_left_cancel₀ (pow_pos ap n).ne' (v.symm.trans w)
          have orig : u j = b ^ j :=
            (pow_left_inj₀ (up j pj).le (pow_pos bp j).le rpos.ne').mp (by
              rw [powers, ← root, ← pow_mul, ← pow_mul, Nat.mul_comm])
          rw [eq j pj, orig]
        · obtain ⟨h, l⟩ := zeros j pj; rw [h, l, mul_zero]
      · refine ⟨a, 1, ap, zero_lt_one, ?_⟩; intro j; rcases Nat.eq_zero_or_pos j with rfl | jp
        · simpa using zero
        · obtain ⟨h, l⟩ := zeros j (fun H ↦ has ⟨j, jp, H⟩); rw [h, l, mul_zero]
    · rintro ⟨a, b, ha, hb, t⟩ n; exact sizeConditioned_of_tilt _ _ _ _ ha hb (fun i _ ↦ t i)
  refine ⟨iff, ?_⟩; intro same k n; obtain ⟨a, b, ha, hb, t⟩ := iff.mp same
  exact sizeConditioned_of_tilt _ _ _ _ ha hb (fun i _ ↦ t i)

/-- **No finite one-root data without leaves.** If zero offspring have mass zero then every
finite one-root size has probability zero. Thus the zero conditional measure is obtained
at every size, irrespective of the positive degrees; a converse tilt test cannot dispense
with an assumption permitting leaves.

Source: boundary case derived from the total-degree identity in Janson,
[§14, Lemma 14.2, (14.4), p. 62](https://arxiv.org/pdf/1112.0510v1#page=62). -/
public theorem sizeConditioned_no_leaves (ν : Measure ℕ) [IsFiniteMeasure ν]
    (empty : ν {0} = 0) (n : ℕ) :
    sizeConditioned ν 1 n = 0 := by
  have zero : draws ν n (event 1 n) = 0 := by
    rw [measure_firstPassage, hittingWeight]; apply sum_eq_zero; intro x hx
    have tot := (mem_filter.mp hx).2.1
    have leaf : ∃ i, x i = 0 := by
      by_contra! none
      have ge := sum_le_sum (s := (univ : Finset (Fin n))) (f := fun _ ↦ 1) (g := x)
        (fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (none i))
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id] at ge
      omega
    obtain ⟨i, hi⟩ := leaf; exact prod_eq_zero (mem_univ i) (hi ▸ empty)
  exact cond_eq_zero_of_meas_eq_zero zero

end MathlibExt.Probability.GaltonWatson
