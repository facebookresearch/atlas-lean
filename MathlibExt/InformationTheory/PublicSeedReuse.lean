/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProductDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusing one public seed on independent samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16 and Theorem 6.18, pp. 178–180; §6.3.1, p. 191. Vadhan defines strong
extraction with the seed retained and discusses using one hash on several blocks. The finite iid
experiment, affinity bounds and exact large-sample limit here are derived separately, not asserted
as the leftover-hash theorem.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.PublicSeedReuse

open Finset Filter Real MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_self tvDist_eq_sum_abs_sub_div_two)
open scoped Topology

variable {X Y H : Type*}

/-- **Finite uniform reference law.** On a nonempty alphabet give every atom equal weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, compares to a public seed paired with uniform output. Here the
alphabets need not be bit strings. -/
noncomputable def uniform (A : Type*) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

private lemma uniform_sum (A : Type*) [Fintype A] [Nonempty A] : ∑ a, uniform A a = 1 := by
  simp [uniform, Fintype.card_ne_zero]

/-- **Output law for a fixed seed.** Sum the atom masses of the common source in each fiber of
the chosen hash function. No independence between hash evaluations at different inputs is
assumed about the family itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, p. 179, concerns particular hash families; this pushforward is defined for any
fixed finite source and any supplied map. -/
noncomputable def row [Fintype X] [DecidableEq Y] (p : X → ℝ) (hash : H → X → Y) (h : H) (y : Y) :=
  ∑ x, if hash h x = y then p x else 0

/-- **The actual repeated hash experiment factors conditional on the seed.** Sum over input
tuples of their iid product masses for which all output coordinates match a prescribed word.
This equals the product of the single-sample output probabilities at that same seed. The
empty tuple has mass one. For a dependent source of several blocks this identity need not hold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, p. 191, applies one hash to several blocks of a block source. The exact factorization is
derived here for independent identically distributed samples. -/
theorem factor [Fintype X] [DecidableEq Y] (p : X → ℝ) (hash : H → X → Y) (h : H)
    (t : ℕ) (word : Fin t → Y) :
    (∑ x : Fin t → X, if (fun i ↦ hash h (x i)) = word then ∏ i, p (x i) else 0) =
      productMass (fun _ : Fin t ↦ row p hash h) word := by
  classical
  unfold productMass row; rw [Fintype.prod_sum]; apply sum_congr rfl; intro x _
  split_ifs with he
  · simp [congrFun he]
  · have hx : ∃ i, hash h (x i) ≠ word i := by simpa [funext_iff] using he
    obtain ⟨i,hi⟩ := hx; exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

/-- **Affinity of two finite laws.** Sum the products of the square roots of corresponding
masses. It is one exactly when two normalized nonnegative laws agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, uses statistical difference. The affinity is an auxiliary quantity
here for bounding this difference on many samples. -/
noncomputable def affinity [Fintype Y] (p q : Y → ℝ) : ℝ := ∑ y, √(p y) * √(q y)

private lemma aff_spec [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    0 ≤ affinity p q ∧ affinity p q ≤ 1 ∧ (affinity p q = 1 ↔ p = q) := by
  have he : ∑ y, (√(p y) - √(q y))^2 = 2 - 2 * affinity p q := by
    simp only [affinity, sub_sq, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _), sum_add_distrib,
      sum_sub_distrib, mul_assoc, ← mul_sum, hp1, hq1]; ring
  have hn := sum_nonneg (s := univ) fun y _ ↦ sq_nonneg (√(p y) - √(q y))
  refine ⟨sum_nonneg fun y _ ↦ mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _), by linarith, ?_, ?_⟩
  · intro h; have hz : ∑ y, (√(p y) - √(q y))^2 = 0 := by linarith
    funext y; have hx := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hz y (mem_univ y)
    have heq : √(p y) = √(q y) := by nlinarith
    rw [← Real.sq_sqrt (hp y), ← Real.sq_sqrt (hq y), heq]
  · rintro rfl; simp [affinity, ← sq, Real.sq_sqrt (hp _), hp1]

private lemma min_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ √a * √b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg a),
      Real.sq_sqrt ha]
  · rw [min_eq_right h]; nlinarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg b),
      Real.sq_sqrt hb]

/-- **Two-sided product-distance bounds.** For independent repeated samples from either of two
finite laws, the $t$-sample TV lies between one minus the $t$th power of the affinity and one
minus the $t$th power of the single-sample overlap. Both bounds give zero at $t=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, p. 191, uses the same hash on blocks. These two-sided finite iid estimates are separate
from the book's block-source analysis. -/
theorem product_bounds [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) (t : ℕ) :
    let P := productMass (fun _ : Fin t ↦ p)
    let Q := productMass (fun _ : Fin t ↦ q)
    1 - (affinity p q)^t ≤ tvDist P Q ∧ tvDist P Q ≤ 1 - (1-tvDist p q)^t := by
  intro P Q
  refine ⟨?_, by simpa [P,Q] using tvDist_productMass_le_one_sub_prod (fun _ : Fin t ↦ p)
                  (fun _ ↦ q) (fun _ ↦ hp) (fun _ ↦ hp1) (fun _ ↦ hq) (fun _ ↦ hq1)⟩
  have hs := sum_min_eq_one_sub_tvDist (sum_productMass_eq_one (fun _ : Fin t ↦ hp1))
    (sum_productMass_eq_one (fun _ : Fin t ↦ hq1))
  have H (x : Fin t → Y) := min_sqrt (productMass_nonneg (fun _ : Fin t ↦ hp) x)
    (productMass_nonneg (fun _ : Fin t ↦ hq) x)
  have he (x : Fin t → Y) : √(P x) * √(Q x) = ∏ i, (√(p (x i)) * √(q (x i))) := by
    simp only [P,Q,productMass, Real.sqrt_prod _ (fun i _ ↦ hp (x i)),
      Real.sqrt_prod _ (fun i _ ↦ hq (x i)), prod_mul_distrib]
  have H' : (∑ x, min (P x) (Q x)) ≤ (affinity p q)^t := by
    calc
      _ ≤ ∑ x, √(P x) * √(Q x) := sum_le_sum fun x _ ↦ H x
      _ = _ := by simp_rw [he]; rw [← Fintype.prod_sum (fun (_ : Fin t) y ↦ √(p y) * √(q y))]
                  simp [affinity]
  change (∑ x, min (P x) (Q x)) = 1 - tvDist P Q at hs; linarith

/-- **Distance with a single revealed seed.** Both experiments use the same seed law. At that
seed, one experiment draws $t$ independent outputs of its conditional single-output law, while
the ideal one draws $t$ independent uniform values. The distance is taken on seed and tuple
jointly; forgetting the seed is a different observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16 and Theorem 6.18, pp. 178–179, retain the seed for one use. The $t$-sample law
here models iid input with the same public hash, not fresh hash seeds. -/
noncomputable def reuse [Fintype H] [Fintype Y] (seed : H → ℝ) (p : H → Y → ℝ) (t : ℕ) : ℝ :=
  tvDist (sharedMass seed fun h ↦ productMass (fun _ : Fin t ↦ p h))
    (sharedMass seed fun _ ↦ productMass (fun _ : Fin t ↦ uniform Y))

private lemma uniform_nonneg (A : Type*) [Fintype A] (a : A) : 0 ≤ uniform A a :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma overlap_nonneg [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) : 0 ≤ 1 - tvDist p q := by
  rw [← sum_min_eq_one_sub_tvDist hp1 hq1]; exact sum_nonneg fun y _ ↦ le_min (hp y) (hq y)

/-- **Exact public average, affinity lower bound and Jensen upper bound.** For finite
normalized seed weights and output rows, write $e_h$ for each one-use TV error. The public
joint error equals the seed-weighted mean of the conditional product distances. It lies above
the average of $1-A_h^t$ for affinities $A_h$ to uniform, and below the average of
$1-(1-e_h)^t$, which in turn is at most $1-(1-\mathbb E_h e_h)^t$. Zero-weight seeds are harmless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Definition 6.16, pp. 178–179, keeps the seed in a one-use joint law. The product-affinity
and Jensen bounds for repeated iid samples are derived here. -/
theorem bounds [Fintype H] [Fintype Y] [Nonempty Y] (seed : H → ℝ) (p : H → Y → ℝ)
    (hs : ∀ h, 0 ≤ seed h) (hs1 : ∑ h, seed h = 1) (hp : ∀ h y, 0 ≤ p h y)
    (hp1 : ∀ h, ∑ y, p h y = 1) (t : ℕ) :
    let u := uniform Y
    let e h := tvDist (p h) u
    let U := ∑ h, seed h * (1 - (1-e h)^t)
    reuse seed p t = ∑ h, seed h * tvDist (productMass (fun _ : Fin t ↦ p h))
      (productMass (fun _ : Fin t ↦ u)) ∧
    (∑ h, seed h * (1 - (affinity (p h) u)^t)) ≤ reuse seed p t ∧
      reuse seed p t ≤ U ∧ U ≤ 1 - (1 - ∑ h, seed h * e h)^t := by
  intro u e U; rw [reuse, tvDist_sharedMass hs]
  have h h := product_bounds (p h) u (hp h) (uniform_nonneg Y) (hp1 h) (uniform_sum Y) t
  refine ⟨rfl, sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).1 (hs i)),
    sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).2 (hs i)), ?_⟩
  have hpos i : 0 ≤ 1-e i :=
    overlap_nonneg (p i) u (hp i) (uniform_nonneg Y) (hp1 i) (uniform_sum Y)
  have J := (convexOn_pow (𝕜 := ℝ) t).map_sum_le (fun i _ ↦ hs i) hs1 (fun i _ ↦ hpos i)
  simp only [smul_eq_mul, mul_sub, mul_one, sum_sub_distrib, hs1] at J
  dsimp only [U]; simp only [mul_sub, mul_one, sum_sub_distrib, hs1]; linarith

/-- **Limit under shared public randomness.** Use nonnegative weights on a finite seed set and
normalized nonnegative rows on a nonempty finite output alphabet. As the number of
iid draws grows the public TV error tends to the seed mass of the nonuniform rows. A perfect
row has zero error at every length. An imperfect row has affinity strictly below one, so its
distance tends to one. This statement is conditional on product sampling: equal single-sample
marginals of dependent draws do not imply it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.1, p. 191, gives a finite same-hash block-source application. The fixed-law iid limit here
is additional; it is not a limit theorem for arbitrary block sources. -/
theorem limit [Fintype H] [Fintype Y] [Nonempty Y] (seed : H → ℝ) (p : H → Y → ℝ)
    (hs : ∀ h, 0 ≤ seed h) (hp : ∀ h y, 0 ≤ p h y) (hp1 : ∀ h, ∑ y, p h y = 1) :
    Tendsto (reuse seed p) atTop (𝓝 (∑ h ∈ univ.filter (fun h ↦ p h ≠ uniform Y), seed h)) := by
  classical
  let u := uniform Y
  let d h (t : ℕ) := tvDist (productMass (fun _ : Fin t ↦ p h)) (productMass (fun _ : Fin t ↦ u))
  have rowLimit h : Tendsto (d h) atTop (𝓝 (if p h = u then 0 else 1)) := by
    split_ifs with hh
    · simp [d, hh, tvDist_self]
    · have ⟨h0,h1,he⟩ := aff_spec (p h) u (hp h) (uniform_nonneg Y) (hp1 h) (uniform_sum Y)
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h0 (h1.lt_of_ne (fun eq ↦ hh (he.mp eq)))
      have low : Tendsto (fun t : ℕ ↦ 1 - (affinity (p h) u)^t) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      · exact fun t ↦ (product_bounds (p h) u (hp h) (uniform_nonneg Y) (hp1 h) (uniform_sum Y) t).1
      · intro t; apply sub_nonneg.mp
        exact overlap_nonneg _ _ (productMass_nonneg (fun _ : Fin t ↦ hp h))
          (productMass_nonneg (fun _ : Fin t ↦ uniform_nonneg Y))
          (sum_productMass_eq_one (fun _ : Fin t ↦ hp1 h))
          (sum_productMass_eq_one (fun _ : Fin t ↦ uniform_sum Y))
  have H := tendsto_finsetSum univ fun h _ ↦ (rowLimit h).const_mul (seed h)
  change Tendsto (fun t ↦ reuse seed p t) atTop _
  simpa only [reuse, tvDist_sharedMass hs, d, u, sum_filter, mul_ite, mul_zero, mul_one,
    ite_not] using H

/-- **Uniform-seed limit as a fraction.** When the public seed is uniform on a nonempty
finite set, the limiting TV distance is the number of imperfect seeds divided by the number
of seeds, not their average one-shot error. Each row is a probability law on a nonempty
finite output alphabet. With an empty seed set the formula instead states a zero limit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, uses a uniform public seed. This asymptotic fraction concerns reuse
on iid samples and is derived here. -/
theorem fraction [Fintype H] [Fintype Y] [Nonempty Y] (p : H → Y → ℝ)
    (hp : ∀ h y, 0 ≤ p h y) (hp1 : ∀ h, ∑ y, p h y = 1) :
    Tendsto (reuse (uniform H) p) atTop (𝓝 (#{h | p h ≠ uniform Y} / (Fintype.card H : ℝ))) := by
  simpa [uniform, div_eq_mul_inv] using limit (uniform H) p (uniform_nonneg H) hp hp1

/-- **Limit for a hash table applied to one common source.** For a normalized nonnegative
finite source and a nonempty finite output and seed alphabet, reuse of a uniform public seed
on iid copies of the source has limiting error exactly the fraction of hashes whose actual
output law is not uniform. The empty seed alphabet gives the zero expression by convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, p. 179, provides a one-use upper bound under universality. Here no universality is
assumed and the limiting fraction is proved for the supplied hash. -/
theorem hash_limit [Fintype X] [Fintype H] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hash : H → X → Y) :
    Tendsto (reuse (uniform H) (row p hash)) atTop
      (𝓝 (#{h | row p hash h ≠ uniform Y} / (Fintype.card H : ℝ))) := by
  apply fraction
  · intro h y; exact sum_nonneg fun x _ ↦ by split_ifs <;> simp [hp]
  · intro h; unfold row; rw [sum_comm]; simpa using hs

/-- **Zero and one use.** Zero draws reveal only the common seed and have zero TV error. One
draw gives exactly the seed-weighted average of the one-sample errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, compares the one-use joint law; the empty experiment and these
finite normalization identities are made explicit here. -/
theorem base_cases [Fintype H] [Fintype Y] (seed : H → ℝ) (p : H → Y → ℝ) (hs : ∀ h, 0 ≤ seed h) :
    reuse seed p 0 = 0 ∧ reuse seed p 1 = ∑ h, seed h * tvDist (p h) (uniform Y) := by
  constructor
  · rw [reuse]; have he : (sharedMass seed fun h ↦ productMass (fun _ : Fin 0 ↦ p h)) =
        sharedMass seed (fun _ ↦ productMass (fun _ : Fin 0 ↦ uniform Y)) := by
      funext x; simp [sharedMass, productMass]
    rw [he, tvDist_self]
  · rw [reuse, tvDist_sharedMass hs]; apply sum_congr rfl; intro h _; congr 1
    simp only [tvDist_eq_sum_abs_sub_div_two, productMass, Fintype.prod_unique]; congr 1
    exact (Equiv.funUnique (Fin 1) Y).sum_comp (fun y ↦ |p h y - uniform Y y|)

/-- **Exact amplification when a row is uniform on a subset.** For a nonempty subset of an
alphabet of size $M>0$, let a seed output a uniform symbol from those $K$ points. Its distance
after $t$ iid draws is exactly $1-(K/M)^t$, even for $t=0$. Thus the overlap upper bound can
be attained for every sample count, not only to first order in the one-use error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, defines the public-seed comparison. This subset-law equality and
its amplification behavior are auxiliary finite results here. -/
theorem restricted [Fintype Y] [Nonempty Y] [DecidableEq Y] (T : Finset Y) (hT : T.Nonempty)
    (t : ℕ) :
    let p y := if y ∈ T then (T.card : ℝ)⁻¹ else 0
    tvDist (productMass (fun _ : Fin t ↦ p)) (productMass (fun _ : Fin t ↦ uniform Y)) =
      1 - (T.card / (Fintype.card Y : ℝ))^t := by
  classical
  intro p; have hk : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  let u := uniform Y
  let keep y := if y ∈ T then u y else 0
  have hmin (x : Fin t → Y) : min (∏ i, p (x i)) (∏ i, u (x i)) = ∏ i, keep (x i) := by
    by_cases allIn : ∀ i, x i ∈ T
    · simp only [keep, p, allIn, ↓reduceIte]
      apply min_eq_right; apply prod_le_prod₀ (fun _ _ ↦ uniform_nonneg ..)
      exact fun _ _ ↦ inv_anti₀ hk (Nat.cast_le.mpr (card_le_univ T))
    · push Not at allIn; obtain ⟨i,hi⟩ := allIn
      have hzero : (∏ j, p (x j)) = 0 := prod_eq_zero (mem_univ i) (by simp [p,hi])
      rw [hzero, min_eq_left (prod_nonneg (fun j _ ↦ uniform_nonneg Y (x j)))]
      exact (prod_eq_zero (mem_univ i) (by simp [keep,hi])).symm
  have hp1 : ∑ y, p y = 1 := by simp [p, hk.ne']
  have h := sum_min_eq_one_sub_tvDist (sum_productMass_eq_one (fun _ : Fin t ↦ hp1))
    (sum_productMass_eq_one (fun _ : Fin t ↦ uniform_sum Y))
  change (∑ x : Fin t → Y, min (∏ i, p (x i)) (∏ i, u (x i))) = 1 - _ at h
  simp_rw [hmin] at h; rw [← Fintype.prod_sum (fun (_ : Fin t) y ↦ keep y)] at h
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  have hr : ∑ y, keep y = T.card / (Fintype.card Y : ℝ) := by
    simp [keep, u, uniform, div_eq_mul_inv]
  rw [hr] at h; linarith

end MathlibExt.InformationTheory.PublicSeedReuse
