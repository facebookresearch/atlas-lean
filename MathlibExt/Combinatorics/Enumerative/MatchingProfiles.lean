/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cut and join on matching profiles

A part `i` denotes one alternating component with `i` edges of each color. A partition of `n`
therefore indexes one monomial in the variables `s₁, s₂, …`, including repeated lengths. We give
both cut-and-join operators by extracting an **output coefficient**. This avoids differentiating
an infinite sum: only predecessors of the specified monomial can contribute.

The coefficient of `x^d` has weight `n = d + 1`. Its mark `r` is the exponent of `u`, not the
number of components measured by the mark: that number is `r + 1`. The differential equation
with constant term `s₁` has a unique coefficient family over a characteristic-zero field.

Separately, we count bipartite perfect matchings directly as bijections. The algebraic uniqueness
result does not assert that these finite counts satisfy the differential equation.

The two differential operators are those of Alexeev, Pologova and Alekseyev,
<https://doi.org/10.48550/arXiv.1503.05285>, Theorems 3.1 and 4.1.
-/

@[expose] public section

namespace MatchingProfiles

open Multiset

/-- The unrestricted and bipartite versions of the cut-and-join operator. -/
inductive Family where
  | unrestricted
  | bipartite
  deriving DecidableEq

/-- In weight `n`, a coefficient is indexed by `u`-degree `0 ≤ r < n` and by a partition
of `n`. Its multiplicity at length `i` is `p.parts.count i`. -/
abbrev Layer (K : Type*) (n : ℕ) := Fin n → Nat.Partition n → K

/-- The graded differential operator on monomial coefficients. A cut replaces `k` by
`a,b` with `a+b=k+1`; a join replaces `a,b` by `a+b+1`. An extension replaces `k` by `k+1`.
The bipartite operator omits the unmarked extension and has join factor one instead of two. -/
def differential {K : Type*} [Semiring K] {n : ℕ} (m : Family) (f : Layer K n) :
    Layer K (n + 1) := fun r q =>
  -- Extend a layer by zero when looking up the predecessors of an output monomial.
  let lookup (r : ℕ) (s : Multiset ℕ) : K :=
    if hr : r < n then
      if hs : s.sum = n ∧ 0 ∉ s then
        f ⟨r, hr⟩ ⟨s, fun hi => Nat.pos_of_ne_zero (fun e => hs.2 (e ▸ hi)), hs.1⟩
      else 0
    else 0
  -- s_a s_b ∂_{a+b-1}. Select ordered output lengths, not marked output occurrences.
  let cut (r : ℕ) (s : Multiset ℕ) : K :=
    ∑ a ∈ s.toFinset, ∑ b ∈ (s.erase a).toFinset,
      let k := a + b - 1
      let p := k ::ₘ ((s.erase a).erase b)
      ((k * p.count k : ℕ) : K) * lookup r p
  -- s_t ∂_a ∂_b, where a+b+1=t. The first derivative removes one occurrence, including when a=b.
  let joinParts (r t : ℕ) (tail : Multiset ℕ) : K :=
    ∑ i ∈ Finset.range (t - 2),
      let a := i + 1
      let b := t - 1 - a
      let p := a ::ₘ b ::ₘ tail
      let factor := if m = .unrestricted then 2 else 1
      ((factor * a * b * p.count a * (p.erase a).count b : ℕ) : K) * lookup r p
  -- s_{k+1} ∂_k, with either an extra factor k (unrestricted only) or an extra factor u.
  let extendPart (r t : ℕ) (tail : Multiset ℕ) : K :=
    if 2 ≤ t then
      let k := t - 1
      let p := k ::ₘ tail
      (if m = .unrestricted then ((k * k * p.count k : ℕ) : K) * lookup r p else 0) +
        (if r = 0 then 0 else ((k * p.count k : ℕ) : K) * lookup (r - 1) p)
    else 0
  cut r.val q.parts + q.parts.toFinset.sum (fun t =>
    joinParts r.val t (q.parts.erase t) + extendPart r.val t (q.parts.erase t))

/-- Coefficients of `x^d` obtained by integrating the differential equation degree by degree. -/
def coefficients (K : Type*) [Field K] (m : Family) : (d : ℕ) → Layer K (d + 1)
  | 0 => fun _ q => if q.parts = {1} then 1 else 0
  | d + 1 => fun r q => differential m (coefficients K m d) r q / ((d + 1 : ℕ) : K)

/-- The coefficient equations for `∂F/∂x = D F`, with constant term `s₁`. The multiplier
`d+1` comes from ordinary differentiation, not exponential generating function weights. -/
def IsSolution {K : Type*} [Field K] (m : Family) (f : (d : ℕ) → Layer K (d + 1)) : Prop :=
  (∀ r q, f 0 r q = if q.parts = {1} then 1 else 0) ∧
    ∀ d r q, f (d + 1) r q * ((d + 1 : ℕ) : K) = differential m (f d) r q

/-- Over a characteristic-zero field the initial monomial and the graded differential equation
determine every coefficient uniquely, for either choice of operator. -/
theorem existsUnique_solution (K : Type*) [Field K] [CharZero K] (m : Family) :
    ∃! f : (d : ℕ) → Layer K (d + 1), IsSolution m f := by
  refine ⟨coefficients K m, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · intro d r q
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  · intro f hf
    funext d
    induction d with
    | zero => exact funext fun r => funext fun q => hf.1 r q
    | succ d ih =>
      funext r q
      change f (d + 1) r q = differential m (coefficients K m d) r q / ((d + 1 : ℕ) : K)
      apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))).2
      rw [hf.2 d r q, ih]

/-- Set every length variable equal to `s` in a fixed layer. Each profile contributes one
monomial of degree its *number* of parts, not its weight. -/
noncomputable def cyclePolynomial {K : Type*} [Semiring K] {n : ℕ} (f : Layer K n)
    (r : Fin n) : Polynomial K :=
  ∑ p : Nat.Partition n, Polynomial.monomial p.parts.card (f r p)

/-- Equal cycle counts aggregate by addition, even for different length profiles. -/
theorem coeff_cyclePolynomial {K : Type*} [Semiring K] {n : ℕ} (f : Layer K n)
    (r : Fin n) (k : ℕ) : (cyclePolynomial f r).coeff k =
      ∑ p : Nat.Partition n, if p.parts.card = k then f r p else 0 := by
  classical
  rw [cyclePolynomial, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · subst k
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
  · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    apply ite_eq_right
    omega

/-- For a bipartite matching sending black `i` to white `σ i`, following its edge and then
an identity edge acts on black vertices by `σ`. Thus each alternating component contributes
one part, including a part of size one for a shared edge. -/
noncomputable def bipartiteProfile {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n := by
  simpa only [Fintype.card_fin] using σ.partition

/-- Count each bijection between the color classes once. Relative to the identity matching its
profile is that of `σ`; relative to the matching from black `i` to white `i-1` (cyclically),
the return map is `finRotate n * σ`. The latter measures the mark `h-1`. -/
noncomputable def bipartiteCount {n : ℕ} : Layer ℕ n := fun r p =>
  ∑ σ : Equiv.Perm (Fin n), if (finRotate n * σ).partition.parts.card = r.val + 1 then
    (if p = bipartiteProfile σ then 1 else 0) else 0

/-- Summing the independently defined matching counts over all profiles forgets only the
identity-relative statistic; the other component count remains fixed. -/
theorem sum_bipartiteCount {n : ℕ} (r : Fin n) :
    ∑ p : Nat.Partition n, bipartiteCount r p =
      ∑ σ : Equiv.Perm (Fin n), if (finRotate n * σ).partition.parts.card = r.val + 1 then 1
        else (0 : ℕ) := by
  classical
  unfold bipartiteCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (finRotate n * σ).partition.parts.card = r.val + 1 <;> simp [h]

/-- Setting all length variables equal in the independent count counts bijections with the two
prescribed component counts. Different profiles of the same cardinality contribute together. -/
theorem coeff_bipartite_cyclePolynomial {n : ℕ} (r : Fin n) (k : ℕ) :
    (cyclePolynomial bipartiteCount r).coeff k = ∑ σ : Equiv.Perm (Fin n),
      if (finRotate n * σ).partition.parts.card = r.val + 1 ∧
          (bipartiteProfile σ).parts.card = k then 1 else (0 : ℕ) := by
  classical
  rw [coeff_cyclePolynomial, ← Finset.sum_filter]
  unfold bipartiteCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (finRotate n * σ).partition.parts.card = r.val + 1 <;>
    by_cases hk : (bipartiteProfile σ).parts.card = k <;> simp [h, hk]

end MatchingProfiles
