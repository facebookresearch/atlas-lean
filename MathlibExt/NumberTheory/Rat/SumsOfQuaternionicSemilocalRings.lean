/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.QuaternionicSemilocalRings
public import MathlibExt.NumberTheory.Rat.IntegralAtPrimesAdd
public import MathlibExt.Logic.DiophantineClosure
/-!
# Koenigsmann's Definition 7: semilocal rings from sums of quaternionic trace sets

For $a, b \in \mathbb{Q}^\times$ let $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b` and
let $T_{a,b} = S_{a,b} + S_{a,b}$ (`Rat.reducedTraceSumSet a b`), a set of rationals. By
Proposition 6 (`Rat.reducedTraceSet_add_reducedTraceSet`), $T_{a,b}$ is the semilocal ring
$\bigcap_{\ell} \mathbb{Z}_{(\ell)}$ over the primes $\ell \in \Delta_{a,b}$ when at least one of
$a, b$ is positive, and that ring intersected with $[-4, 4]$ when both are negative.
J. Koenigsmann's Definition 7 introduces, for $p, q \in \mathbb{Q}^\times$, the sets

* $R^{[3]}_p = T_{-1,-p} + T_{2,-p}$ (`Rat.koenigsmannR3`),
* $R^{[5]}_p = T_{-2,-p} + T_{2,-p}$ (`Rat.koenigsmannR5`),
* $R^{[7]}_p = T_{-1,-p} + T_{-2,p}$ (`Rat.koenigsmannR7`),
* $R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$ (`Rat.koenigsmannR1`).

Remark 8(a), `Rat.reducedTraceSumSet_add_reducedTraceSumSet`: for $a, b, c, d \in \mathbb{Q}^\times$
with at least one of them positive,
$T_{a,b} + T_{c,d} = \bigcap_{\ell \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(\ell)}$. The
finite places are `Rat.integralAtPrimes_add_integralAtPrimes`; when one summand is bounded at the
real place (two negative parameters), `Rat.integralAtPrimes_add_integralAtPrimes_inter_Icc` shifts
by an integer. Consequently each $R$ is a semilocal ring (`Rat.koenigsmannR3_eq`, …).

Remark 8(b): $x \in T_{a,b} + T_{c,d}$ if and only if there are four elements of reduced norm $1$,
two of $H_{a,b}$ and two of $H_{c,d}$, whose reduced traces sum to $x$
(`Rat.mem_reducedTraceSumSet_add_reducedTraceSumSet_iff`), so a sum with polynomial parameters is
Diophantine (`Rat.isDiophantine_setOf_mem_reducedTraceSumSet_add`), and so are the sets
$\{(p, x) \mid p \neq 0,\ x \in R^{[k]}_p\}$ for $k = 3, 5, 7$ and
$\{(p, q, x) \mid p, q \neq 0,\ x \in R^{[1]}_{p,q}\}$ (`Rat.isDiophantine_koenigsmannR3`, …),
over $\mathbb{Q}$ with coefficients from $\mathbb{Z}$.

Reference: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7 and Remark 8,
pp. 8–9.
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace Rat

open QuaternionAlgebra

/-- **Koenigsmann's $T_{a,b}$.** For $a, b \in \mathbb{Q}$, the set
$T_{a,b} = S_{a,b} + S_{a,b}$ of sums of two reduced traces of elements of reduced norm $1$ of
the quaternion algebra $H_{a,b}$, with $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b`.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 4, p. 4, which sets
$T_{a,b} := S_{a,b} + S_{a,b}$; the sets $R$ of Definition 7, p. 8, are sums of two of them. -/
def reducedTraceSumSet (a b : ℚ) : Set ℚ :=
  reducedTraceSet ℚ a b + reducedTraceSet ℚ a b

/-- **Proposition 6 for $T_{a,b}$.** For $a, b \in \mathbb{Q}^\times$,
$T_{a,b} = \bigcap_{\ell \in \Delta_{a,b}} \mathbb{Z}_{(\ell)}$, written with the primes of
$\Delta_{a,b}$ and the condition $t \in [-4, 4]$ when $a < 0$ and $b < 0$, that is, when
$\infty \in \Delta_{a,b}$ (`Rat.reducedTraceSet_add_reducedTraceSet`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any
$a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$". -/
theorem reducedTraceSumSet_eq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSumSet a b =
      integralAtPrimes (quaternionRamifiedPrimes a b) ∩ {t | a < 0 ∧ b < 0 → t ∈ Set.Icc (-4) 4} :=
  reducedTraceSet_add_reducedTraceSet ha hb

/-- **Koenigsmann's $R^{[3]}_p$.** For $p \in \mathbb{Q}$,
$R^{[3]}_p = T_{-1,-p} + T_{2,-p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let $R^{[3]}_p := T_{-1,-p} + T_{2,-p}$". -/
def koenigsmannR3 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-1) (-p) + reducedTraceSumSet 2 (-p)

/-- **Koenigsmann's $R^{[5]}_p$.** For $p \in \mathbb{Q}$,
$R^{[5]}_p = T_{-2,-p} + T_{2,-p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[5]}_p := T_{-2,-p} + T_{2,-p}$". -/
def koenigsmannR5 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-2) (-p) + reducedTraceSumSet 2 (-p)

/-- **Koenigsmann's $R^{[7]}_p$.** For $p \in \mathbb{Q}$,
$R^{[7]}_p = T_{-1,-p} + T_{-2,p}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[7]}_p := T_{-1,-p} + T_{-2,p}$". -/
def koenigsmannR7 (p : ℚ) : Set ℚ :=
  reducedTraceSumSet (-1) (-p) + reducedTraceSumSet (-2) p

/-- **Koenigsmann's $R^{[1]}_{p,q}$.** For $p, q \in \mathbb{Q}$,
$R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 7, p. 8: "For
$p, q \in \mathbb{Q}^\times$, let […] $R^{[1]}_{p,q} := T_{-2p,q} + T_{2p,q}$". -/
def koenigsmannR1 (p q : ℚ) : Set ℚ :=
  reducedTraceSumSet (-2 * p) q + reducedTraceSumSet (2 * p) q

/-- **A bound at the real place does not shrink the sum.** For sets $\Delta_1, \Delta_2$ of primes
and any condition $P$,
$$\bigcap_{\ell \in \Delta_1} \mathbb{Z}_{(\ell)} +
  \Bigl(\bigcap_{\ell \in \Delta_2} \mathbb{Z}_{(\ell)} \cap
    \{t \mid P \Rightarrow t \in [-4, 4]\}\Bigr)
  = \bigcap_{\ell \in \Delta_1 \cap \Delta_2} \mathbb{Z}_{(\ell)}.$$

The proof: write $t = x + y$ by `Rat.integralAtPrimes_add_integralAtPrimes`; then
$t = (x + \lfloor y \rfloor) + (y - \lfloor y \rfloor)$ with $y - \lfloor y \rfloor \in [0, 1)$,
as integers are integral at every prime. This replaces the approximation at the real place.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Remark 8(a), p. 9: "For
'⊇', assume $x \in \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$. By
approximation, there is $y \in \mathbb{Q}$ such that […]", in the case where one of the two
summands is bounded at the real place. -/
theorem integralAtPrimes_add_integralAtPrimes_inter_Icc (Δ₁ Δ₂ : Set Nat.Primes) (P : Prop) :
    integralAtPrimes Δ₁ + (integralAtPrimes Δ₂ ∩ {t | P → t ∈ Set.Icc (-4) 4}) =
      integralAtPrimes (Δ₁ ∩ Δ₂) := by
  rw [← integralAtPrimes_add_integralAtPrimes]
  refine (Set.add_subset_add_left Set.inter_subset_left).antisymm ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hn := intCast_mem_integralAtPrimes Δ₁ ⌊y⌋
  have hn' := intCast_mem_integralAtPrimes Δ₂ ⌊y⌋
  refine ⟨x + ⌊y⌋, (integralAtPrimesSubring Δ₁).add_mem hx hn, y - ⌊y⌋,
    ⟨(integralAtPrimesSubring Δ₂).sub_mem hy hn', fun _ => ?_⟩, by ring⟩
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  exact ⟨by linarith, by linarith⟩

/-- **$T_{a,b}$ when $\infty \notin \Delta_{a,b}$.** For $a, b \in \mathbb{Q}^\times$ with $a > 0$
or $b > 0$, $T_{a,b} = \bigcap_{\ell \in \Delta_{a,b}} \mathbb{Z}_{(\ell)}$ over the primes of
$\Delta_{a,b}$ alone.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5, with
Observation 5, p. 4: "$p \in \Delta_{a,b}$ if and only if […] for $p = \infty$: $a < 0$ and
$b < 0$." -/
theorem reducedTraceSumSet_eq_of_pos {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ∨ 0 < b) :
    reducedTraceSumSet a b = integralAtPrimes (quaternionRamifiedPrimes a b) := by
  rw [reducedTraceSumSet_eq ha hb, Set.inter_eq_left]
  intro t _ hab
  rcases h with h | h
  · exact absurd hab.1 (not_lt.2 h.le)
  · exact absurd hab.2 (not_lt.2 h.le)

/-- **Koenigsmann's Remark 8(a).** For $a, b, c, d \in \mathbb{Q}^\times$ with at least one of
them positive,
$$T_{a,b} + T_{c,d} = \bigcap_{\ell \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(\ell)},$$
stated with the primes of $\Delta_{a,b} \cap \Delta_{c,d}$: the real place is not in
$\Delta_{a,b} \cap \Delta_{c,d}$, as one of the two pairs has a positive entry. The other summand
may be bounded at the real place; `Rat.integralAtPrimes_add_integralAtPrimes_inter_Icc` covers
that case.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(a), p. 8: "For any
$a, b, c, d \in \mathbb{Q}^\times$ with at least one of them positive,
$T_{a,b} + T_{c,d} = \bigcap_{l \in \Delta_{a,b}} \mathbb{Z}_{(l)} +
\bigcap_{l \in \Delta_{c,d}} \mathbb{Z}_{(l)} =
\bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$", and its proof, p. 9: "The first
equation is from Proposition 6." -/
theorem reducedTraceSumSet_add_reducedTraceSumSet {a b c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d) :
    reducedTraceSumSet a b + reducedTraceSumSet c d =
      integralAtPrimes (quaternionRamifiedPrimes a b ∩ quaternionRamifiedPrimes c d) := by
  rcases h with h | h | h
  · rw [reducedTraceSumSet_eq_of_pos ha hb (Or.inl h), reducedTraceSumSet_eq hc hd,
      integralAtPrimes_add_integralAtPrimes_inter_Icc]
  · rw [reducedTraceSumSet_eq_of_pos ha hb (Or.inr h), reducedTraceSumSet_eq hc hd,
      integralAtPrimes_add_integralAtPrimes_inter_Icc]
  · rw [add_comm, reducedTraceSumSet_eq_of_pos hc hd h, reducedTraceSumSet_eq ha hb,
      integralAtPrimes_add_integralAtPrimes_inter_Icc, Set.inter_comm]

/-- **Koenigsmann's Remark 8(a), over the places of $\Delta_{a,b} \cap \Delta_{c,d}$.** For
$a, b, c, d \in \mathbb{Q}^\times$ with at least one of them positive,
$T_{a,b} + T_{c,d} = \bigcap_{v \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(v)}$, with
$\Delta_{a,b}$ = `Rat.quaternionNonsplitPlaces a b` and $\mathbb{Z}_{(v)}$ =
`Rat.koenigsmannIntegralAtPlace v`.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(a), p. 8: "For any
$a, b, c, d \in \mathbb{Q}^\times$ with at least one of them positive, $T_{a,b} + T_{c,d} = […] =
\bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$". -/
theorem reducedTraceSumSet_add_reducedTraceSumSet_eq_iInter {a b c d : ℚ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d) :
    reducedTraceSumSet a b + reducedTraceSumSet c d =
      ⋂ v ∈ quaternionNonsplitPlaces a b ∩ quaternionNonsplitPlaces c d,
        koenigsmannIntegralAtPlace v := by
  rw [reducedTraceSumSet_add_reducedTraceSumSet ha hb hc hd h]
  ext t
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · rintro ht v ⟨hv₁, hv₂⟩
    induction v using WithTop.recTopCoe with
    | top =>
      obtain ⟨ha', hb'⟩ := (top_mem_quaternionNonsplitPlaces_iff ha hb).1 hv₁
      obtain ⟨hc', hd'⟩ := (top_mem_quaternionNonsplitPlaces_iff hc hd).1 hv₂
      exfalso
      rcases h with h | h | h | h <;> linarith
    | coe q =>
      exact ht q ⟨(coe_mem_quaternionNonsplitPlaces_iff a b q).1 hv₁,
        (coe_mem_quaternionNonsplitPlaces_iff c d q).1 hv₂⟩
  · intro h q hq
    exact h q ⟨(coe_mem_quaternionNonsplitPlaces_iff a b q).2 hq.1,
      (coe_mem_quaternionNonsplitPlaces_iff c d q).2 hq.2⟩

/-- **$R^{[3]}_p$ is a semilocal ring.** For $p \in \mathbb{Q}^\times$,
$R^{[3]}_p = \bigcap_{\ell \in \Delta_{-1,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(a), p. 8, applied as in
the proof of Proposition 10(b), p. 10: "by Remark 8(a), $R^{[3]}_p := T_{-1,-p} + T_{2,-p} =
\bigcap_{l \in \Delta_{-1,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(l)}$". -/
theorem koenigsmannR3_eq {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR3 p =
      integralAtPrimes (quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes 2 (-p)) :=
  reducedTraceSumSet_add_reducedTraceSumSet (by norm_num) (neg_ne_zero.2 hp) (by norm_num)
    (neg_ne_zero.2 hp) (Or.inr (Or.inr (Or.inl two_pos)))

/-- **$R^{[5]}_p$ is a semilocal ring.** For $p \in \mathbb{Q}^\times$,
$R^{[5]}_p = \bigcap_{\ell \in \Delta_{-2,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(a), p. 8, applied as in
the proof of Proposition 10(b), p. 10, with
$\bigcap_{l \in \Delta_{-2,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(l)}$. -/
theorem koenigsmannR5_eq {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR5 p =
      integralAtPrimes (quaternionRamifiedPrimes (-2) (-p) ∩ quaternionRamifiedPrimes 2 (-p)) :=
  reducedTraceSumSet_add_reducedTraceSumSet (by norm_num) (neg_ne_zero.2 hp) (by norm_num)
    (neg_ne_zero.2 hp) (Or.inr (Or.inr (Or.inl two_pos)))

/-- **$R^{[7]}_p$ is a semilocal ring.** For $p \in \mathbb{Q}^\times$,
$R^{[7]}_p = \bigcap_{\ell \in \Delta_{-1,-p} \cap \Delta_{-2,p}} \mathbb{Z}_{(\ell)}$: one of
$-p$ and $p$ is positive.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(a), p. 8, applied as in
the proof of Proposition 10(b), p. 10, with
$\bigcap_{l \in \Delta_{-1,-p} \cap \Delta_{-2,p}} \mathbb{Z}_{(l)}$. -/
theorem koenigsmannR7_eq {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR7 p =
      integralAtPrimes (quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes (-2) p) := by
  refine reducedTraceSumSet_add_reducedTraceSumSet (by norm_num) (neg_ne_zero.2 hp) (by norm_num)
    hp ?_
  rcases hp.lt_or_gt with h | h
  · exact Or.inr (Or.inl (neg_pos.2 h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **$R^{[1]}_{p,q}$ is a semilocal ring.** For $p, q \in \mathbb{Q}^\times$,
$R^{[1]}_{p,q} = \bigcap_{\ell \in \Delta_{-2p,q} \cap \Delta_{2p,q}} \mathbb{Z}_{(\ell)}$: one of
$-2p$ and $2p$ is positive.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 10(c), p. 10:
"The first statement is immediate from Remark 8(a)", for
$R^{[1]}_{p,q} = \bigcap_{l \in P(p,q)} \mathbb{Z}_{(l)}$ with
$P(p, q) := \Delta_{-2p,q} \cap \Delta_{2p,q}$. -/
theorem koenigsmannR1_eq {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) :
    koenigsmannR1 p q =
      integralAtPrimes
        (quaternionRamifiedPrimes (-2 * p) q ∩ quaternionRamifiedPrimes (2 * p) q) := by
  have h2p : (2 : ℚ) * p ≠ 0 := mul_ne_zero two_ne_zero hp
  have hm2p : (-2 : ℚ) * p ≠ 0 := mul_ne_zero (by norm_num) hp
  refine reducedTraceSumSet_add_reducedTraceSumSet hm2p hq h2p hq ?_
  rcases hp.lt_or_gt with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (Or.inl (by linarith)))

section Diophantine

open MvPolynomial MetaMathlibExt

/-- **$T_{a,b} + T_{c,d}$ by norm equations.** For $a, b, c, d, x \in \mathbb{Q}$,
$x \in T_{a,b} + T_{c,d}$ if and only if there are $y_{i,j} \in \mathbb{Q}$
($0 \le i, j \le 3$) with $x = 2(y_{0,0} + y_{1,0} + y_{2,0} + y_{3,0})$ and
$y_{i,0}^2 - a_i y_{i,1}^2 - b_i y_{i,2}^2 + a_i b_i y_{i,3}^2 = 1$ for every $i$, where
$(a_i, b_i) = (a, b)$ for $i = 0, 1$ and $(c, d)$ for $i = 2, 3$: $x$ is a sum of four reduced
traces of elements of reduced norm $1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 4, p. 4:
"$S_{a,b} := \{2x_1 \in \mathbb{Q} \mid \exists x_2, x_3, x_4 \in \mathbb{Q} :
x_1^2 - ax_2^2 - bx_3^2 + abx_4^2 = 1\}$" and "$T_{a,b} := S_{a,b} + S_{a,b}$ – note that
$T_{a,b}$ is an existentially defined subset of $\mathbb{Q}$". -/
theorem mem_reducedTraceSumSet_add_reducedTraceSumSet_iff {a b c d x : ℚ} :
    x ∈ reducedTraceSumSet a b + reducedTraceSumSet c d ↔
      ∃ y : Fin 4 × Fin 4 → ℚ, x = 2 * (y (0, 0) + y (1, 0) + y (2, 0) + y (3, 0)) ∧
        ∀ i : Fin 4, y (i, 0) ^ 2 - ![a, a, c, c] i * y (i, 1) ^ 2 -
          ![b, b, d, d] i * y (i, 2) ^ 2 + ![a, a, c, c] i * ![b, b, d, d] i * y (i, 3) ^ 2 =
            1 := by
  constructor
  · rintro ⟨_, ⟨_, ⟨x₁, x₂, x₃, x₄, hx, rfl⟩, _, ⟨y₁, y₂, y₃, y₄, hy, rfl⟩, rfl⟩, _,
      ⟨_, ⟨z₁, z₂, z₃, z₄, hz, rfl⟩, _, ⟨w₁, w₂, w₃, w₄, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨fun ij => ![![x₁, x₂, x₃, x₄], ![y₁, y₂, y₃, y₄], ![z₁, z₂, z₃, z₄],
      ![w₁, w₂, w₃, w₄]] ij.1 ij.2, by simp; ring, fun i => ?_⟩
    fin_cases i
    · simpa using hx
    · simpa using hy
    · simpa using hz
    · simpa using hw
  · rintro ⟨y, rfl, hy⟩
    refine ⟨2 * y (0, 0) + 2 * y (1, 0),
      ⟨_, ⟨y (0, 0), y (0, 1), y (0, 2), y (0, 3), by simpa using hy 0, rfl⟩,
        _, ⟨y (1, 0), y (1, 1), y (1, 2), y (1, 3), by simpa using hy 1, rfl⟩, rfl⟩,
      2 * y (2, 0) + 2 * y (3, 0),
      ⟨_, ⟨y (2, 0), y (2, 1), y (2, 2), y (2, 3), by simpa using hy 2, rfl⟩,
        _, ⟨y (3, 0), y (3, 1), y (3, 2), y (3, 3), by simpa using hy 3, rfl⟩, rfl⟩, by ring⟩

/-- **Sums $T_{a,b} + T_{c,d}$ with polynomial parameters are Diophantine.** Let
$g, f_a, f_b, f_c, f_d$ be polynomials with integer coefficients in $x_1, \dots, x_k$. The set of
$x \in \mathbb{Q}^k$ with $g(x) \in T_{f_a(x), f_b(x)} + T_{f_c(x), f_d(x)}$ is Diophantine over
$\mathbb{Q}$ with coefficients from $\mathbb{Z}$, uniformly in $x$: it is cut out by the five
equations of `Rat.mem_reducedTraceSumSet_add_reducedTraceSumSet_iff` in sixteen auxiliary
variables.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Remark 8(b), p. 9:
"This is immediate from definitions 4 and 7." -/
theorem isDiophantine_setOf_mem_reducedTraceSumSet_add {k : ℕ}
    (g fa fb fc fd : MvPolynomial (Fin k) ℤ) :
    IsDiophantine (Int.castRingHom ℚ) {x : Fin k → ℚ | eval₂ (Int.castRingHom ℚ) x g ∈
      reducedTraceSumSet (eval₂ (Int.castRingHom ℚ) x fa) (eval₂ (Int.castRingHom ℚ) x fb) +
        reducedTraceSumSet (eval₂ (Int.castRingHom ℚ) x fc) (eval₂ (Int.castRingHom ℚ) x fd)} := by
  set φ := Int.castRingHom ℚ
  let Y : Fin 4 × Fin 4 → MvPolynomial (Fin k ⊕ (Fin 4 × Fin 4)) ℤ := fun ij => X (Sum.inr ij)
  let A : Fin 4 → MvPolynomial (Fin k ⊕ (Fin 4 × Fin 4)) ℤ :=
    ![rename Sum.inl fa, rename Sum.inl fa, rename Sum.inl fc, rename Sum.inl fc]
  let B : Fin 4 → MvPolynomial (Fin k ⊕ (Fin 4 × Fin 4)) ℤ :=
    ![rename Sum.inl fb, rename Sum.inl fb, rename Sum.inl fd, rename Sum.inl fd]
  refine isDiophantine_of_finite φ (ι := Fin 4 × Fin 4) (κ := Option (Fin 4))
    (fun j => match j with
      | none => rename Sum.inl g - 2 * (Y (0, 0) + Y (1, 0) + Y (2, 0) + Y (3, 0))
      | some i => Y (i, 0) ^ 2 - A i * Y (i, 1) ^ 2 - B i * Y (i, 2) ^ 2 +
          A i * B i * Y (i, 3) ^ 2 - 1) fun x => ?_
  rw [Set.mem_ofPred_eq, mem_reducedTraceSumSet_add_reducedTraceSumSet_iff]
  refine exists_congr fun y => ?_
  have hA : ∀ i, eval₂ φ (Sum.elim x y) (A i) =
      ![eval₂ φ x fa, eval₂ φ x fa, eval₂ φ x fc, eval₂ φ x fc] i := by
    intro i
    fin_cases i <;> simp [A, eval₂_rename]
  have hB : ∀ i, eval₂ φ (Sum.elim x y) (B i) =
      ![eval₂ φ x fb, eval₂ φ x fb, eval₂ φ x fd, eval₂ φ x fd] i := by
    intro i
    fin_cases i <;> simp [B, eval₂_rename]
  have h2 : eval₂ φ (Sum.elim x y) (2 : MvPolynomial (Fin k ⊕ (Fin 4 × Fin 4)) ℤ) = 2 :=
    map_ofNat (eval₂Hom φ (Sum.elim x y)) 2
  simp only [Option.forall, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, h2,
    eval₂_one, eval₂_rename, Sum.elim_comp_inl, Sum.elim_inr, hA, hB, Y, sub_eq_zero]

/-- **Koenigsmann's Remark 8(b) for $R^{[3]}$.** The set
$\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid x \in R^{[3]}_p\}$, as the points
$(x_0, x_1) \in \mathbb{Q}^2$ with $x_0 \neq 0$ and $x_1 \in R^{[3]}_{x_0}$, is Diophantine over
$\mathbb{Q}$ with coefficients from $\mathbb{Z}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(b), p. 8: "The R's are
existentially defined, uniform in $p$ and $q$, so that for $k = 3, 5$ or $7$ the sets
$\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid x \in R^{[k]}_p\}$ […] are diophantine",
with its proof, p. 9: "This is immediate from definitions 4 and 7." -/
theorem isDiophantine_koenigsmannR3 :
    IsDiophantine (Int.castRingHom ℚ) {x : Fin 2 → ℚ | x 0 ≠ 0 ∧ x 1 ∈ koenigsmannR3 (x 0)} := by
  have h := (isDiophantine_setOf_ne_zero (Int.castRingHom ℚ) (0 : Fin 2)).inter
    (isDiophantine_setOf_mem_reducedTraceSumSet_add (X 1) (-1) (-X 0) (C 2) (-X 0))
  convert h using 1
  ext x
  simp [koenigsmannR3]

/-- **Koenigsmann's Remark 8(b) for $R^{[5]}$.** The set
$\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid x \in R^{[5]}_p\}$, as the points
$(x_0, x_1) \in \mathbb{Q}^2$ with $x_0 \neq 0$ and $x_1 \in R^{[5]}_{x_0}$, is Diophantine over
$\mathbb{Q}$ with coefficients from $\mathbb{Z}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(b), p. 8: "for
$k = 3, 5$ or $7$ the sets $\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid
x \in R^{[k]}_p\}$ […] are diophantine". -/
theorem isDiophantine_koenigsmannR5 :
    IsDiophantine (Int.castRingHom ℚ) {x : Fin 2 → ℚ | x 0 ≠ 0 ∧ x 1 ∈ koenigsmannR5 (x 0)} := by
  have h := (isDiophantine_setOf_ne_zero (Int.castRingHom ℚ) (0 : Fin 2)).inter
    (isDiophantine_setOf_mem_reducedTraceSumSet_add (X 1) (C (-2)) (-X 0) (C 2) (-X 0))
  convert h using 1
  ext x
  simp [koenigsmannR5]

/-- **Koenigsmann's Remark 8(b) for $R^{[7]}$.** The set
$\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid x \in R^{[7]}_p\}$, as the points
$(x_0, x_1) \in \mathbb{Q}^2$ with $x_0 \neq 0$ and $x_1 \in R^{[7]}_{x_0}$, is Diophantine over
$\mathbb{Q}$ with coefficients from $\mathbb{Z}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(b), p. 8: "for
$k = 3, 5$ or $7$ the sets $\{(p, x) \in \mathbb{Q}^\times \times \mathbb{Q} \mid
x \in R^{[k]}_p\}$ […] are diophantine". -/
theorem isDiophantine_koenigsmannR7 :
    IsDiophantine (Int.castRingHom ℚ) {x : Fin 2 → ℚ | x 0 ≠ 0 ∧ x 1 ∈ koenigsmannR7 (x 0)} := by
  have h := (isDiophantine_setOf_ne_zero (Int.castRingHom ℚ) (0 : Fin 2)).inter
    (isDiophantine_setOf_mem_reducedTraceSumSet_add (X 1) (-1) (-X 0) (C (-2)) (X 0))
  convert h using 1
  ext x
  simp [koenigsmannR7]

/-- **Koenigsmann's Remark 8(b) for $R^{[1]}$.** The set
$\{(p, q, x) \in \mathbb{Q}^\times \times \mathbb{Q}^\times \times \mathbb{Q} \mid
x \in R^{[1]}_{p,q}\}$, as the points $(x_0, x_1, x_2) \in \mathbb{Q}^3$ with $x_0 \neq 0$,
$x_1 \neq 0$ and $x_2 \in R^{[1]}_{x_0,x_1}$, is Diophantine over $\mathbb{Q}$ with coefficients
from $\mathbb{Z}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Remark 8(b), p. 8: "and the set
$\{(p, q, x) \in \mathbb{Q}^\times \times \mathbb{Q}^\times \times \mathbb{Q} \mid
x \in R^{[1]}_{p,q}\}$ are diophantine", with its proof, p. 9: "This is immediate from
definitions 4 and 7." -/
theorem isDiophantine_koenigsmannR1 :
    IsDiophantine (Int.castRingHom ℚ)
      {x : Fin 3 → ℚ | x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ∈ koenigsmannR1 (x 0) (x 1)} := by
  have h := (isDiophantine_setOf_ne_zero (Int.castRingHom ℚ) (0 : Fin 3)).inter
    ((isDiophantine_setOf_ne_zero (Int.castRingHom ℚ) (1 : Fin 3)).inter
      (isDiophantine_setOf_mem_reducedTraceSumSet_add (X 2) (C (-2) * X 0) (X 1) (C 2 * X 0)
        (X 1)))
  convert h using 1
  ext x
  simp [koenigsmannR1]

end Diophantine

end Rat
