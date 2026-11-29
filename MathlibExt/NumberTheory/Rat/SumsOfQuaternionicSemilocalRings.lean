/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.QuaternionicSemilocalRings
public import MathlibExt.NumberTheory.Rat.IntegralAtPrimesAdd
/-!
# Koenigsmann's Definition 7: sums of quaternionic semilocal rings

For $a, b \in \mathbb{Q}^\times$ let $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b` and
$T_{a,b} = S_{a,b} + S_{a,b}$ (`Rat.reducedTraceSumSet a b`), which is the semilocal ring
$\bigcap_{\ell \in \Delta_{a,b}} \mathbb{Z}_{(\ell)}$ by Proposition 6
(`Rat.reducedTraceSet_add_reducedTraceSet`). J. Koenigsmann's Definition 7 introduces, for
$p, q \in \mathbb{Q}^\times$, the sets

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

end Rat
