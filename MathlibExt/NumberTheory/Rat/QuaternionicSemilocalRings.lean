/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.LocalGlobalReducedTraceSets
public import MathlibExt.Algebra.Quaternion.RamifiedReducedTraceSets
public import MathlibExt.NumberTheory.Rat.IntegralAtPrimes

/-!
# Koenigsmann's Proposition 6: $S_{a,b} + S_{a,b}$ is a semilocal ring

For $a, b \in \mathbb{Q}^\times$ let $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b` be the
set of reduced traces of the elements of reduced norm $1$ of the quaternion algebra $H_{a,b}$, and
$T_{a,b} = S_{a,b} + S_{a,b}$. J. Koenigsmann's Proposition 6 states
$T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where $\Delta_{a,b}$ is the set of
places (primes and $\infty$) at which $H_{a,b}$ does not split and
$\mathbb{Z}_{(\infty)} = [-4, 4] \cap \mathbb{Q}$.

This file proves the inclusion $T_{a,b} \subseteq \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$:

* `Rat.reducedTraceSet_subset`: $S_{a,b} \subseteq \mathbb{Z}_{(p)}$ for every prime
  $p \in \Delta_{a,b}$, and $S_{a,b} \subseteq [-2, 2]$ when $a, b < 0$;
* `Rat.reducedTraceSet_add_reducedTraceSet_subset`: hence $T_{a,b}$ lies in
  `Rat.integralAtPrimes (Rat.quaternionRamifiedPrimes a b)`, and in $[-4, 4]$ when $a, b < 0$.

Reference: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6 and its proof,
pp. 5–7.
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace Rat

open QuaternionAlgebra

variable {a b : ℚ}

/-- **$S_{a,b}$ lies in the semilocal ring.** Let $a, b \in \mathbb{Q}^\times$. Every
$s \in S_{a,b}$ satisfies $|s|_p \le 1$ for every prime $p \in \Delta_{a,b}$, and
$s \in [-2, 2]$ when $a < 0$ and $b < 0$, that is, when $\infty \in \Delta_{a,b}$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`).

The proof: $s \in S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$ for $p \in \Delta_{a,b}$
(`Rat.reducedTraceSet_subset_range_coe`, Fact (b)), and $s \in S_{a,b}(\mathbb{R}) = [-2, 2]$
when $a, b < 0$ (`Rat.mem_reducedTraceSet_iff`, Facts (c) and (e)).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6: "(b)
and (c) immediately give the inclusion $T_{a,b} \subseteq \bigcap_{p \in \Delta_{a,b}}
\mathbb{Z}_{(p)}$." -/
theorem reducedTraceSet_subset (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSet ℚ a b ⊆
      integralAtPrimes (quaternionRamifiedPrimes a b) ∩
        {s | a < 0 ∧ b < 0 → s ∈ Set.Icc (-2) 2} := by
  intro s hs
  obtain ⟨hinf, hfin⟩ := (mem_reducedTraceSet_iff ha hb s).1 hs
  refine ⟨fun q hq => ?_, hinf⟩
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  obtain ⟨z, hz⟩ := reducedTraceSet_subset_range_coe ha hb hq (hfin (q : ℕ) hq)
  have h : ‖(s : ℚ_[q])‖ ≤ 1 := hz ▸ PadicInt.norm_le_one z
  rw [Padic.eq_padicNorm] at h
  exact_mod_cast h

/-- **$T_{a,b} \subseteq \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$.** Let
$a, b \in \mathbb{Q}^\times$. Every $t \in S_{a,b} + S_{a,b}$ satisfies $|t|_p \le 1$ for every
prime $p \in \Delta_{a,b}$, and $t \in [-4, 4]$ when $a < 0$ and $b < 0$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6: "(b)
and (c) immediately give the inclusion $T_{a,b} \subseteq \bigcap_{p \in \Delta_{a,b}}
\mathbb{Z}_{(p)}$." -/
theorem reducedTraceSet_add_reducedTraceSet_subset (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSet ℚ a b + reducedTraceSet ℚ a b ⊆
      integralAtPrimes (quaternionRamifiedPrimes a b) ∩
        {t | a < 0 ∧ b < 0 → t ∈ Set.Icc (-4) 4} := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨hx1, hx2⟩ := reducedTraceSet_subset ha hb hx
  obtain ⟨hy1, hy2⟩ := reducedTraceSet_subset ha hb hy
  refine ⟨(integralAtPrimesSubring _).add_mem hx1 hy1, fun hab => ?_⟩
  obtain ⟨hx3, hx4⟩ := hx2 hab
  obtain ⟨hy3, hy4⟩ := hy2 hab
  exact ⟨by linarith, by linarith⟩

end Rat
