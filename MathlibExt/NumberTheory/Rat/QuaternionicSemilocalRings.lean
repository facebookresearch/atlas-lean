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
public import MathlibExt.Algebra.Quaternion.NonsplitPlaces
public import MathlibExt.FieldTheory.Finite.SumsOfTwoTracesLargeFields
public import MathlibExt.NumberTheory.Rat.LocalGlobal

/-!
# Koenigsmann's Proposition 6: $S_{a,b} + S_{a,b}$ as an intersection over $\Delta_{a,b}$

For $a, b \in \mathbb{Q}^\times$ let $S_{a,b}$ = `QuaternionAlgebra.reducedTraceSet ℚ a b` be the
set of reduced traces of the elements of reduced norm $1$ of the quaternion algebra $H_{a,b}$, and
$T_{a,b} = S_{a,b} + S_{a,b}$. J. Koenigsmann's Proposition 6 states
$T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where $\Delta_{a,b}$ is the set of
places (primes and $\infty$) at which $H_{a,b}$ does not split and
$\mathbb{Z}_{(\infty)} = [-4, 4] \cap \mathbb{Q}$, Koenigsmann's notation for an interval, which
is not a ring. When $\infty \notin \Delta_{a,b}$, $T_{a,b}$ is the semilocal ring
$\bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$ of $\mathbb{Q}$.

The main results:

* `Rat.reducedTraceSet_add_reducedTraceSet`: Proposition 6, with the intersection written as
  `Rat.integralAtPrimes (Rat.quaternionRamifiedPrimes a b)` (the primes of $\Delta_{a,b}$),
  intersected with $[-4, 4]$ when $a < 0$ and $b < 0$, which is when $\infty \in \Delta_{a,b}$;
* `Rat.reducedTraceSet_add_reducedTraceSet_eq_iInter`: the same as an intersection over
  `Rat.quaternionNonsplitPlaces a b` of the sets `Rat.koenigsmannIntegralAtPlace v`.

The steps:

* `Rat.reducedTraceSet_subset` and `Rat.reducedTraceSet_add_reducedTraceSet_subset`: the
  inclusion $\subseteq$, from Facts (b) and (c);
* `Rat.mem_reducedTraceSet_of_not_isSquare`: at a prime $p \in \Delta_{a,b}$, every
  $s \in \mathbb{Q}_p$ with $s^2 - 4$ not a square lies in $S_{a,b}(\mathbb{Q}_p)$;
* `Rat.exists_forall_norm_sub_lt_mem_reducedTraceSet`: the source's $\mathbb{Z}_p = V_p + V_p$
  with $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ open, for every prime $p \in \Delta_{a,b}$;
* `Rat.subset_reducedTraceSet_add_reducedTraceSet`: the inclusion $\supseteq$, by weak
  approximation (`Rat.Place.exists_forall_norm_sub_lt`) and Fact (e)
  (`Rat.mem_reducedTraceSet_iff`).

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

/-- **$S_{a,b}$ lies in $\mathbb{Z}_{(p)}$ for $p \in \Delta_{a,b}$, and in $[-2, 2]$ when
$\infty \in \Delta_{a,b}$.** Let $a, b \in \mathbb{Q}^\times$. Every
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

section Local

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **A non-square discriminant gives a reduced trace at a ramified prime.** Let
$a, b \in \mathbb{Q}^\times$, let $p \in \Delta_{a,b}$ and let $s \in \mathbb{Q}_p$. If
$s^2 - 4$ is not a square in $\mathbb{Q}_p$, then $s \in S_{a,b}(\mathbb{Q}_p)$.

The proof: a root $r$ of $x^2 - sx + 1$ would give $s^2 - 4 = (2r - s)^2$, so $x^2 - sx + 1$ is
irreducible, hence a reduced characteristic polynomial
(`Rat.exists_reducedCharpoly_eq_iff_of_mem_quaternionRamifiedPrimes`).

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1(ii), p. 3 of the author's version
with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "$x^2 - sx
+ 1$ is a reduced characteristic polynomial if and only if it is a power of a monic irreducible
polynomial in $\mathbb{Q}_p[x]$." It is the form in which J. Koenigsmann, "Defining $\mathbb{Z}$ in
$\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT]
(13 Nov 2013), proof of Proposition 6, p. 6, uses "an easy direct calculation in the cases
$p = 3, 5, 7, 11$" for $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$. -/
theorem mem_reducedTraceSet_of_not_isSquare (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : ⟨p, Fact.out⟩ ∈ quaternionRamifiedPrimes a b) {s : ℚ_[p]}
    (hs : ¬IsSquare (s ^ 2 - 4)) :
    s ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  have hm : (X ^ 2 - C s * X + 1 : ℚ_[p][X]).Monic := by monicity!
  have hd : (X ^ 2 - C s * X + 1 : ℚ_[p][X]).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (X ^ 2 - C s * X + 1 : ℚ_[p][X]) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => hs ?_
    rw [mem_roots hm.ne_zero, IsRoot] at hr
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hr
    exact ⟨2 * r - s, by linear_combination (-4 : ℚ_[p]) * hr⟩
  obtain ⟨α, hα⟩ :=
    (exists_reducedCharpoly_eq_iff_of_mem_quaternionRamifiedPrimes ha hb hp hm hd).2 (Or.inl hirr)
  exact mem_reducedTraceSet_iff_exists_reducedCharpoly.2 ⟨α, hα.symm⟩

/-- **An element of odd valuation is not a square.** If $x \in \mathbb{Q}_p$ has
$\lVert x \rVert = p^{-m}$ with $m$ odd, then $x$ is not a square in $\mathbb{Q}_p$, since the
norm of a nonzero square is an even power of $p$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6, the
"easy direct calculation" behind $(\pm 2 + p\mathbb{Z}_p) \setminus (\pm 2 + p^2 \mathbb{Z}_p)
\subseteq S_{a,b}(\mathbb{Q}_p)$: there $s^2 - 4$ has valuation $1$. -/
private theorem not_isSquare_of_norm_eq_zpow {x : ℚ_[p]} {m : ℤ} (hm : Odd m)
    (h : ‖x‖ = (p : ℝ) ^ (-m)) : ¬IsSquare x := by
  rintro ⟨r, rfl⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : r ≠ 0 := by
    rintro rfl
    rw [mul_zero, norm_zero] at h
    exact (zpow_pos (by linarith) _).ne' h.symm
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hr, ← zpow_add₀ (by linarith)] at h
  have := zpow_right_injective₀ (a := (p : ℝ)) (by linarith) hp1.ne' h
  obtain ⟨k, hk⟩ := hm
  omega

/-- **A non-square residue of $s^2 - 4$.** Let $u \in \mathbb{Z}_p$ and $k \in \mathbb{N}$. If the
residue of $u^2 - 4$ in $\mathbb{Z}/p^k\mathbb{Z}$ is not a square, then $u^2 - 4$ is not a square
in $\mathbb{Q}_p$: a square root of $u^2 - 4$ would lie in $\mathbb{Z}_p$ and reduce to a square
root of its residue.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6, the
inclusions $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ on residue classes: for
$\varphi_p(s) \in U_p$ the residue of $s^2 - 4$ is a non-square in $\mathbb{F}_p$. -/
private theorem not_isSquare_sq_sub_four_of_toZModPow {u : ℤ_[p]} (k : ℕ)
    (h : ∀ r : ZMod (p ^ k), r * r ≠ PadicInt.toZModPow k u ^ 2 - 4) :
    ¬IsSquare ((u : ℚ_[p]) ^ 2 - 4) := by
  rintro ⟨r, hr⟩
  have hu : (u : ℚ_[p]) ^ 2 - 4 = ((u ^ 2 - 4 : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_pow]
    rfl
  have hn : ‖r‖ * ‖r‖ ≤ 1 := by
    rw [← norm_mul, ← hr, hu]
    exact PadicInt.norm_le_one _
  have hr1 : ‖r‖ ≤ 1 := by nlinarith [norm_nonneg r]
  obtain ⟨r', hr'⟩ : ∃ r' : ℤ_[p], (r' : ℚ_[p]) = r :=
    ⟨⟨r, (PadicInt.mem_subring_iff p).2 hr1⟩, rfl⟩
  have he : u ^ 2 - 4 = r' * r' := PadicInt.ext (by rw [← hu, hr, PadicInt.coe_mul, hr'])
  apply h (PadicInt.toZModPow k r')
  rw [← map_mul, ← he, map_sub, map_pow, map_ofNat]

/-- Two $p$-adic integers at distance at most $p^{-k}$ have the same residue modulo $p^k$. -/
private theorem toZModPow_eq_of_norm_sub_le {x y : ℤ_[p]} {k : ℕ}
    (h : ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ))) : PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact h

/-- A point within $1/16 \le p^{-k}$ of a $p$-adic integer $s_0$ is a $p$-adic integer with the
same residue modulo $p^k$. -/
private theorem exists_eq_toZModPow_eq (s₀ : ℤ_[p]) {k : ℕ}
    (hr : (16 : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(k : ℤ))) {s : ℚ_[p]} (hs : ‖s - s₀‖ < 16⁻¹) :
    ∃ u : ℤ_[p], (u : ℚ_[p]) = s ∧ PadicInt.toZModPow k u = PadicInt.toZModPow k s₀ := by
  have h1 : ‖s‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (s - s₀) (s₀ : ℚ_[p])
    rw [sub_add_cancel] at this
    refine this.trans (max_le (by linarith) (PadicInt.norm_le_one s₀))
  obtain ⟨u, rfl⟩ : ∃ u : ℤ_[p], (u : ℚ_[p]) = s := ⟨⟨s, (PadicInt.mem_subring_iff p).2 h1⟩, rfl⟩
  refine ⟨u, rfl, toZModPow_eq_of_norm_sub_le ?_⟩
  rw [PadicInt.norm_def, PadicInt.coe_sub]
  exact hs.le.trans hr

/-- The residue modulo $p^k$ of $2 + p^k$ is $2$. -/
private theorem toZModPow_two_add_pow (k : ℕ) :
    PadicInt.toZModPow k (2 + (p : ℤ_[p]) ^ k) = 2 := by
  rw [map_add, map_pow, map_ofNat, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, add_zero]

/-- The local step from a residue certificate: if every residue $c$ modulo $p^k$ is the sum of two
residues with non-square $s^2 - 4$, or of such a residue and $\pm 2$, and if the points within
$1/16$ of $2 + p^k$ have non-square $s^2 - 4$, then every $t \in \mathbb{Z}_p$ is, near some
$s_0$, a sum of two elements of $S_{a,b}(\mathbb{Q}_p)$. -/
private theorem exists_of_certificate (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : ⟨p, Fact.out⟩ ∈ quaternionRamifiedPrimes a b) (k : ℕ)
    (hr : (16 : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (h2 : ∀ s : ℚ_[p], ‖s - (2 + (p : ℚ_[p]) ^ k)‖ < 16⁻¹ → ¬IsSquare (s ^ 2 - 4))
    (hcert : ∀ c : ZMod (p ^ k),
      (∃ σ : ZMod (p ^ k), (∀ r, r * r ≠ σ ^ 2 - 4) ∧ ∀ r, r * r ≠ (c - σ) ^ 2 - 4) ∨
        (∀ r, r * r ≠ (c - 2) ^ 2 - 4) ∨ ∀ r, r * r ≠ (c + 2) ^ 2 - 4)
    {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) :
    ∃ s₀ : ℚ_[p], ∀ s : ℚ_[p], ‖s - s₀‖ < 16⁻¹ →
      s ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) ∧
        t - s ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  set t₀ : ℤ_[p] := ⟨t, ht⟩
  have hNS := fun u => not_isSquare_sq_sub_four_of_toZModPow (p := p) (u := u) k
  have hmem := fun {s : ℚ_[p]} => mem_reducedTraceSet_of_not_isSquare ha hb hp (s := s)
  -- `t - s` is the image of `t₀ - u`
  have htu : ∀ u : ℤ_[p], t - (u : ℚ_[p]) = ((t₀ - u : ℤ_[p]) : ℚ_[p]) := fun u => by
    rw [PadicInt.coe_sub]
  rcases hcert (PadicInt.toZModPow k t₀) with ⟨σ, hσ, hσ'⟩ | hc | hc
  · refine ⟨((σ.val : ℤ_[p]) : ℚ_[p]), fun s hs => ?_⟩
    obtain ⟨u, rfl, hu⟩ := exists_eq_toZModPow_eq (σ.val : ℤ_[p]) hr hs
    rw [map_natCast, ZMod.natCast_zmod_val] at hu
    refine ⟨hmem (hNS u (by rw [hu]; exact hσ)), ?_⟩
    rw [htu]
    exact hmem (hNS _ (by rw [map_sub, hu]; exact hσ'))
  · refine ⟨2 + (p : ℚ_[p]) ^ k, fun s hs => ⟨hmem (h2 s hs), ?_⟩⟩
    have hs' : ‖s - ((2 + (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p])‖ < 16⁻¹ := by
      push_cast
      exact hs
    obtain ⟨u, rfl, hu⟩ := exists_eq_toZModPow_eq _ hr hs'
    rw [toZModPow_two_add_pow] at hu
    rw [htu]
    exact hmem (hNS _ (by rw [map_sub, hu]; exact hc))
  · refine ⟨-(2 + (p : ℚ_[p]) ^ k), fun s hs => ⟨?_, ?_⟩⟩
    · have hs' : ‖-s - (2 + (p : ℚ_[p]) ^ k)‖ < 16⁻¹ := by
        rw [← norm_neg]
        convert hs using 2
        ring
      have := h2 (-s) hs'
      rw [neg_sq] at this
      exact hmem this
    · have hs' : ‖s - ((-(2 + (p : ℤ_[p]) ^ k) : ℤ_[p]) : ℚ_[p])‖ < 16⁻¹ := by
        push_cast
        exact hs
      obtain ⟨u, rfl, hu⟩ := exists_eq_toZModPow_eq _ hr hs'
      rw [map_neg, toZModPow_two_add_pow] at hu
      rw [htu]
      exact hmem (hNS _ (by rw [map_sub, hu, sub_neg_eq_add]; exact hc))

/-- Near $2 + p$, for an odd prime $p$: $\lVert s - 2 \rVert = p^{-1}$ and
$\lVert s + 2 \rVert = 1$, so $s^2 - 4$ has odd valuation. -/
private theorem not_isSquare_of_norm_sub_two_add_lt (hp2 : p ≠ 2) {s : ℚ_[p]}
    (hs : ‖s - (2 + (p : ℚ_[p]))‖ < (p : ℝ)⁻¹) : ¬IsSquare (s ^ 2 - 4) := by
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have h1 : ‖s - 2‖ = (p : ℝ)⁻¹ := by
    rw [show s - 2 = (s - (2 + p)) + p by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hpn]; exact hs.ne), hpn]
    exact max_eq_right hs.le
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
    have h := (Padic.norm_natCast_eq_one_iff (p := p) (n := 4)).2
      (Nat.Coprime.pow_right 2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp2))
    exact_mod_cast h
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h2 : ‖s + 2‖ = 1 := by
    rw [show s + 2 = (s - 2) + 4 by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1, h4]; exact hlt.ne), h1, h4]
    exact max_eq_right hlt.le
  apply not_isSquare_of_norm_eq_zpow (m := 1) odd_one
  rw [show s ^ 2 - 4 = (s - 2) * (s + 2) by ring, norm_mul, h1, h2, mul_one, zpow_neg_one]

/-- Near $10 = 2 + 2^3$ in $\mathbb{Q}_2$: $\lVert s - 2 \rVert = 2^{-3}$ and
$\lVert s + 2 \rVert = 2^{-2}$, so $s^2 - 4$ has valuation $5$. -/
private theorem not_isSquare_of_norm_sub_ten_lt {s : ℚ_[2]}
    (hs : ‖s - (2 + ((2 : ℕ) : ℚ_[2]) ^ 3)‖ < 8⁻¹) : ¬IsSquare (s ^ 2 - 4) := by
  have h2n : ‖((2 : ℕ) : ℚ_[2])‖ = 2⁻¹ := by
    rw [Padic.norm_p]
    norm_num
  have h8 : ‖((2 : ℕ) : ℚ_[2]) ^ 3‖ = 8⁻¹ := by
    rw [norm_pow, h2n]
    norm_num
  have h4 : ‖(4 : ℚ_[2])‖ = 4⁻¹ := by
    rw [show (4 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 by norm_num, norm_pow, h2n]
    norm_num
  have h1 : ‖s - 2‖ = 8⁻¹ := by
    rw [show s - 2 = (s - (2 + ((2 : ℕ) : ℚ_[2]) ^ 3)) + ((2 : ℕ) : ℚ_[2]) ^ 3 by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h8]; exact hs.ne), h8]
    exact max_eq_right hs.le
  have h3 : ‖s + 2‖ = 4⁻¹ := by
    rw [show s + 2 = (s - 2) + 4 by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1, h4]; norm_num), h1, h4]
    norm_num
  apply not_isSquare_of_norm_eq_zpow (m := 5) (by decide)
  rw [show s ^ 2 - 4 = (s - 2) * (s + 2) by ring, norm_mul, h1, h3]
  norm_num

/-- **$\mathbb{Z}_p \subseteq V_p + V_p$ with $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ open.** Let
$a, b \in \mathbb{Q}^\times$, let $p \in \Delta_{a,b}$ and let $t \in \mathbb{Z}_p$. Then there is
$s_0 \in \mathbb{Q}_p$ such that every $s \in \mathbb{Q}_p$ with $\lVert s - s_0 \rVert < 1/16$
satisfies $s \in S_{a,b}(\mathbb{Q}_p)$ and $t - s \in S_{a,b}(\mathbb{Q}_p)$. The radius $1/16$
serves every prime.

The proof follows the source's sets $V_p$:

* for $p > 11$, $\mathbb{F}_p = U_p + U_p$
  (`FiniteField.tracesOfIrreducibleQuadratics_nonempty_and_add_self`, Fact (d)) and
  $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p)$
  (`Rat.image_coe_preimage_toZMod_subset_reducedTraceSet`, Fact (b)), so $s_0$ is any lift of a
  $u \in U_p$ with $\operatorname{red}_p(t) - u \in U_p$;
* for $3 \le p \le 11$, the residues $\sigma$ with $\sigma^2 - 4$ a non-square in $\mathbb{F}_p$
  (these make up $U_p$) and the classes $\pm(2 + p) + p^2 \mathbb{Z}_p \subseteq (\pm 2 +
  p\mathbb{Z}_p) \setminus (\pm 2 + p^2 \mathbb{Z}_p)$, on which $s^2 - 4$ has valuation $1$,
  cover every residue of $t$, which `decide` checks;
* for $p = 2$, the odd $s$, with $s^2 - 4 \equiv 5 \pmod 8$, and the classes
  $\pm 10 + 16\mathbb{Z}_2$, on which $s^2 - 4$ has valuation $5$, do the same. The source uses
  $4 + 8\mathbb{Z}_2$ instead of $\pm 10 + 16\mathbb{Z}_2$, checked against its table of the
  sixteen pairs; the classes used here need only the valuation.

Every $s$ with $s^2 - 4$ not a square lies in $S_{a,b}(\mathbb{Q}_p)$
(`Rat.mem_reducedTraceSet_of_not_isSquare`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, pp. 6–7:
"For each $p \in \mathbb{P} \cup \{\infty\}$ define $V_p \subseteq \mathbb{Z}_p$ as follows:
$\varphi_2^{-1}(U_2) \cup (4 + 8\mathbb{Z}_2)$ for $p = 2$, $\varphi_p^{-1}(U_p) \cup [(\pm 2 +
p\mathbb{Z}_p) \setminus (\pm 2 + p^2 \mathbb{Z}_p)]$ for $3 \le p \le 11$, $\varphi_p^{-1}(U_p)$
for $11 < p \in \mathbb{P}$", "one always has $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ and, for
$p \neq \infty$, $V_p$ is open", and "Fact (d) and another elementary case-by-case-check for
$p \le 11$ shows that for any $p \in \mathbb{P} \cup \{\infty\}$ $\mathbb{Z}_p = V_p + V_p$." -/
theorem exists_forall_norm_sub_lt_mem_reducedTraceSet (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : ⟨p, Fact.out⟩ ∈ quaternionRamifiedPrimes a b) {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) :
    ∃ s₀ : ℚ_[p], ∀ s : ℚ_[p], ‖s - s₀‖ < 16⁻¹ →
      s ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) ∧
        t - s ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  have hpr : p.Prime := Fact.out
  by_cases h11 : 11 < p
  · -- `p > 11`: Fact (d)
    have hU := (FiniteField.tracesOfIrreducibleQuadratics_nonempty_and_add_self
      (K := ZMod p)).2 (by rw [ZMod.card]; exact h11)
    set t₀ : ℤ_[p] := ⟨t, ht⟩
    obtain ⟨u, hu, v, hv, huv⟩ : PadicInt.toZMod t₀ ∈
        FiniteField.tracesOfIrreducibleQuadratics (ZMod p) +
          FiniteField.tracesOfIrreducibleQuadratics (ZMod p) := hU ▸ Set.mem_univ _
    refine ⟨((u.val : ℤ_[p]) : ℚ_[p]), fun s hs => ?_⟩
    have hs1 : ‖s‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (s - (u.val : ℤ_[p])) ((u.val : ℤ_[p]) : ℚ_[p])
      rw [sub_add_cancel] at this
      exact this.trans (max_le (by linarith) (PadicInt.norm_le_one _))
    obtain ⟨w, rfl⟩ : ∃ w : ℤ_[p], (w : ℚ_[p]) = s :=
      ⟨⟨s, (PadicInt.mem_subring_iff p).2 hs1⟩, rfl⟩
    have hw : PadicInt.toZMod w = u := by
      have hk : w - (u.val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
          PadicInt.norm_def, PadicInt.coe_sub]
        exact hs.trans (by norm_num)
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hk
      exact hk
    have hsub := image_coe_preimage_toZMod_subset_reducedTraceSet ha hb hp
    have huv' : u + v = PadicInt.toZMod t₀ := huv
    refine ⟨hsub ⟨w, show PadicInt.toZMod w ∈ _ by rw [hw]; exact hu, rfl⟩, ?_⟩
    have hv' : PadicInt.toZMod (t₀ - w) ∈ FiniteField.tracesOfIrreducibleQuadratics (ZMod p) := by
      rw [map_sub, hw, ← huv', add_sub_cancel_left]
      exact hv
    exact hsub ⟨t₀ - w, hv', by rw [PadicInt.coe_sub]⟩
  · by_cases h2 : p = 2
    · subst h2
      refine exists_of_certificate ha hb hp 3 (by norm_num) (fun s hs => ?_) (by decide) ht
      exact not_isSquare_of_norm_sub_ten_lt (hs.trans (by norm_num))
    · have hr : (16 : ℝ)⁻¹ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
        rw [Nat.cast_one, zpow_neg_one]
        exact inv_anti₀ (by exact_mod_cast hpr.pos) (by exact_mod_cast (by omega : p ≤ 16))
      refine exists_of_certificate ha hb hp 1 hr (fun s hs => ?_) ?_ ht
      · rw [pow_one] at hs
        refine not_isSquare_of_norm_sub_two_add_lt h2 (hs.trans_le ?_)
        rwa [Nat.cast_one, zpow_neg_one] at hr
      · have hp' : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
          interval_cases p <;> first | omega | exact absurd hpr (by decide)
        rcases hp' with rfl | rfl | rfl | rfl <;> decide

end Local

/-- The rationals are dense in $\mathbb{R} \times \prod_{p \in \Delta} \mathbb{Q}_p$ for a finite
set $\Delta$ of primes (`Rat.Place.exists_forall_norm_sub_lt`), in the form used below. -/
private theorem exists_rat_forall_norm_sub_lt {Δ : Set Nat.Primes} (hΔ : Δ.Finite)
    (x : ∀ q : Nat.Primes, letI : Fact q.1.Prime := ⟨q.2⟩; ℚ_[q.1]) (y : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℚ, |(r : ℝ) - y| < ε ∧
      ∀ q ∈ Δ, letI : Fact q.1.Prime := ⟨q.2⟩; ‖(r : ℚ_[q.1]) - x q‖ < ε := by
  classical
  let S : Finset Place := insert Place.infinite (hΔ.toFinset.image Place.finite)
  let X : (v : Place) → Place.CompletedField v := fun v => match v with
    | .infinite => y
    | .finite q => x q
  obtain ⟨r, hr⟩ := Place.exists_forall_norm_sub_lt S (fun v => X v.1) hε
  refine ⟨r, ?_, fun q hq => ?_⟩
  · exact hr ⟨.infinite, Finset.mem_insert_self _ _⟩
  · exact hr ⟨.finite q, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hΔ.mem_toFinset.2 hq))⟩

/-- **$\bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)} \subseteq T_{a,b}$.** Let
$a, b \in \mathbb{Q}^\times$ and let $t \in \mathbb{Q}$ satisfy $|t|_p \le 1$ for every prime
$p \in \Delta_{a,b}$, and $t \in [-4, 4]$ when $a < 0$ and $b < 0$. Then
$t \in S_{a,b} + S_{a,b}$.

The proof: $t = \pm 4$ is $\pm 2 \pm 2$. Otherwise choose, for every prime $p \in \Delta_{a,b}$,
the centre $s_p$ of `Rat.exists_forall_norm_sub_lt_mem_reducedTraceSet`, and $s_\infty = t/2$;
approximate them by one $s \in \mathbb{Q}$ (weak approximation). Then $s$ and $t - s$ lie in
$S_{a,b}(\mathbb{Q}_p)$ for every prime $p \in \Delta_{a,b}$ and, when $a, b < 0$, in
$[-2, 2]$; by Fact (e) (`Rat.mem_reducedTraceSet_iff`) they lie in $S_{a,b}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 7: "Now
pick $t \in \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$. For each $p \in \Delta_{a,b}$, there is
some $s_p \in \mathbb{Z}_p$ such that $s_p, t - s_p \in V_p$. If $t = \pm 4$ then, clearly,
$t = \pm 2 \pm 2 \in S_{a,b} + S_{a,b} = T_{a,b}$. If $t \neq \pm 4$ and $\infty \in \Delta_{a,b}$
we can choose $s_\infty \in \mathbb{Z}_\infty = [-4, 4] \subseteq \mathbb{R}$ such that
$s_\infty, t - s_\infty \in \,]-2, 2[$. Now approximate the finitely many $s_p \in \mathbb{Z}_p$
($p \in \Delta_{a,b}$) by a single $s \in \mathbb{Q}$", and "This guarantees that for all
$p \in \Delta_{a,b}$ $s, t - s \in V_p \subseteq S_{a,b}(\mathbb{Q}_p)$, and hence, by Fact (e),
that $s, t - s \in S_{a,b} = S_{a,b}(\mathbb{Q})$." -/
theorem subset_reducedTraceSet_add_reducedTraceSet (ha : a ≠ 0) (hb : b ≠ 0) :
    integralAtPrimes (quaternionRamifiedPrimes a b) ∩ {t | a < 0 ∧ b < 0 → t ∈ Set.Icc (-4) 4} ⊆
      reducedTraceSet ℚ a b + reducedTraceSet ℚ a b := by
  rintro t ⟨hint, hinf⟩
  by_cases h4 : a < 0 ∧ b < 0 ∧ (t = 4 ∨ t = -4)
  · obtain ⟨-, -, rfl | rfl⟩ := h4
    · exact ⟨2, two_mem_reducedTraceSet a b, 2, two_mem_reducedTraceSet a b, by norm_num⟩
    · exact ⟨-2, neg_two_mem_reducedTraceSet a b, -2, neg_two_mem_reducedTraceSet a b,
        by norm_num⟩
  -- the radius
  obtain ⟨ε, hε, hε16, hεinf⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 16⁻¹ ∧
      (a < 0 ∧ b < 0 → ε ≤ 2 - |(t : ℝ)| / 2) := by
    by_cases hab : a < 0 ∧ b < 0
    · obtain ⟨h1, h2⟩ := hinf hab
      have h1' : (-4 : ℝ) < t := by
        have : t ≠ -4 := fun h => h4 ⟨hab.1, hab.2, Or.inr h⟩
        exact_mod_cast lt_of_le_of_ne h1 (Ne.symm this)
      have h2' : (t : ℝ) < 4 := by
        have : t ≠ 4 := fun h => h4 ⟨hab.1, hab.2, Or.inl h⟩
        exact_mod_cast lt_of_le_of_ne h2 this
      have habs : |(t : ℝ)| < 4 := abs_lt.2 ⟨h1', h2'⟩
      exact ⟨min 16⁻¹ (2 - |(t : ℝ)| / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
        fun _ => min_le_right _ _⟩
    · exact ⟨16⁻¹, by norm_num, le_rfl, fun h => absurd h hab⟩
  -- the local centres
  have hloc : ∀ q : Nat.Primes, letI : Fact q.1.Prime := ⟨q.2⟩; q ∈ quaternionRamifiedPrimes a b →
      ∃ s₀ : ℚ_[q.1], ∀ s : ℚ_[q.1], ‖s - s₀‖ < 16⁻¹ →
        s ∈ reducedTraceSet ℚ_[q.1] (a : ℚ_[q.1]) (b : ℚ_[q.1]) ∧
          (t : ℚ_[q.1]) - s ∈ reducedTraceSet ℚ_[q.1] (a : ℚ_[q.1]) (b : ℚ_[q.1]) := by
    intro q
    have : Fact q.1.Prime := ⟨q.2⟩
    intro hq
    refine exists_forall_norm_sub_lt_mem_reducedTraceSet ha hb hq ?_
    rw [Padic.eq_padicNorm]
    exact_mod_cast hint q hq
  classical
  let x : ∀ q : Nat.Primes, letI : Fact q.1.Prime := ⟨q.2⟩; ℚ_[q.1] := fun q =>
    letI : Fact q.1.Prime := ⟨q.2⟩
    if hq : q ∈ quaternionRamifiedPrimes a b then (hloc q hq).choose else 0
  obtain ⟨r, hrinf, hrfin⟩ :=
    exists_rat_forall_norm_sub_lt (quaternionRamifiedPrimes_finite ha hb) x ((t : ℝ) / 2) hε
  -- `r` and `t - r` lie in every local trace set
  have hfin : ∀ (p : ℕ) [Fact p.Prime], ⟨p, Fact.out⟩ ∈ quaternionRamifiedPrimes a b →
      (r : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) ∧
        ((t - r : ℚ) : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
    intro p _ hp
    have hx : x ⟨p, Fact.out⟩ = (hloc ⟨p, Fact.out⟩ hp).choose := by
      simp only [x, hp, ↓reduceDIte]
    have h := (hloc ⟨p, Fact.out⟩ hp).choose_spec (r : ℚ_[p])
      (by rw [← hx]; exact (hrfin _ hp).trans_le hε16)
    rw [Rat.cast_sub]
    exact h
  -- and in `[-2, 2]` when `a, b < 0`
  have hinf' : a < 0 ∧ b < 0 → r ∈ Set.Icc (-2) 2 ∧ t - r ∈ Set.Icc (-2) 2 := by
    intro hab
    have h := (abs_lt.1 hrinf)
    have h' := hεinf hab
    have h1 := neg_abs_le (t : ℝ)
    have h2 := le_abs_self (t : ℝ)
    have e1 : (-2 : ℝ) ≤ r := by linarith
    have e2 : (r : ℝ) ≤ 2 := by linarith
    have e3 : (-2 : ℝ) ≤ t - r := by linarith
    have e4 : (t : ℝ) - r ≤ 2 := by linarith
    exact ⟨⟨by exact_mod_cast e1, by exact_mod_cast e2⟩,
      ⟨by exact_mod_cast e3, by exact_mod_cast e4⟩⟩
  refine ⟨r, ?_, t - r, ?_, by ring⟩
  · exact (mem_reducedTraceSet_iff ha hb r).2
      ⟨fun hab => (hinf' hab).1, fun p _ hp => (hfin p hp).1⟩
  · exact (mem_reducedTraceSet_iff ha hb (t - r)).2
      ⟨fun hab => (hinf' hab).2, fun p _ hp => (hfin p hp).2⟩

/-- **Koenigsmann's Proposition 6.** For $a, b \in \mathbb{Q}^\times$,
$$T_{a,b} = S_{a,b} + S_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)},$$
where $\mathbb{Z}_{(\infty)} = [-4, 4] \cap \mathbb{Q}$ and the empty intersection is $\mathbb{Q}$.

The intersection is stated as `Rat.integralAtPrimes` of the primes of $\Delta_{a,b}$
(`Rat.quaternionRamifiedPrimes a b`), intersected with $[-4, 4]$ exactly when
$\infty \in \Delta_{a,b}$, that is, when $a < 0$ and $b < 0$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`). `Rat.reducedTraceSet_add_reducedTraceSet_eq_iInter`
is the same statement as an intersection over `Rat.quaternionNonsplitPlaces a b`.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any
$a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where
$\mathbb{Z}_{(\infty)} := \{x \in \mathbb{Q} \mid -4 \le x \le 4\}$", with the convention, p. 5:
"Given an empty collection of subsets of $\mathbb{Q}$, the intersection is $\mathbb{Q}$." Here
$T_{a,b} := S_{a,b} + S_{a,b}$ (Definition 4, p. 4). -/
theorem reducedTraceSet_add_reducedTraceSet (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSet ℚ a b + reducedTraceSet ℚ a b =
      integralAtPrimes (quaternionRamifiedPrimes a b) ∩ {t | a < 0 ∧ b < 0 → t ∈ Set.Icc (-4) 4} :=
  (reducedTraceSet_add_reducedTraceSet_subset ha hb).antisymm
    (subset_reducedTraceSet_add_reducedTraceSet ha hb)

/-- **Koenigsmann's sets $\mathbb{Z}_{(v)}$.** For a place $v$ of $\mathbb{Q}$, modelled as
`WithTop Nat.Primes` with `⊤` the infinite place as in `Rat.quaternionNonsplitPlaces`: for a prime
$p$, the local ring $\mathbb{Z}_{(p)}$ of the rationals $t$ with $|t|_p \le 1$; for $\infty$, the
interval $[-4, 4] \cap \mathbb{Q}$, which is not a ring.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "where
$\mathbb{Z}_{(\infty)} := \{x \in \mathbb{Q} \mid -4 \le x \le 4\}$". -/
def koenigsmannIntegralAtPlace (v : WithTop Nat.Primes) : Set ℚ :=
  WithTop.recTopCoe (Set.Icc (-4) 4) (fun q => {t : ℚ | padicNorm (q : ℕ) t ≤ 1}) v

-- At the infinite place, Koenigsmann's set is the interval `[-4, 4]`.
@[simp]
theorem koenigsmannIntegralAtPlace_top : koenigsmannIntegralAtPlace ⊤ = Set.Icc (-4) 4 := rfl

-- At a prime `q`, Koenigsmann's set is `ℤ_(q)`, the rationals of `q`-adic norm at most one.
@[simp]
theorem koenigsmannIntegralAtPlace_coe (q : Nat.Primes) :
    koenigsmannIntegralAtPlace (q : WithTop Nat.Primes) = {t : ℚ | padicNorm (q : ℕ) t ≤ 1} :=
  rfl

/-- **Koenigsmann's Proposition 6, over the places of $\Delta_{a,b}$.** For
$a, b \in \mathbb{Q}^\times$,
$S_{a,b} + S_{a,b} = \bigcap_{v \in \Delta_{a,b}} \mathbb{Z}_{(v)}$, with
$\Delta_{a,b}$ = `Rat.quaternionNonsplitPlaces a b` and
$\mathbb{Z}_{(v)}$ = `Rat.koenigsmannIntegralAtPlace v`; the intersection over the empty set is
$\mathbb{Q}$ (`Set.iInter` over an empty index).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any
$a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where
$\mathbb{Z}_{(\infty)} := \{x \in \mathbb{Q} \mid -4 \le x \le 4\}$." -/
theorem reducedTraceSet_add_reducedTraceSet_eq_iInter (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedTraceSet ℚ a b + reducedTraceSet ℚ a b =
      ⋂ v ∈ quaternionNonsplitPlaces a b, koenigsmannIntegralAtPlace v := by
  rw [reducedTraceSet_add_reducedTraceSet ha hb]
  ext t
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hint, hinf⟩ v hv
    induction v using WithTop.recTopCoe with
    | top => exact hinf ((top_mem_quaternionNonsplitPlaces_iff ha hb).1 hv)
    | coe q => exact hint q ((coe_mem_quaternionNonsplitPlaces_iff a b q).1 hv)
  · intro h
    refine ⟨fun q hq => h q ((coe_mem_quaternionNonsplitPlaces_iff a b q).2 hq), fun hab => ?_⟩
    exact h ⊤ ((top_mem_quaternionNonsplitPlaces_iff ha hb).2 hab)

end Rat
