/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddPrimeFromReciprocity
public import MathlibExt.Algebra.Quaternion.RamifiedPrimes
public import MathlibExt.NumberTheory.Rat.IntegralAtPrimes

/-!
# Hilbert symbols of Koenigsmann's pairs $(p, q)$

Steps of the proof of Proposition 16(a) of J. Koenigsmann, "Defining $\mathbb{Z}$ in
$\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93. There, for $(p, q) \in \Psi$, the set
$\mathbb{P}(p, q) = \Delta_{-2p,q} \cap \Delta_{2p,q}$ is shown to be nonempty. The set $\Psi$ of
Corollary 15 is not yet formalized, so the membership $(p, q) \in \Psi$ is replaced by the explicit
consequences the proof uses:

* $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$ give $(2p, q)_2 = -1$ and
  $(-2p, q)_2 = 1$ (`Rat.padicHilbertSymbol_two_two_mul_eq_neg_one`,
  `Rat.padicHilbertSymbol_two_neg_two_mul_eq_one`);
* at an odd prime $\ell \equiv 1, 3 \pmod 8$ with $\ell \equiv 1 \pmod 8$ or $v_\ell(q)$ even,
  $(-1, q)_\ell = 1$ (`Rat.padicHilbertSymbol_neg_one_eq_one`);
* the conditions on $p$ and $q$ from $\Phi_1 \times \Phi_3$ and $p \in 2(\mathbb{Q}^\times)^2
  (1 + J(R^{[3]}_q))$ force an odd prime $\ell$ with $(2p, q)_\ell = -1$ to satisfy
  $\ell \equiv 1, 3 \pmod 8$ and $\ell \notin \mathbb{P}^{[3]}(q)$
  (`Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one`);
* together with Hilbert reciprocity this gives an odd prime in
  $\Delta_{-2p,q} \cap \Delta_{2p,q}$ (`Rat.exists_odd_prime_mem_quaternionRamifiedPrimes_inter`).

Throughout, $p$ and $q$ are nonzero rationals (elements of `ℚˣ`), and the symbols are those of
their images in $\mathbb{Q}_\ell$, as units.
-/

set_option autoImplicit false

@[expose] public section

namespace Rat

/-- A rational with $|t|_\ell = 1$ is, in $\mathbb{Q}_\ell$, a unit of $\mathbb{Z}_\ell$. -/
private theorem exists_padicInt_unit_of_padicNorm_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {t : ℚ}
    (ht : padicNorm ℓ t = 1) : ∃ u : ℤ_[ℓ]ˣ, ((u : ℤ_[ℓ]) : ℚ_[ℓ]) = t := by
  have ht' : ‖(t : ℚ_[ℓ])‖ = 1 := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast ht
  set z : ℤ_[ℓ] := ⟨(t : ℚ_[ℓ]), (PadicInt.mem_subring_iff ℓ).2 ht'.le⟩
  have hz : IsUnit z := PadicInt.isUnit_iff.2 ht'
  exact ⟨hz.unit, rfl⟩

/-- For $|z|_\ell < 1$ and $|c|_\ell = 1$, $|z + c|_\ell = 1$. -/
private theorem padicNorm_add_of_lt_of_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {z c : ℚ}
    (hz : padicNorm ℓ z < 1) (hc : padicNorm ℓ c = 1) : padicNorm ℓ (z + c) = 1 := by
  rw [padicNorm.add_eq_max_of_ne (by rw [hc]; exact hz.ne), hc]
  exact max_eq_right hz.le

/-- A rational $t$ with $|t - c|_2 \le 1/8$ for an odd integer $c$ is a unit of $\mathbb{Z}_2$ whose
residue modulo $8$ is $c$. -/
private theorem exists_unit_two_of_padicNorm_sub_le {t : ℚ} {c : ℤ} (hc : Odd c)
    (ht : padicNorm 2 (t - c) ≤ 1 / 8) :
    ∃ u : ℤ_[2]ˣ, ((u : ℤ_[2]) : ℚ_[2]) = t ∧ PadicInt.toZModPow 3 (u : ℤ_[2]) = c := by
  have hc1 : padicNorm 2 (c : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]
    exact fun h => by
      obtain ⟨k, hk⟩ := hc
      omega
  have h1 : padicNorm 2 t = 1 := by
    have := padicNorm_add_of_lt_of_eq_one (ℓ := 2) (lt_of_le_of_lt ht (by norm_num)) hc1
    rwa [sub_add_cancel] at this
  obtain ⟨u, hu⟩ := exists_padicInt_unit_of_padicNorm_eq_one h1
  refine ⟨u, hu, ?_⟩
  have hnorm : ‖(u : ℤ_[2]) - (c : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, hu, PadicInt.coe_intCast, ← Rat.cast_intCast,
      ← Rat.cast_sub, Padic.eq_padicNorm]
    have : ((padicNorm 2 (t - c) : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by exact_mod_cast ht
    refine this.trans (le_of_eq ?_)
    norm_num
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow _ 3).1 (by exact_mod_cast hnorm)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_intCast] at hmem
  exact hmem

/-- The Legendre symbol of the representative of a residue is the quadratic character of the
residue. -/
private theorem legendreSym_val {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) :
    legendreSym ℓ (x.val : ℤ) = quadraticChar (ZMod ℓ) x := by
  rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An even power of the Legendre symbol of the residue of a unit of $\mathbb{Z}_\ell$ is $1$. -/
private theorem legendreSym_toZMod_pow_even {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) {n : ℕ}
    (hn : Even n) : legendreSym ℓ (PadicInt.toZMod (u : ℤ_[ℓ])).val ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hu0 : ((((PadicInt.toZMod (u : ℤ_[ℓ])).val : ℕ) : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (RingHom.isUnit_map _ u.isUnit).ne_zero
  rw [← two_mul, pow_mul, legendreSym.sq_one ℓ hu0, one_pow]

/-- A nonzero rational is, in $\mathbb{Q}_\ell$, $\ell^{v_\ell(t)}$ times a unit of
$\mathbb{Z}_\ell$. -/
private theorem exists_eq_zpow_mul_unit {ℓ : ℕ} [Fact ℓ.Prime] (t : ℚˣ) :
    ∃ v : ℤ_[ℓ]ˣ, ((Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom t : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) =
      (ℓ : ℚ_[ℓ]) ^ padicValRat ℓ (t : ℚ) * ((v : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have hpow0 : (ℓ : ℚ) ^ padicValRat ℓ (t : ℚ) ≠ 0 := zpow_ne_zero _ hℓ0
  set r : ℚ := (t : ℚ) / (ℓ : ℚ) ^ padicValRat ℓ (t : ℚ) with hr
  have hr0 : r ≠ 0 := div_ne_zero t.ne_zero hpow0
  have hvr : padicValRat ℓ r = 0 := by
    rw [hr, padicValRat.div t.ne_zero hpow0, padicValRat.zpow, padicValRat.self
      (Fact.out : ℓ.Prime).one_lt, mul_one, sub_self]
  have hr1 : padicNorm ℓ r = 1 := by
    simp [padicNorm.eq_zpow_of_ne_zero hr0, hvr]
  obtain ⟨v, hv⟩ := exists_padicInt_unit_of_padicNorm_eq_one hr1
  refine ⟨v, ?_⟩
  change ((t : ℚ) : ℚ_[ℓ]) = _
  have hℓ0' : (ℓ : ℚ_[ℓ]) ^ padicValRat ℓ (t : ℚ) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hℓ0)
  rw [hv, hr, Rat.cast_div, Rat.cast_zpow, Rat.cast_natCast]
  field_simp

/-- $v_\ell(2) = 0$ for an odd prime $\ell$. -/
private theorem padicValRat_two {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    padicValRat ℓ (2 : ℚ) = 0 := by
  have hnd : ¬ℓ ∣ 2 := fun hd =>
    hℓ2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 hd)
  have h1 : padicNorm ℓ (2 : ℚ) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := ℓ) 2).2 hnd
    simpa using this
  rw [padicNorm.eq_zpow_of_ne_zero two_ne_zero] at h1
  have hℓ1 : (1 : ℚ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have := zpow_right_injective₀ (zero_lt_one.trans hℓ1) hℓ1.ne' (h1.trans (zpow_zero _).symm)
  omega

/-- **The dyadic symbols of Koenigsmann's pair: $(2p, q)_2 = -1$.** Let $p, q$ be nonzero
rationals with $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, stated as
$|p - 1|_2 \le 1/8$ and $|q - 3|_2 \le 1/8$. Then the $2$-adic Hilbert symbol of the images of
$2p$ and $q$ in $\mathbb{Q}_2$ is $(2p, q)_2 = -1$.

The proof: $p$ and $q$ are units of $\mathbb{Z}_2$ with residues $1$ and $3$ modulo $8$, so
$\varepsilon(p) = 0$ and $\omega(q) = 1$; with $\alpha = 1$ and $\beta = 0$ the formula
`padicHilbertSymbol.eq_formula_two` gives $(2p, q)_2 = (-1)^{0 + 1} = -1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
<https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2,
p. 14, proof of Proposition 16(a): "Since $p \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$ and
$q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, we have, by Observation 5, $(2p, q)_2 = -1$." -/
theorem padicHilbertSymbol_two_two_mul_eq_neg_one {p q : ℚˣ}
    (hp : padicNorm 2 ((p : ℚ) - 1) ≤ 1 / 8) (hq : padicNorm 2 ((q : ℚ) - 3) ≤ 1 / 8) :
    padicHilbertSymbol 2 (Units.map (Rat.castHom ℚ_[2]).toMonoidHom (Units.mk0 2 two_ne_zero * p))
      (Units.map (Rat.castHom ℚ_[2]).toMonoidHom q) = -1 := by
  obtain ⟨u, hu, hu8⟩ := exists_unit_two_of_padicNorm_sub_le (c := 1) odd_one (by simpa using hp)
  obtain ⟨v, hv, hv8⟩ := exists_unit_two_of_padicNorm_sub_le (c := 3) (by decide)
    (by simpa using hq)
  rw [padicHilbertSymbol.eq_formula_two _ _ 1 0 u v (by simp [hu]) (by simp [hv])]
  rw [hu8, hv8]
  decide

/-- **The dyadic symbols of Koenigsmann's pair: $(-2p, q)_2 = 1$.** Let $p, q$ be nonzero
rationals with $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, stated as
$|p - 1|_2 \le 1/8$ and $|q - 3|_2 \le 1/8$. Then the $2$-adic Hilbert symbol of the images of
$-2p$ and $q$ in $\mathbb{Q}_2$ is $(-2p, q)_2 = 1$.

The proof: $-p$ and $q$ are units of $\mathbb{Z}_2$ with residues $7$ and $3$ modulo $8$, so
$\varepsilon(-p) = \varepsilon(q) = 1$ and $\omega(q) = 1$; with $\alpha = 1$ and $\beta = 0$ the
formula `padicHilbertSymbol.eq_formula_two` gives $(-2p, q)_2 = (-1)^{1 + 1} = 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, pp. 14–15, proof of Proposition 16(a), where
$(2p, q)_2 = -1$ is read off Observation 5 (p. 4) for $p \equiv 1$, $q \equiv 3
\pmod{8\mathbb{Z}_{(2)}}$; the companion value $(-2p, q)_2 = 1$, meaning
$2 \notin \Delta_{-2p,q}$, is the same computation with Serre's formula (J.-P. Serre,
*A Course in Arithmetic*, Chapter III, §1.2, Theorem 1, p. 20, the case $p = 2$). -/
theorem padicHilbertSymbol_two_neg_two_mul_eq_one {p q : ℚˣ}
    (hp : padicNorm 2 ((p : ℚ) - 1) ≤ 1 / 8) (hq : padicNorm 2 ((q : ℚ) - 3) ≤ 1 / 8) :
    padicHilbertSymbol 2
      (Units.map (Rat.castHom ℚ_[2]).toMonoidHom (Units.mk0 (-2) (by norm_num) * p))
      (Units.map (Rat.castHom ℚ_[2]).toMonoidHom q) = 1 := by
  obtain ⟨u, hu, hu8⟩ := exists_unit_two_of_padicNorm_sub_le (c := 1) odd_one (by simpa using hp)
  obtain ⟨v, hv, hv8⟩ := exists_unit_two_of_padicNorm_sub_le (c := 3) (by decide)
    (by simpa using hq)
  rw [padicHilbertSymbol.eq_formula_two _ _ 1 0 (-u) v (by simp [hu]) (by simp [hv])]
  rw [Units.val_neg, map_neg, hu8, hv8]
  decide

/-- **$(-1, q)_\ell = 1$ at primes $\ell \equiv 1, 3 \pmod 8$ outside $\mathbb{P}^{[3]}(q)$.** Let
$q$ be a nonzero rational and $\ell$ a prime with $\ell \equiv 1$ or $3 \pmod 8$. If
$\ell \equiv 1 \pmod 8$ or $v_\ell(q)$ is even, the $\ell$-adic Hilbert symbol of the images of
$-1$ and $q$ in $\mathbb{Q}_\ell$ is $(-1, q)_\ell = 1$.

That $\ell$ is odd follows from $\ell \equiv 1, 3 \pmod 8$, so it is not a hypothesis.

The proof: with $q = \ell^\beta v$, $\beta = v_\ell(q)$, the formula
`padicHilbertSymbol.eq_formula_of_ne_two` gives $(-1, q)_\ell = \left(\frac{-1}{\ell}\right)^\beta$,
and $\left(\frac{-1}{\ell}\right) = 1$ for $\ell \equiv 1 \pmod 4$ (`legendreSym.at_neg_one`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, pp. 14–15, proof of Proposition 16(a): "this
implies that $l \in \{1, 3\} + 8\mathbb{Z}_{(2)}$ and $l \notin \mathbb{P}^{[3]}(q)$. These two
conditions imply $(-1, q)_l = 1$." Here $l \notin \mathbb{P}^{[3]}(q)$ for such $l$ means
$l \equiv 1 \pmod 8$ or $v_l(q)$ even. -/
theorem padicHilbertSymbol_neg_one_eq_one {ℓ : ℕ} [Fact ℓ.Prime] (q : ℚˣ)
    (hℓ : ℓ % 8 = 1 ∨ ℓ % 8 = 3) (h : ℓ % 8 = 1 ∨ Even (padicValRat ℓ (q : ℚ))) :
    padicHilbertSymbol ℓ (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (-1))
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q) = 1 := by
  have hℓ2 : ℓ ≠ 2 := by omega
  obtain ⟨v, hv⟩ := exists_eq_zpow_mul_unit (ℓ := ℓ) q
  rw [padicHilbertSymbol.eq_formula_of_ne_two hℓ2 _ _ 0 _ (-1) v (by simp) hv]
  simp only [zero_mul, Int.natAbs_zero, pow_zero, one_mul, mul_one, Units.val_neg,
    Units.val_one, map_neg, map_one]
  rw [legendreSym_val, ← legendreSym_val]
  have hneg : legendreSym ℓ (((-1 : ZMod ℓ).val : ℕ) : ℤ) = legendreSym ℓ (-1) := by
    rw [legendreSym_val, legendreSym, Int.cast_neg, Int.cast_one]
  rw [hneg, legendreSym.at_neg_one hℓ2]
  rcases h with h1 | he
  · rw [ZMod.χ₄_nat_one_mod_four (by omega), one_pow]
  · rcases hℓ with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four (by omega), one_pow]
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      exact (Int.natAbs_even.2 he).neg_one_pow

/-- A unit of $\mathbb{Z}_\ell$ within distance $< 1$ of $1$ has residue $1$. -/
private theorem toZMod_eq_one_of_norm_sub_lt {ℓ : ℕ} [Fact ℓ.Prime] {w : ℤ_[ℓ]}
    (hw : ‖w - 1‖ < 1) : PadicInt.toZMod w = 1 := by
  have hmem : w - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact hw
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  exact hmem

/-- **The odd primes where $(2p, q)_\ell = -1$, in explicit form.** Let $p, q$ be nonzero
rationals such that every prime $r$ with $v_r(p)$ odd satisfies $r \equiv 1 \pmod 8$, every prime
$r$ with $v_r(q)$ odd satisfies $r \equiv 1$ or $3 \pmod 8$, and
$p = 2 x^2 (1 + j)$ with $x \in \mathbb{Q}$ and
$j \in \bigcap_{r \in \mathbb{P}^{[3]}(q)} r\,\mathbb{Z}_{(r)}$ (`Rat.idealAtPrimes`), where
$\mathbb{P}^{[3]}(q)$ is the set of primes $r \equiv 3 \pmod 8$ with $v_r(q)$ odd. If $\ell$ is an
odd prime with $(2p, q)_\ell = -1$, then $\ell \equiv 1$ or $3 \pmod 8$, and it is not the case
that $v_\ell(q)$ is odd and $\ell \equiv 3 \pmod 8$.

These hypotheses are the consequences of $(p, q) \in \Psi$ used in the source; the set $\Psi$ of
Corollary 15 is not yet formalized. That $x \ne 0$ follows from $p \ne 0$, so it is not a
hypothesis.

The proof: if $\ell \equiv 3 \pmod 8$ and $v_\ell(q)$ is odd, then $|j|_\ell < 1$ and
$2p = (2x)^2 (1 + j)$ with $1 + j \equiv 1 \pmod \ell$ a unit, so
$(2p, q)_\ell = (1 + j, q)_\ell = 1$ by `padicHilbertSymbol.eq_formula_of_ne_two`. Otherwise, if
$v_\ell(p) = v_\ell(2p)$ and $v_\ell(q)$ were both even, the same formula would give
$(2p, q)_\ell = 1$; so one of them is odd, and the hypotheses give $\ell \equiv 1$ or $3 \pmod 8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 13, Corollary 15:
"$\Phi_k := \{p \in \mathbb{Q}^{>0} \mid p \equiv k \pmod{8\mathbb{Z}_{(2)}}$ and
$\mathbb{P}(p) \subseteq \mathbb{P}^{[1]} \cup \mathbb{P}^{[k]}\}$,
$\Psi := \{(p, q) \in \Phi_1 \times \Phi_3 \mid p \in 2 \cdot (\mathbb{Q}^\times)^2 \cdot
(1 + J(R^{[3]}_q))\}$", with $\mathbb{P}(p) := \{l \in \mathbb{P} \mid v_l(p)$ is odd$\}$ and
$\mathbb{P}^{[k]}(p) := \mathbb{P}(p) \cap \mathbb{P}^{[k]}$,
$\mathbb{P}^{[k]} := \{l \in \mathbb{P} \mid l \equiv k \bmod 8\}$ (Definition 9, p. 9), and
$J(R^{[3]}_q) = \bigcap_{l \in \mathbb{P}^{[3]}(q)} l\,\mathbb{Z}_{(l)}$ for
$q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$ (proof of Corollary 15(b), p. 14); and pp. 14–15, proof of
Proposition 16(a): "there must also be an odd
prime $l$ such that $(2p, q)_l = -1$. By definition of $\Psi$ and, again, by Observation 5, this
implies that $l \in \{1, 3\} + 8\mathbb{Z}_{(2)}$ and $l \notin \mathbb{P}^{[3]}(q)$." -/
theorem mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one {p q : ℚˣ}
    (hp : ∀ r : ℕ, r.Prime → Odd (padicValRat r (p : ℚ)) → r % 8 = 1)
    (hq : ∀ r : ℕ, r.Prime → Odd (padicValRat r (q : ℚ)) → r % 8 = 1 ∨ r % 8 = 3)
    {x j : ℚ} (hpj : (p : ℚ) = 2 * x ^ 2 * (1 + j))
    (hj : j ∈ idealAtPrimes {r : Nat.Primes | Odd (padicValRat r (q : ℚ)) ∧ (r : ℕ) % 8 = 3})
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (h : padicHilbertSymbol ℓ
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p))
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q) = -1) :
    (ℓ % 8 = 1 ∨ ℓ % 8 = 3) ∧ ¬(Odd (padicValRat ℓ (q : ℚ)) ∧ ℓ % 8 = 3) := by
  obtain ⟨v, hv⟩ := exists_eq_zpow_mul_unit (ℓ := ℓ) q
  have hnot : ¬(Odd (padicValRat ℓ (q : ℚ)) ∧ ℓ % 8 = 3) := by
    rintro ⟨hodd, h3⟩
    have hjℓ : padicNorm ℓ j < 1 := hj ⟨ℓ, Fact.out⟩ ⟨hodd, h3⟩
    have h1j : padicNorm ℓ (1 + j) = 1 := by
      rw [add_comm]
      exact padicNorm_add_of_lt_of_eq_one hjℓ padicNorm.one
    have h1j0 : (1 + j : ℚ) ≠ 0 := by
      intro h0
      rw [h0, padicNorm.zero] at h1j
      exact zero_ne_one h1j
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact p.ne_zero (by rw [hpj]; ring)
    obtain ⟨w, hw⟩ := exists_padicInt_unit_of_padicNorm_eq_one h1j
    have hw1 : PadicInt.toZMod (w : ℤ_[ℓ]) = 1 := by
      apply toZMod_eq_one_of_norm_sub_lt
      have hj' : ((1 + j : ℚ) : ℚ_[ℓ]) - 1 = ((j : ℚ) : ℚ_[ℓ]) := by push_cast; ring
      rw [PadicInt.norm_def, PadicInt.coe_sub, hw, PadicInt.coe_one, hj', Padic.eq_padicNorm]
      exact_mod_cast hjℓ
    have hsplit : Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p) =
        Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 (1 + j) h1j0) *
          (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom
            (Units.mk0 (2 * x) (mul_ne_zero two_ne_zero hx0))) ^ 2 := by
      rw [← map_pow, ← map_mul]
      congr 1
      ext
      simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val, hpj]
      ring
    have hsym : padicHilbertSymbol ℓ
        (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p))
        (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q) = 1 := by
      rw [hsplit]
      unfold padicHilbertSymbol
      rw [hilbertSymbol.mul_sq_left]
      change padicHilbertSymbol ℓ _ _ = 1
      rw [padicHilbertSymbol.eq_formula_of_ne_two hℓ2 _ _ 0 _ w v
        (by simpa using hw.symm) hv]
      simp only [zero_mul, Int.natAbs_zero, pow_zero, one_mul, mul_one, hw1]
      have h1 : legendreSym ℓ (((1 : ZMod ℓ).val : ℕ) : ℤ) = 1 := by
        rw [legendreSym_val, map_one]
      rw [h1, one_pow]
    rw [hsym] at h
    exact absurd h (by decide)
  refine ⟨?_, hnot⟩
  have hp2 : padicValRat ℓ ((Units.mk0 2 two_ne_zero * p : ℚˣ) : ℚ) = padicValRat ℓ (p : ℚ) := by
    rw [Units.val_mul, Units.val_mk0, padicValRat.mul two_ne_zero p.ne_zero,
      padicValRat_two hℓ2, zero_add]
  by_cases hpo : Odd (padicValRat ℓ (p : ℚ))
  · exact Or.inl (hp ℓ Fact.out hpo)
  by_cases hqo : Odd (padicValRat ℓ (q : ℚ))
  · exact hq ℓ Fact.out hqo
  exfalso
  rw [Int.not_odd_iff_even] at hpo hqo
  obtain ⟨u, hu⟩ := exists_eq_zpow_mul_unit (ℓ := ℓ) (Units.mk0 2 two_ne_zero * p)
  rw [padicHilbertSymbol.eq_formula_of_ne_two hℓ2 _ _ _ _ u v hu hv, hp2,
    legendreSym_toZMod_pow_even u (Int.natAbs_even.2 hqo),
    legendreSym_toZMod_pow_even v (Int.natAbs_even.2 hpo),
    (Int.natAbs_even.2 ((hpo.mul_right _).mul_right _)).neg_one_pow] at h
  exact absurd h (by decide)

/-- **Proposition 16(a) of Koenigsmann, in explicit form: $\mathbb{P}(p, q) \ne \emptyset$.** Let
$p, q$ be nonzero rationals with $q > 0$, $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$
(stated as $|p - 1|_2 \le 1/8$ and $|q - 3|_2 \le 1/8$), such that every prime $r$ with $v_r(p)$
odd satisfies $r \equiv 1 \pmod 8$, every prime $r$ with $v_r(q)$ odd satisfies $r \equiv 1$ or
$3 \pmod 8$, and $p = 2 x^2 (1 + j)$ with $x \in \mathbb{Q}$ and
$j \in \bigcap_{r \in \mathbb{P}^{[3]}(q)} r\,\mathbb{Z}_{(r)}$, where $\mathbb{P}^{[3]}(q)$ is the
set of primes $r \equiv 3 \pmod 8$ with $v_r(q)$ odd. Then some odd prime $\ell$ lies in
$\mathbb{P}(p, q) = \Delta_{-2p,q} \cap \Delta_{2p,q}$, that is, ramifies in both quaternion
algebras $H_{-2p,q}$ and $H_{2p,q}$.

This is Proposition 16(a) with the membership $(p, q) \in \Psi$ replaced by the explicit
consequences its proof uses; the definition of $\Psi$ (Corollary 15) is not yet formalized. The
source also has $p > 0$ (from $p \in \Phi_1$); the proof does not use it.

The proof: $(2p, q)_2 = -1$ (`Rat.padicHilbertSymbol_two_two_mul_eq_neg_one`); as $q > 0$, Hilbert
reciprocity gives an odd prime $\ell$ with $(2p, q)_\ell = -1$
(`Rat.exists_odd_prime_padicHilbertSymbol_eq_neg_one`); then $\ell \equiv 1, 3 \pmod 8$ and
$\ell \notin \mathbb{P}^{[3]}(q)$ (`Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one`), so
$(-1, q)_\ell = 1$ (`Rat.padicHilbertSymbol_neg_one_eq_one`), and by bilinearity
(`padicHilbertSymbol.mul_left`) $(-2p, q)_\ell = (-1, q)_\ell (2p, q)_\ell = -1$. Both symbols
being $-1$ means $\ell \in \Delta_{-2p,q} \cap \Delta_{2p,q}$
(`Rat.mem_quaternionRamifiedPrimes_iff`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
<https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2,
pp. 14–15, Proposition 16(a): "If $(p, q) \in \Psi$, then $\mathbb{P}(p, q) \ne \emptyset$", with
$\mathbb{P}(p, q) := \Delta_{-2p,q} \cap \Delta_{2p,q}$ (p. 14), and its proof: "Since
$p \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, we have, by
Observation 5, $(2p, q)_2 = -1$. By Hilbert reciprocity, there must also be an odd prime $l$ such
that $(2p, q)_l = -1$. By definition of $\Psi$ and, again, by Observation 5, this implies that
$l \in \{1, 3\} + 8\mathbb{Z}_{(2)}$ and $l \notin \mathbb{P}^{[3]}(q)$. These two conditions
imply $(-1, q)_l = 1$. Multiplying yields $(-2p, q)_l = -1$. Thus $l \in \mathbb{P}(p, q)$." -/
theorem exists_odd_prime_mem_quaternionRamifiedPrimes_inter {p q : ℚˣ} (hq0 : 0 < (q : ℚ))
    (hp8 : padicNorm 2 ((p : ℚ) - 1) ≤ 1 / 8) (hq8 : padicNorm 2 ((q : ℚ) - 3) ≤ 1 / 8)
    (hp : ∀ r : ℕ, r.Prime → Odd (padicValRat r (p : ℚ)) → r % 8 = 1)
    (hq : ∀ r : ℕ, r.Prime → Odd (padicValRat r (q : ℚ)) → r % 8 = 1 ∨ r % 8 = 3)
    {x j : ℚ} (hpj : (p : ℚ) = 2 * x ^ 2 * (1 + j))
    (hj : j ∈ idealAtPrimes {r : Nat.Primes | Odd (padicValRat r (q : ℚ)) ∧ (r : ℕ) % 8 = 3}) :
    ∃ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 ∧
      ℓ ∈ quaternionRamifiedPrimes (-2 * p) q ∩ quaternionRamifiedPrimes (2 * p) q := by
  obtain ⟨ℓ, hℓ2, hℓ⟩ := exists_odd_prime_padicHilbertSymbol_eq_neg_one
    (a := Units.mk0 2 two_ne_zero * p) hq0 (padicHilbertSymbol_two_two_mul_eq_neg_one hp8 hq8)
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  obtain ⟨h18, hn3⟩ := mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one hp hq hpj hj hℓ2 hℓ
  have hneg1 := padicHilbertSymbol_neg_one_eq_one (ℓ := ℓ) q h18 (by
    rcases h18 with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Int.not_odd_iff_even.1 fun ho => hn3 ⟨ho, h3⟩))
  have hmul : Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 (-2) (by norm_num) * p) =
      Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (-1) *
        Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p) := by
    rw [← map_mul]
    congr 1
    ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one]
    ring
  have hm2 : padicHilbertSymbol ℓ
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 (-2) (by norm_num) * p))
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q) = -1 := by
    rw [hmul, padicHilbertSymbol.mul_left, hneg1, hℓ, one_mul]
  have e1 : ((Units.mk0 (-2) (by norm_num) * p : ℚˣ) : ℚ) = -2 * p := by simp
  have e2 : ((Units.mk0 2 two_ne_zero * p : ℚˣ) : ℚ) = 2 * p := by simp
  refine ⟨ℓ, hℓ2, ?_, ?_⟩
  · rw [← e1]
    exact (mem_quaternionRamifiedPrimes_iff _ q ℓ).2 hm2
  · rw [← e2]
    exact (mem_quaternionRamifiedPrimes_iff _ q ℓ).2 hℓ

end Rat
