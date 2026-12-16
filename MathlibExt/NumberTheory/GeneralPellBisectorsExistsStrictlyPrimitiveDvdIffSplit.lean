/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor

/-!
# Strictly primitive solutions modulo `p` and splitting of `p`

For a square-free integer `d > 1`, a quadratic field `K` containing a square root of `d` and a
prime `p` with `p ≠ 2`, `d ≡ 1 (mod 8)` or `d ≡ 2 (mod 4)`, there are integers `x`, `y` with `x`
and `d * y` coprime and `p ∣ x ^ 2 - d * y ^ 2` if and only if `p` splits in `K`
(`MetaMathlibExt.exists_strictlyPrimitive_dvd_iff_split`).

The proof passes through the splitting sign (`NumberField.quadraticSplittingSign`): the number
of primes above `p` is `2` exactly for sign `1`, the sign is the Kronecker symbol of the
discriminant, and for odd `p` that Kronecker symbol is the Legendre symbol of `d`, which is `1`
exactly when the congruence `x ^ 2 ≡ d * y ^ 2 (mod p)` has a strictly primitive solution.
For `p = 2` both sides are decided directly from `d % 8 = 1` or `d % 4 = 2`.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 7
  (`integers-2024-A111-thm-7`).
-/

namespace MetaMathlibExt

@[expose] public section

open UniqueFactorizationMonoid in
/-- Exactly two primes lie above `p` if and only if the splitting sign is `1`. -/
private theorem ncard_primesOver_eq_two_iff_sign (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2 ↔
      NumberField.quadraticSplittingSign K p = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) =
      ↑((normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset) := by
    ext P
    simp only [Finset.mem_coe, Multiset.mem_toFinset,
      Ideal.mem_primesOver_iff_mem_normalizedFactors (integralClosure ℤ K) hne, hmap]
  rw [hset, Set.ncard_coe_finset]
  constructor
  · intro hcard
    rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
      ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
    · exact (NumberField.quadraticSplittingSign_eq_one_iff hK hp).mpr ⟨P, Q, hPQ, hF⟩
    · rw [hF] at hcard
      simp at hcard
    · rw [hF] at hcard
      simp at hcard
  · intro hsign
    obtain ⟨P, Q, hPQ, hF⟩ :=
      (NumberField.quadraticSplittingSign_eq_one_iff hK hp).mp hsign
    rw [hF]
    have hfin : (({P, Q} : Multiset (Ideal (integralClosure ℤ K)))).toFinset = {P, Q} := by
      simp
    rw [hfin, Finset.card_pair hPQ]

/-- For odd `p`, the Kronecker symbol of the discriminant is the Legendre symbol of `d`. -/
private theorem kroneckerSym_discr_eq_legendreSym (d : ℤ) {p : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp2 : p ≠ 2) (D : ℤ) (hD : D = if d % 4 = 1 then d else 4 * d) :
    kroneckerSym D p = legendreSym p d := by
  have h4 : legendreSym p 4 = 1 := by
    have hne : ((4 : ℤ) : ZMod p) ≠ 0 := by
      intro hcon
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcon
      have h4dvd : p ∣ 4 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hcon)
      have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h4dvd
      have h2le := hp.two_le
      interval_cases p
      · exact hp2 rfl
      · exact (by decide : ¬ 3 ∣ 4) h4dvd
      · exact (by decide : ¬ Nat.Prime 4) hp
    rw [(legendreSym.eq_one_iff p hne).mpr ⟨2, by push_cast; ring⟩]
  rw [hD]
  split_ifs with hd4
  · rw [kroneckerSym_prime d p hp]
    simp only [kroneckerAtPrime, ite_eq_right hp2, dite_eq_left hp]
  · rw [kroneckerSym_prime (4 * d) p hp]
    simp only [kroneckerAtPrime, ite_eq_right hp2, dite_eq_left hp, legendreSym.mul, h4,
      one_mul]

/-- A strictly primitive solution modulo `p` gives Legendre symbol `1`. -/
private theorem legendreSym_eq_one_of_solution {p : ℕ} [Fact p.Prime] (hp : p.Prime)
    {d x y : ℤ} (hcop : IsCoprime x (d * y)) (hdvd : (p : ℤ) ∣ x ^ 2 - d * y ^ 2) :
    legendreSym p d = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpd : ¬ (p : ℤ) ∣ d := by
    intro hdiv
    have hdy2 : (p : ℤ) ∣ d * y ^ 2 := hdiv.mul_right (y ^ 2)
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      have h := hdvd.add hdy2
      rwa [sub_add_cancel] at h
    have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx2
    have hpdy : (p : ℤ) ∣ d * y := hdiv.mul_right y
    exact hpZ.not_isUnit (hcop.isUnit_of_dvd' hpx hpdy)
  have hpy : ¬ (p : ℤ) ∣ y := by
    intro hdiv
    have hy2 : (p : ℤ) ∣ y ^ 2 := by
      rw [pow_two]
      exact hdiv.mul_right y
    have hdy2 : (p : ℤ) ∣ d * y ^ 2 := hy2.mul_left d
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      have h := hdvd.add hdy2
      rwa [sub_add_cancel] at h
    have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx2
    have hpdy : (p : ℤ) ∣ d * y := hdiv.mul_left d
    exact hpZ.not_isUnit (hcop.isUnit_of_dvd' hpx hpdy)
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro hcon
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcon
    exact hpd hcon
  have hy0 : ((y : ℤ) : ZMod p) ≠ 0 := by
    intro hcon
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcon
    exact hpy hcon
  have heq : (x : ZMod p) ^ 2 - (d : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
    have h0 : ((x ^ 2 - d * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa using h0
  exact legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero hd0 hy0 heq

/-- Legendre symbol `1` gives a strictly primitive solution modulo `p`. -/
private theorem exists_solution_of_legendreSym_eq_one {p : ℕ} [Fact p.Prime] (hp : p.Prime)
    {d : ℤ} (hleg : legendreSym p d = 1) :
    ∃ x y : ℤ, IsCoprime x (d * y) ∧ (p : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
  have hpd : ¬ (p : ℤ) ∣ d := by
    intro hdiv
    have h0 : legendreSym p d = 0 :=
      (legendreSym.eq_zero_iff p d).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv)
    rw [hleg] at h0
    exact one_ne_zero h0
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro hcon
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcon
    exact hpd hcon
  obtain ⟨t, ht⟩ := (legendreSym.eq_one_iff p hd0).mp hleg
  obtain ⟨tZ, rfl⟩ := ZMod.intCast_surjective t
  have htsq : (p : ℤ) ∣ tZ ^ 2 - d := by
    have h0 : ((tZ ^ 2 - d : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ht]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  refine ⟨tZ * d + p, d, ?_, ?_⟩
  · refine Int.isCoprime_iff_gcd_eq_one.mpr (Nat.coprime_of_dvd (fun ℓ hℓ hX hY => ?_))
    rw [← Int.natCast_dvd] at hX hY
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hℓd : (ℓ : ℤ) ∣ d := by
      rcases hℓZ.dvd_mul.mp hY with h | h <;> exact h
    have htd : (ℓ : ℤ) ∣ tZ * d := hℓd.mul_left tZ
    have hℓp : (ℓ : ℤ) ∣ (p : ℤ) := by
      have h := hX.sub htd
      rwa [add_sub_cancel_left] at h
    have hℓpN : ℓ ∣ p := Int.natCast_dvd_natCast.mp hℓp
    have heq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓpN
    rw [heq] at hℓd
    exact hpd hℓd
  · obtain ⟨c, hc⟩ := htsq
    refine ⟨d ^ 2 * c + 2 * (tZ * d) + p, ?_⟩
    linear_combination d ^ 2 * hc

/-- For `d ≡ 2 (mod 4)` there is no strictly primitive solution modulo `2`. -/
private theorem no_solution_of_emod_four_eq_two {d : ℤ} (hd4 : d % 4 = 2) {x y : ℤ}
    (hcop : IsCoprime x (d * y)) (hdvd : (2 : ℤ) ∣ x ^ 2 - d * y ^ 2) : False := by
  have h2d : (2 : ℤ) ∣ d := by omega
  have h2dy : (2 : ℤ) ∣ d * y := h2d.mul_right y
  have hdy2 : (2 : ℤ) ∣ d * y ^ 2 := by
    have h := h2dy.mul_right y
    rwa [mul_assoc, ← pow_two] at h
  have h2x2 : (2 : ℤ) ∣ x ^ 2 := by
    have h := hdvd.add hdy2
    rwa [sub_add_cancel] at h
  have h2x : (2 : ℤ) ∣ x := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2x2
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit (hcop.isUnit_of_dvd' h2x h2dy)

/-- **Strictly primitive solutions modulo p and splitting of p.** Let $d > 1$ be a square-free
integer, let $K$ be a number field of degree $2$ over $\mathbb{Q}$ containing an element $s$ with
$s^2 = d$ (so $K = \mathbb{Q}(\sqrt d)$), and let $p$ be a prime such that $p \ne 2$, or
$d \equiv 1 \pmod 8$, or $d \equiv 2 \pmod 4$. Then there are integers $x, y$ with $x$ and $dy$
coprime and $p \mid x^2 - dy^2$ if and only if $p$ splits in $K$, that is, exactly two prime
ideals of the ring of integers of $K$ lie over $p$.

In the paper's terms: $|x^2 - dy^2| = z$ has a strictly primitive integral solution for some
multiple $z$ of $p$ exactly when $p$ splits. The paper requires only $p \ne 2$ or
$d \not\equiv 5 \pmod 8$; for $d \equiv 3 \pmod 4$ and $p = 2$ its statement fails: for $d = 3$,
$(x, y) = (1, 1)$ gives $|1 - 3| = 2$ with $\gcd(1, 3) = 1$, while $2$ ramifies in
$\mathbb{Q}(\sqrt 3)$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 7
(`integers-2024-A111-thm-7`). -/
public theorem exists_strictlyPrimitive_dvd_iff_split (d : ℤ) (hd : 1 < d)
    (hsq : Squarefree d) (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2) :
    (∃ x y : ℤ, IsCoprime x (d * y) ∧ (p : ℤ) ∣ x ^ 2 - d * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  have hd1 : d ≠ 1 := by omega
  have hD : NumberField.discr K = if d % 4 = 1 then d else 4 * d :=
    NumberField.discr_eq_of_sq_eq hK hs hsq hd1
  have hsign : NumberField.quadraticSplittingSign K p =
      kroneckerSym (NumberField.discr K) p :=
    NumberField.quadraticSplittingSign_eq_kroneckerSym_discr hK hp
  have hbridge : ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2 ↔
      NumberField.quadraticSplittingSign K p = 1 :=
    ncard_primesOver_eq_two_iff_sign K hK hp
  change (∃ x y : ℤ, IsCoprime x (d * y) ∧ (p : ℤ) ∣ x ^ 2 - d * y ^ 2) ↔
    ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2
  rw [hbridge, hsign]
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    rcases h2 with hcon | hd8 | hd4
    · exact (hcon rfl).elim
    · have hd4 : d % 4 = 1 := by omega
      have hkr : kroneckerSym (NumberField.discr K) 2 = 1 := by
        rw [hD, ite_eq_left hd4, kroneckerSym_two]
        simp only [kroneckerAtTwo, ite_eq_right (by omega : d % 2 ≠ 0), ite_eq_left (Or.inl hd8)]
      rw [hkr]
      constructor
      · intro _
        trivial
      · intro _
        refine ⟨1, 1, isCoprime_one_left, ?_⟩
        have h2d : (2 : ℤ) ∣ 1 - d := by omega
        simpa using h2d
    · have hd4' : ¬d % 4 = 1 := by omega
      have hkr : kroneckerSym (NumberField.discr K) 2 = 0 := by
        rw [hD, ite_eq_right hd4', kroneckerSym_two]
        simp only [kroneckerAtTwo, ite_eq_left (by omega : (4 * d) % 2 = 0)]
      rw [hkr]
      constructor
      · rintro ⟨x, y, hcop, hdvd⟩
        exact (no_solution_of_emod_four_eq_two hd4 hcop hdvd).elim
      · intro hcon
        exact absurd hcon (by decide)
  · rw [kroneckerSym_discr_eq_legendreSym d hp hp2 _ hD]
    constructor
    · rintro ⟨x, y, hcop, hdvd⟩
      exact legendreSym_eq_one_of_solution hp hcop hdvd
    · intro hleg
      exact exists_solution_of_legendreSym_eq_one hp hleg

end

end MetaMathlibExt
