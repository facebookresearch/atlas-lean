/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.NumberTheory.GobelBSequence
public import MathlibExt.NumberTheory.OddMultiplePrimeHalfSets

/-!
# Zigzag bounds for Göbel residue walks

For an odd prime `p` and an odd `l < p`, the diagonal `n ↦ n` is zigzag-below the residue walk
`gobelResidueWalk p l` up to `p`. For any natural numbers `p` and `l < p`, every term of the
residue walk is at most `p`. If `p` is prime with `p % 4 = 3` and `l < p` is even,
the walk is zigzag-below the antidiagonal `n ↦ p - n` up to `p`.

## References

* Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*,
  Journal of Integer Sequences **29** (2026), Article 26.3.8, pp. 1–25, Definition 5 and
  Propositions 9 and 10 (p. 7). The antidiagonal bound reflects the odd-start walk using
  the first supplement to quadratic reciprocity used in Proposition 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Upper bound for the Göbel residue walk.** For natural numbers $p$, $l$ and $n$ with
$l < p$, the residue walk for $p$ starting at $l$ stays at or below $p$ at index $n$. -/
public theorem gobelResidueWalk_le (p l : ℕ) (hlp : l < p) (n : ℕ) :
    gobelResidueWalk p l n ≤ p := by
  have h0 : 0 ≤ n := Nat.zero_le n
  induction n, h0 using Nat.le_induction with
  | base => exact Nat.zero_le p
  | succ n _ ih =>
    by_cases hn0 : n = 0
    · subst hn0
      change gobelResidueWalk p l 1 ≤ p
      rw [gobelResidueWalk_one]
      exact hlp.le
    · have hn1 : 1 ≤ n := by omega
      by_cases hx0 : 0 < gobelResidueWalk p l n
      · by_cases hxp : gobelResidueWalk p l n < p
        · rw [gobelResidueWalk_succ_of_between p l n hn1 ⟨hx0, hxp⟩]
          have ht1 := jacobiSym.trichotomy (n : ℤ) p
          have ht2 := jacobiSym.trichotomy (gobelResidueWalk p l n : ℤ) p
          rcases ht1 with h1|h1|h1 <;> rcases ht2 with h2|h2|h2 <;> rw [h1, h2] <;> omega
        · have hpx : p ≤ gobelResidueWalk p l n := by omega
          have hx : gobelResidueWalk p l n = p := le_antisymm ih hpx
          rw [gobelResidueWalk_succ_of_eq_prime p l n hn1 hx]
      · have hx0' : gobelResidueWalk p l n = 0 := by omega
        rw [gobelResidueWalk_succ_of_eq_zero p l n hn1 hx0']
        exact Nat.zero_le p

private theorem gobelResidueWalk_ge_and_parity (p l : ℕ) (hp : p.Prime) (hlodd : Odd l)
    (hlp : l < p) (n : ℕ) (hn1 : 1 ≤ n) :
    n ≤ p → n ≤ gobelResidueWalk p l n ∧
      (gobelResidueWalk p l n = p ∨ gobelResidueWalk p l n % 2 = n % 2) := by
  induction n, hn1 using Nat.le_induction with
  | base =>
    intro _
    rw [gobelResidueWalk_one]
    obtain ⟨k, hk⟩ := hlodd
    refine ⟨by omega, Or.inr (by omega)⟩
  | succ n hn1 ih =>
    intro hnp
    have hnp' : n ≤ p := by omega
    obtain ⟨ih_ge, ih_par⟩ := ih hnp'
    by_cases hx0 : 0 < gobelResidueWalk p l n
    · by_cases hxp : gobelResidueWalk p l n < p
      · have hlt : n < p := by omega
        have hcop_n : (n : ℤ).gcd p = 1 :=
          (Nat.coprime_of_lt_prime (by omega : n ≠ 0) hlt hp).symm
        have hcop_x : (gobelResidueWalk p l n : ℤ).gcd p = 1 :=
          (Nat.coprime_of_lt_prime (by omega : gobelResidueWalk p l n ≠ 0) hxp hp).symm
        by_cases heq : gobelResidueWalk p l n = n
        · have hsq : jacobiSym (n : ℤ) p * jacobiSym (gobelResidueWalk p l n : ℤ) p = 1 := by
            rw [heq, ← pow_two, jacobiSym.sq_one hcop_n]
          have hstep := gobelResidueWalk_succ_of_between p l n hn1 ⟨hx0, hxp⟩
          rw [hsq] at hstep
          have hton : Int.toNat ((gobelResidueWalk p l n : ℤ) + 1) =
              gobelResidueWalk p l n + 1 := by omega
          rw [hton, heq] at hstep
          rw [hstep]
          exact ⟨le_rfl, Or.inr rfl⟩
        · have hgt : n < gobelResidueWalk p l n := by omega
          have hpar : gobelResidueWalk p l n % 2 = n % 2 := by
            rcases ih_par with hx_p|hpar
            · omega
            · exact hpar
          have hx2 : n + 2 ≤ gobelResidueWalk p l n := by omega
          have h1 := jacobiSym.eq_one_or_neg_one hcop_n
          have h2 := jacobiSym.eq_one_or_neg_one hcop_x
          have hprod : jacobiSym (n : ℤ) p * jacobiSym (gobelResidueWalk p l n : ℤ) p = 1 ∨
              jacobiSym (n : ℤ) p * jacobiSym (gobelResidueWalk p l n : ℤ) p = -1 := by
            rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1, h2]
          have hstep := gobelResidueWalk_succ_of_between p l n hn1 ⟨hx0, hxp⟩
          rcases hprod with hs|hs
          · rw [hs] at hstep
            have hton : Int.toNat ((gobelResidueWalk p l n : ℤ) + 1) =
                gobelResidueWalk p l n + 1 := by omega
            rw [hton] at hstep
            by_cases hx1p : gobelResidueWalk p l n + 1 = p
            · rw [hstep]
              exact ⟨by omega, Or.inl hx1p⟩
            · rw [hstep]
              refine ⟨by omega, Or.inr (by omega)⟩
          · rw [hs] at hstep
            have hton : Int.toNat ((gobelResidueWalk p l n : ℤ) + -1) =
                gobelResidueWalk p l n - 1 := by omega
            rw [hton] at hstep
            rw [hstep]
            refine ⟨by omega, Or.inr (by omega)⟩
      · have hpx : p ≤ gobelResidueWalk p l n := by omega
        have hle := gobelResidueWalk_le p l hlp n
        have hx : gobelResidueWalk p l n = p := le_antisymm hle hpx
        have hstep := gobelResidueWalk_succ_of_eq_prime p l n hn1 hx
        rw [hstep]
        exact ⟨by omega, Or.inl rfl⟩
    · have hx0' : gobelResidueWalk p l n = 0 := by omega
      have hfalse : False := by omega
      exact hfalse.elim

/-- **The diagonal is zigzag-below every odd residue walk.** Let $p$ be an odd prime, let $l$ be
an odd natural number with $l < p$, and let $\tilde g_l$ be the residue walk of $l$ for $p$. Then
the diagonal $n \mapsto n$ is zigzag-below $\tilde g_l$ up to $p$: there is $m \le p$ such that
$n < \tilde g_l(n)$ for all $1 \le n \le m$ and $\tilde g_l(n) = n$ for all $m < n \le p$.

Source: Yuh Kobayashi and
Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*, Journal of Integer
Sequences 29 (2026), Article 26.3.8, Proposition 9. -/
public theorem diagonal_isZigzagBelow_gobelResidueWalk_of_odd
    (p l : ℕ) (hp : p.Prime) (hpodd : Odd p) (hlodd : Odd l) (hlp : l < p) :
    IsZigzagBelow p (fun n => (n : ℤ)) (fun n => gobelResidueWalk p l n)
    := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have hl : l ≤ p - 1 := by omega
  have hge_p := (gobelResidueWalk_ge_and_parity p l hp hlodd hlp p hp1 le_rfl).1
  have hle_p := gobelResidueWalk_le p l hlp p
  have hgp : gobelResidueWalk p l p = p := le_antisymm hle_p hge_p
  have hex : ∃ n, 1 ≤ n ∧ gobelResidueWalk p l n = n := ⟨p, hp1, hgp⟩
  have ht1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hteq : gobelResidueWalk p l (Nat.find hex) = Nat.find hex := (Nat.find_spec hex).2
  have htp : Nat.find hex ≤ p := Nat.find_min' hex ⟨hp1, hgp⟩
  have htail := gobelResidueWalk_eq_index_of_eq_index p l (Nat.find hex) hp hpodd hl ht1 htp hteq
  refine ⟨Nat.find hex - 1, by omega, ⟨?_, ?_⟩⟩
  · intro n hn1 hnm
    have hnt : n < Nat.find hex := by omega
    have hne : gobelResidueWalk p l n ≠ n := by
      intro heq
      have hle := Nat.find_min' hex ⟨hn1, heq⟩
      omega
    have hnp' : n ≤ p := by omega
    have hge := (gobelResidueWalk_ge_and_parity p l hp hlodd hlp n hn1 hnp').1
    have hlt : n < gobelResidueWalk p l n := by omega
    change (n : ℤ) < ((gobelResidueWalk p l n : ℕ) : ℤ)
    exact_mod_cast hlt
  · intro n hmn hnp
    have htn : Nat.find hex ≤ n := by omega
    have heq := htail n htn hnp
    change (n : ℤ) = ((gobelResidueWalk p l n : ℕ) : ℤ)
    exact_mod_cast heq.symm

-- Reflecting the heights exchanges the two absorbing endpoints and negates each interior step.
private theorem gobelResidueWalk_add_complement (p l : ℕ) (hpodd : Odd p)
    (hmod : p % 4 = 3) (hlp : l < p) (n : ℕ) (hn : 1 ≤ n) :
    (gobelResidueWalk p l n : ℤ) + gobelResidueWalk p (p - l) n = p := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelResidueWalk_one, gobelResidueWalk_one]
    omega
  | succ n hn ih =>
    let x := gobelResidueWalk p l n
    let y := gobelResidueWalk p (p - l) n
    change (x : ℤ) + y = p at ih
    have hx := gobelResidueWalk_le p l hlp n
    change x ≤ p at hx
    by_cases hx0 : x = 0
    · have hyp : y = p := by omega
      rw [gobelResidueWalk_succ_of_eq_zero p l n hn hx0,
        gobelResidueWalk_succ_of_eq_prime p (p - l) n hn hyp]
      simp
    by_cases hxp : x = p
    · have hy0 : y = 0 := by omega
      rw [gobelResidueWalk_succ_of_eq_prime p l n hn hxp,
        gobelResidueWalk_succ_of_eq_zero p (p - l) n hn hy0]
      simp
    have hx' : 0 < x ∧ x < p := by omega
    have hy' : 0 < y ∧ y < p := by omega
    have hsign : jacobiSym (y : ℤ) p = -jacobiSym (x : ℤ) p := by
      calc
        jacobiSym (y : ℤ) p = jacobiSym (-(x : ℤ)) p :=
          jacobiSym.mod_left' (by
            rw [show (y : ℤ) = (p : ℤ) - (x : ℤ) by omega, Int.sub_emod_left])
        _ = -jacobiSym (x : ℤ) p := by
          rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_three_mod_four hmod, neg_one_mul]
    have add_nonneg (z : ℕ) (hz : 0 < z) :
        0 ≤ (z : ℤ) + jacobiSym (n : ℤ) p * jacobiSym (z : ℤ) p := by
      rw [← jacobiSym.mul_left]
      rcases jacobiSym.trichotomy ((n : ℤ) * z) p with h | h | h <;> omega
    rw [gobelResidueWalk_succ_of_between p l n hn hx',
      gobelResidueWalk_succ_of_between p (p - l) n hn hy',
      Int.toNat_of_nonneg (add_nonneg x hx'.1), Int.toNat_of_nonneg (add_nonneg y hy'.1)]
    change (x : ℤ) + jacobiSym (n : ℤ) p * jacobiSym (x : ℤ) p +
      ((y : ℤ) + jacobiSym (n : ℤ) p * jacobiSym (y : ℤ) p) = p
    rw [hsign, mul_neg]
    omega

/-- **Even residue walks lie zigzag-below the antidiagonal when $p \equiv 3 \pmod 4$.** Let $p$
be a prime with $p \equiv 3 \pmod 4$, let $l < p$ be an even natural number, and write
$\tilde g_l$ for the residue walk of $p$ starting at $l$. Then $\tilde g_l$ is zigzag-below the
function $n \mapsto p - n$ up to $p$: there is an $m \le p$ such that $\tilde g_l(n) < p - n$
for $1 \le n \le m$ and $\tilde g_l(n) = p - n$ for $m < n \le p$.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.3.8, Proposition 10. -/
public theorem gobelResidueWalk_isZigzagBelow_antidiagonal_of_three_mod_four
    (p l : ℕ) (hp : p.Prime) (hmod : p % 4 = 3)
    (hleven : Even l) (hlp : l < p) :
    IsZigzagBelow p (fun n => gobelResidueWalk p l n) (fun n => (p : ℤ) - n) := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  by_cases hl : l = 0
  · subst l
    have hzero (n : ℕ) (hn : 1 ≤ n) : gobelResidueWalk p 0 n = 0 := by
      induction n, hn using Nat.le_induction with
      | base => exact gobelResidueWalk_one p 0
      | succ n hn ih => exact gobelResidueWalk_succ_of_eq_zero p 0 n hn ih
    refine ⟨p - 1, by omega, ?_, ?_⟩
    · intro n hn hnp
      dsimp only
      rw [hzero n hn]
      omega
    · intro n hn hnp
      dsimp only
      rw [hzero n (by omega)]
      omega
  · have hodd : Odd (p - l) := Nat.odd_iff.mpr (by
      have he := Nat.even_iff.mp hleven
      omega)
    have hl' : p - l < p := by omega
    have hzig := diagonal_isZigzagBelow_gobelResidueWalk_of_odd p (p - l) hp hpodd hodd hl'
    have hp_le : p ≤ gobelResidueWalk p (p - l) p := by
      exact_mod_cast hzig.le hp.pos (show p ≤ p from le_rfl)
    have hp_eq : p = gobelResidueWalk p (p - l) p :=
      le_antisymm hp_le (gobelResidueWalk_le p (p - l) hl' p)
    -- Locate the first meeting of the odd-start walk and the diagonal.
    have hex : ∃ n, 1 ≤ n ∧ n = gobelResidueWalk p (p - l) n := ⟨p, hp.pos, hp_eq⟩
    have hfirst := Nat.find_spec hex
    have hfirst_le := Nat.find_min' hex ⟨hp.pos, hp_eq⟩
    refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
    · intro n hn hnm
      have hne : n ≠ gobelResidueWalk p (p - l) n := by
        intro he
        have hmin := Nat.find_min' hex ⟨hn, he⟩
        omega
      have hle : (n : ℤ) ≤ gobelResidueWalk p (p - l) n := hzig.le hn (by omega)
      have hlt := lt_of_le_of_ne hle (by exact_mod_cast hne)
      have hs := gobelResidueWalk_add_complement p l hpodd hmod hlp n hn
      dsimp only
      omega
    · intro n hmn hnp
      have heq : (n : ℤ) = gobelResidueWalk p (p - l) n :=
        hzig.eq_of_eq hfirst.1 (by omega) hnp (by exact_mod_cast hfirst.2)
      have hs := gobelResidueWalk_add_complement p l hpodd hmod hlp n (by omega)
      dsimp only
      omega

end

end MetaMathlibExt
