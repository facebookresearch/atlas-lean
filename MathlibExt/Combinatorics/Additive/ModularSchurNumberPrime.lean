/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import Mathlib.Data.Fintype.Pigeonhole
import MathlibExt.Combinatorics.Additive.SingletonSumFreeMod

/-!
# Modular Schur numbers modulo a prime

For prime `p`, positive `l` with `p - 1 ≤ l` and `l` not congruent to `1` modulo `p`, and
positive `k`, the modular Schur number is `min k (p - 1)`. Below `p - 1` colors, singletons
attain the lower bound and a pigeonhole argument rules out any longer interval. At or above
`p - 1` colors, the prime-power formula with exponent one gives the value.

## References

* Jourdan D’orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho,
  *Modular Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, pp. 1–19,
  §5, Corollary 8 (p. 12). The proof uses Lemmas 1 and 2 (part 1), the singleton construction
  of Corollary 6, and Corollary 7. https://math.colgate.edu/~integers/z62/z62.pdf
* Jonathan Chappelon, María Pastora Revuelta Marchena, and María Isabel Sanz Domínguez,
  *Modular Schur numbers*, Electronic Journal of Combinatorics 20(2) (2013), #P61,
  pp. 1–26, §1.1, equation (2) (the bound by the modulus minus one used in Corollary 7).
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p61
* The public Lean lemmas used here are `isSumFreeMod_singleton_prime_pow` from
  `SingletonSumFreeMod` and `modEq_of_isSumFreeMod_pair` and `modularSchurNumber_prime_pow_eq`
  from `ModularSchurNumbers`.
-/

namespace MetaMathlibExt

-- Color `a` by `a - 1` on the interval; the color off the interval is immaterial.
private theorem hasSumFreePartitionMod_prime_singletons {p k l : ℕ} (hp : p.Prime)
    (hl : 0 < l) (hlp : ¬ l ≡ 1 [MOD p]) (hk : 0 < k) (hkp : k < p) :
    HasSumFreePartitionMod p k l k := by
  let color (a : ℕ) : Fin k := if h : a - 1 < k then ⟨a - 1, h⟩ else ⟨0, hk⟩
  refine ⟨color, fun j => ?_⟩
  have hsub : {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ color a = j ∧ x = a} ⊆
      ({((j.val + 1 : ℕ) : ℤ)} : Set ℤ) := by
    rintro x ⟨a, ha, hak, hcolor, rfl⟩
    have hval := congrArg Fin.val hcolor
    simp only [color, dite_eq_left (show a - 1 < k by omega)] at hval
    have heq : a = j.val + 1 := by omega
    exact Set.mem_singleton_iff.mpr (congrArg (fun t : ℕ => (t : ℤ)) heq)
  have hjp : j.val + 1 < p := (Nat.succ_le_of_lt j.isLt).trans_lt hkp
  have hsingle : IsSumFreeMod p l {((j.val + 1 : ℕ) : ℤ)} := by
    simpa only [pow_one] using isSumFreeMod_singleton_prime_pow p (j.val + 1) 1 l hp
      Nat.zero_lt_one hl (by simpa only [pow_one] using Nat.not_dvd_of_pos_of_lt (by omega) hjp) hlp
  exact fun x hx y hy => hsingle x (fun i => hsub (hx i)) y (hsub hy)

/-- **Modular Schur numbers modulo a prime.** Let $p$ be a prime and let $l$ be a positive integer
with $l \ge p - 1$ and $l \not\equiv 1 \pmod p$. Then the generalized Schur number modulo $p$
satisfies $S_p(k, l) = k$ for every natural number $k$ with $1 \le k \le p - 1$, and
$S_p(k, l) = p - 1$ for every natural number $k \ge p - 1$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Corollary 8
(`integers-2025-A62-cor-8`). -/
public theorem modularSchurNumber_prime (p l : ℕ) (hp : p.Prime) (hl : 0 < l)
    (hlp1 : p - 1 ≤ l) (hlp : ¬ l ≡ 1 [MOD p]) :
    (∀ k, 1 ≤ k → k ≤ p - 1 → modularSchurNumber p k l = k) ∧
      (∀ k, p - 1 ≤ k → modularSchurNumber p k l = p - 1) := by
  have hlarge (k : ℕ) (hk : p - 1 ≤ k) : modularSchurNumber p k l = p - 1 := by
    simpa only [pow_one] using modularSchurNumber_prime_pow_eq p 1 k l hp Nat.zero_lt_one hl hlp
      (by simpa only [pow_one] using hk)
  refine ⟨?_, hlarge⟩
  intro k hk hkp
  rcases hkp.lt_or_eq with hkp | rfl
  · have hnext : k + 1 < p := by omega
    apply IsGreatest.csSup_eq
    refine ⟨hasSumFreePartitionMod_prime_singletons hp hl hlp hk (by omega), ?_⟩
    intro n hn
    by_contra! hkn
    obtain ⟨color, hcolor⟩ := hn
    -- Among the first `k + 1` integers, two distinct ones must have the same color.
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (k + 1) => color (i.val + 1)) (by simp)
    let a := i.val + 1
    let b := j.val + 1
    have hai : a ≤ k + 1 := Nat.succ_le_of_lt i.isLt
    have hbj : b ≤ k + 1 := Nat.succ_le_of_lt j.isLt
    let A : Set ℤ := {x | ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ color t = color a ∧ x = t}
    have ha : (a : ℤ) ∈ A := ⟨a, Nat.succ_pos _, by omega, rfl, rfl⟩
    have hb : (b : ℤ) ∈ A := ⟨b, Nat.succ_pos _, by omega, heq.symm, rfl⟩
    have hsub : ({(a : ℤ), (b : ℤ)} : Set ℤ) ⊆ A :=
      Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
    have hpair : IsSumFreeMod (p ^ 1) l {(a : ℤ), (b : ℤ)} := by
      rw [pow_one]
      exact fun x hx y hy => hcolor (color a) x (fun t => hsub (hx t)) y (hsub hy)
    have hmod := modEq_of_isSumFreeMod_pair p a b 1 l hp Nat.zero_lt_one
      (by simpa only [pow_one] using hlp1) hlp hpair
    have hab := hmod.eq_of_lt_of_lt (hai.trans_lt hnext) (hbj.trans_lt hnext)
    exact hij (Fin.ext (Nat.succ.inj hab))
  · exact hlarge _ le_rfl

end MetaMathlibExt
