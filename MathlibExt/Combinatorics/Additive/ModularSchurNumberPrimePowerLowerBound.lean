/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import MathlibExt.Combinatorics.Additive.SingletonSumFreeMod

/-!
# A lower bound for modular Schur numbers modulo a prime power

For prime `p`, positive `i` and `l` with `l` not congruent to `1` modulo `p`, and
`1 ≤ k ≤ p - 1`, the modular Schur number `S_{p^i}(k, l)` is at least `k`. Color
`1, …, k` with distinct colors and use the sum-free criterion for singletons.

## References

* Jourdan D’orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho,
  *Modular Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62,
  pp. 1–19, §5, Corollary 6 and Lemma 1 (p. 9). The singleton step uses
  `isSumFreeMod_singleton_prime_pow` from `SingletonSumFreeMod`.
  https://math.colgate.edu/~integers/z62/z62.pdf
* Jonathan Chappelon, María Pastora Revuelta Marchena, and María Isabel Sanz Domínguez,
  *Modular Schur numbers*, Electronic Journal of Combinatorics 20(2) (2013), #P61,
  pp. 1–26, §1.1, equation (2) (the upper bound by the modulus minus one).
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p61
* The color indexing follows `modularSchurNumber_two_mul.partition_of_not_modEq` in
  `MathlibExt.Combinatorics.Additive.ModularSchurNumbers`; the bound on admissible
  intervals uses that module's public `not_isSumFreeMod_of_dvd_mem`.
-/

namespace MetaMathlibExt

/-- **Lower bound for modular Schur numbers modulo a prime power.** Let $p$ be a prime, let $i$
and $l$ be positive integers with $l \not\equiv 1 \pmod{p}$, and let $1 \le k \le p - 1$. Then
the generalized Schur number $S_{p^i}(k, l)$, the largest $n$ such that $\{1, \dots, n\}$ admits
a partition into $k$ classes that are $l$-sum-free modulo $p^i$, is at least $k$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Corollary 6
(`integers-2025-A62-cor-6`). -/
public theorem le_modularSchurNumber_prime_pow (p i k l : ℕ) (hp : p.Prime) (hi : 0 < i)
    (hl : 0 < l) (hlp : ¬ l ≡ 1 [MOD p]) (hk : 1 ≤ k) (hkp : k ≤ p - 1) :
    k ≤ modularSchurNumber (p ^ i) k l := by
  have hpow : p ≤ p ^ i := Nat.le_pow hi
  apply le_csSup (s := {n | HasSumFreePartitionMod (p ^ i) k l n})
  · -- An admissible interval cannot contain the modulus.
    refine ⟨p ^ i - 1, fun n hn => ?_⟩
    by_contra! hn'
    obtain ⟨c, hc⟩ := hn
    have hm : 1 ≤ p ^ i := Nat.pow_pos hp.pos
    have hmem : ((p ^ i : ℕ) : ℤ) ∈
        {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ c a = c (p ^ i) ∧ x = a} :=
      ⟨p ^ i, hm, by omega, rfl, rfl⟩
    exact not_isSumFreeMod_of_dvd_mem (p ^ i) l hmem (dvd_refl _) (hc (c (p ^ i)))
  · -- On `[1, k]`, the class of `j` is contained in `{j + 1}`.
    let c (a : ℕ) : Fin k := ⟨(a - 1) % k, Nat.mod_lt _ hk⟩
    refine ⟨c, fun j => ?_⟩
    have hsub : {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ c a = j ∧ x = a} ⊆
        ({((j.val + 1 : ℕ) : ℤ)} : Set ℤ) := by
      rintro x ⟨a, ha, hak, hc, rfl⟩
      have hval := congrArg Fin.val hc
      change (a - 1) % k = j.val at hval
      rw [Nat.mod_eq_of_lt (by omega : a - 1 < k)] at hval
      have heq : a = j.val + 1 := by omega
      simp [heq]
    have hjk : j.val + 1 ≤ k := Nat.succ_le_of_lt j.isLt
    have hjp : j.val + 1 < p ^ i := by omega
    have hndvd := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j.val) hjp
    have hsingle := isSumFreeMod_singleton_prime_pow p (j.val + 1) i l hp hi hl hndvd hlp
    exact fun x hx y hy => hsingle x (fun t => hsub (hx t)) y (hsub hy)

end MetaMathlibExt
