/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.NormNum.Prime

/-! # Counting Fermat witnesses for a three-prime Carmichael number -/

namespace MetaMathlibExt
open Finset

private abbrev N : ℕ := 13079177569
private lemma prime₁ : Nat.Prime 1297 := by norm_num
private lemma prime₂ : Nat.Prime 2593 := by norm_num
private lemma prime₃ : Nat.Prime 3889 := by norm_num
private lemma fac : N=1297*2593*3889 := by decide

private lemma sqf : Squarefree N := by
  rw [fac,Nat.squarefree_mul (by decide),Nat.squarefree_mul (by decide)]
  exact ⟨⟨(Nat.prime_iff.mp prime₁).irreducible.squarefree,
    (Nat.prime_iff.mp prime₂).irreducible.squarefree⟩,
    (Nat.prime_iff.mp prime₃).irreducible.squarefree⟩

private lemma korselt_dvd : ∀ p : ℕ, p.Prime → p ∣ N → (p - 1) ∣ (N - 1) := by
  intro p hp H; rw [fac,hp.dvd_mul,hp.dvd_mul] at H
  rcases H with (h|h)|h
  · rcases prime₁.eq_one_or_self_of_dvd _ h with E|rfl
    · exact False.elim (hp.ne_one E)
    · decide
  · rcases prime₂.eq_one_or_self_of_dvd _ h with E|rfl
    · exact False.elim (hp.ne_one E)
    · decide
  · rcases prime₃.eq_one_or_self_of_dvd _ h with E|rfl
    · exact False.elim (hp.ne_one E)
    · decide

private lemma not_prime : ¬N.Prime := by
  rw [fac]; exact Nat.not_prime_mul (by decide) (by decide)

private lemma carm : N.IsCarmichaelNumber :=
  (Nat.isCarmichaelNumber_iff_korselt N (by decide)).mpr ⟨sqf,korselt_dvd,not_prime⟩

/-- Mathlib's Carmichael predicate for `N`, from Mathlib's Korselt criterion. -/
private lemma carmM : N.IsCarmichael :=
  Nat.isCarmichael_iff_korselt.mpr ⟨by decide,not_prime,sqf,korselt_dvd⟩

-- The failing direction goes through units of `ZMod n`; the passing direction is Mathlib's
-- `IsCarmichael.probablePrime_of_coprime` with `probablePrime_iff_modEq` (a coprime base is
-- positive, since `n > 2`). The congruence form also covers the base `0`.
private lemma base_eq {n : ℕ} (c : n.IsCarmichael) (a : ℕ) :
    a^(n-1) ≡ 1 [MOD n] ↔ a.Coprime n := by
  have hn := c.two_lt
  constructor
  · intro H
    let _ : NeZero n := ⟨by omega⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at H
    rw [← ZMod.isUnit_iff_coprime]
    exact (isUnit_pow_iff (by omega : n-1≠0)).mp (H ▸ isUnit_one)
  · intro A
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl|h
      · rw [Nat.coprime_zero_left] at A; omega
      · exact h
    exact (Nat.probablePrime_iff_modEq n ha).mp (c.probablePrime_of_coprime A)

private lemma count {n : ℕ} (c : n.IsCarmichael) :
    ((Ico 1 n).filter (fun a : ℕ ↦ ¬a^(n-1) ≡ 1 [MOD n])).card = n-1-n.totient := by
  simp_rw [base_eq c]; have hn := c.two_lt
  have E : (Ico 1 n).filter (fun a ↦ a.Coprime n)=(range n).filter (fun a ↦ n.Coprime a) := by
    ext a; simp only [mem_filter,mem_Ico,mem_range,Nat.coprime_comm (m:=n)]
    constructor
    · rintro ⟨⟨_,b⟩,c⟩; exact ⟨b,c⟩
    · rintro ⟨b,c⟩; refine ⟨⟨?_,b⟩,c⟩; by_contra! A; have : a=0 := by omega
      subst a; exact (by simpa using (show n≠1 by omega) : ¬Nat.Coprime n 0) c
  have H := card_filter_add_card_filter_not (s:=Ico 1 n) (fun a ↦ a.Coprime n)
  rw [E,← Nat.totient_eq_card_coprime,Nat.card_Ico] at H; omega

/-- **The exact nonzero Fermat-witness count for 13079177569.**
Let $n=13079177569$. Then $n=1297\cdot2593\cdot3889$ and $n$ is a Carmichael number. For every
natural number $a$, including $a=0$ and $a=n$, the congruence $a^{n-1}\equiv 1\pmod{n}$ fails
exactly when $a$ is not coprime to $n$. Exactly $18483552$ bases $a$ with $1\le a<n$ fail this
congruence. The factorization and this count are derived here.

Source: K. Conrad, [*Fermat’s little theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermatlittletheorem.pdf),
Definition 3.1, p. 3, and Example 3.8, p. 4. -/
public theorem fermat_witness_count_13079177569 : let n : ℕ := 13079177569
    n = 1297 * 2593 * 3889 ∧ n.IsCarmichaelNumber ∧
    (∀ a : ℕ, ¬a ^ (n - 1) ≡ 1 [MOD n] ↔ ¬a.Coprime n) ∧
    ((Ico 1 n).filter (fun a : ℕ ↦ ¬a ^ (n - 1) ≡ 1 [MOD n])).card = 18483552 := by
  have tot : N.totient=13060694016 := by
    rw [fac,Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime prime₁,
      Nat.totient_prime prime₂,Nat.totient_prime prime₃]
  dsimp only; generalize hn : (13079177569:ℕ)=n
  have C : n.IsCarmichaelNumber := hn ▸ carm
  have CM : n.IsCarmichael := hn ▸ carmM
  have F : n=1297*2593*3889 := hn ▸ fac
  have exactCount := count CM
  have T : n.totient=13060694016 := hn ▸ tot
  rw [T] at exactCount
  have E : n-1-13060694016=18483552 := by omega
  rw [E] at exactCount
  exact ⟨F,C,fun a ↦ not_congr (base_eq CM a),exactCount⟩

end MetaMathlibExt
