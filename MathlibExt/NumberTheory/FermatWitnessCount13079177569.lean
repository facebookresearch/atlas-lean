/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum.Prime

/-! # Counting Fermat witnesses for a three-prime Carmichael number -/

namespace MetaMathlibExt
open Finset

private abbrev N : ℕ := 13079177569
private lemma prime₁ : Nat.Prime 1297 := by norm_num
private lemma prime₂ : Nat.Prime 2593 := by norm_num
private lemma prime₃ : Nat.Prime 3889 := by norm_num
private lemma fac : N=1297*2593*3889 := by decide

private lemma carm : N.IsCarmichaelNumber := by
  apply (Nat.isCarmichaelNumber_iff_korselt N (by decide)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [fac,Nat.squarefree_mul (by decide),Nat.squarefree_mul (by decide)]
    exact ⟨⟨(Nat.prime_iff.mp prime₁).irreducible.squarefree,
      (Nat.prime_iff.mp prime₂).irreducible.squarefree⟩,
      (Nat.prime_iff.mp prime₃).irreducible.squarefree⟩
  · intro p hp H; rw [fac,hp.dvd_mul,hp.dvd_mul] at H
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
  · rw [fac]; exact Nat.not_prime_mul (by decide) (by decide)

private lemma base_eq {n : ℕ} (c : n.IsCarmichaelNumber) (a : ℕ) :
    a^(n-1) ≡ 1 [MOD n] ↔ a.Coprime n := by
  have hn := c.1
  let _ : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.isUnit_iff_coprime,Nat.cast_pow,Nat.cast_one]
  constructor
  · intro H; exact (isUnit_pow_iff (by omega : n-1≠0)).mp (H ▸ isUnit_one)
  · intro A; apply A.mul_right_cancel; rw [one_mul,← pow_succ,Nat.sub_add_cancel hn.le]
    exact ((Nat.isCarmichaelNumber_iff_zmod n).mp c).2.2 _

private lemma count {n : ℕ} (c : n.IsCarmichaelNumber) :
    ((Ico 1 n).filter (fun a : ℕ ↦ ¬a^(n-1) ≡ 1 [MOD n])).card = n-1-n.totient := by
  simp_rw [base_eq c]; have hn := c.1
  have E : (Ico 1 n).filter (fun a ↦ a.Coprime n)=(range n).filter (fun a ↦ n.Coprime a) := by
    ext a; simp only [mem_filter,mem_Ico,mem_range,Nat.coprime_comm (m:=n)]
    constructor
    · rintro ⟨⟨_,b⟩,c⟩; exact ⟨b,c⟩
    · rintro ⟨b,c⟩; refine ⟨⟨?_,b⟩,c⟩; by_contra! A; have : a=0 := by omega
      subst a; exact (by simpa using (show n≠1 by omega) : ¬Nat.Coprime n 0) c
  have H := card_filter_add_card_filter_not (s:=Ico 1 n) (fun a ↦ a.Coprime n)
  rw [E,← Nat.totient_eq_card_coprime,Nat.card_Ico] at H; omega

/-- **The exact nonzero Fermat-witness count for 13079177569.**
For $n=13079177569$ a base in $1,\ldots,n-1$ witnesses compositeness exactly when it is
not coprime to $n$. Here $n=1297\cdot2593\cdot3889$ is a Carmichael number and there are exactly
$18483552$ such bases; the factorization and this count are derived here.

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
  have F : n=1297*2593*3889 := hn ▸ fac
  have exactCount := count C
  have T : n.totient=13060694016 := hn ▸ tot
  rw [T] at exactCount
  have E : n-1-13060694016=18483552 := by omega
  rw [E] at exactCount
  have charac (n : ℕ) (c : n.IsCarmichaelNumber) (a : ℕ) :
      (¬a^(n-1) ≡ 1 [MOD n]) ↔ ¬a.Coprime n := not_congr (base_eq c a)
  exact ⟨F,C,charac n C,exactCount⟩

end MetaMathlibExt
