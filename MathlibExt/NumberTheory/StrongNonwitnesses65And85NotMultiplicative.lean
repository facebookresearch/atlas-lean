/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StrongPseudoprime
public import Mathlib.Data.Finset.Insert
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-! # Two complete strong-nonwitness sets which are not multiplicative -/

namespace MetaMathlibExt

private lemma fixed {n k d : ℕ} (n1 : 1 < n) (np : ¬n.Prime) (o : Odd n)
    (h : n - 1 = 2 ^ k * d) (od : Odd d) (a : ZMod n) :
    IsStrongPseudoprime n a ↔ a^d=1 ∨ ∃ i : Fin k, a^(2^i.val*d)= -1 := by
  have val {u v : ℕ} (E : n-1=2^u*v) (O : Odd v) : (n-1).factorization 2=u := by
    have nv : v≠0 := by intro V; rw [V,mul_zero] at E; omega
    rw [E,Nat.factorization_mul (by positivity) nv,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd O.not_two_dvd_nat,add_zero]
    exact Nat.factorization_pow_self Nat.prime_two
  constructor
  · rintro ⟨_,_,_,u,v,E,O,B⟩; have U := (val E O).symm.trans (val h od); subst u
    have V := Nat.eq_of_mul_eq_mul_left (show 0<2^k by positivity) (E.symm.trans h); subst v
    exact B.imp_right (fun ⟨i,I,H⟩ ↦ ⟨⟨i,I⟩,H⟩)
  · intro B; exact ⟨n1,np,o,k,d,h,od,B.imp_right (fun ⟨i,I⟩ ↦ ⟨i.val,i.isLt,I⟩)⟩

/-- **Strong-test nonwitnesses modulo 65 and 85 are not closed under multiplication.**
For every residue class $a$ modulo $65$ (zero included), $65$ is a strong pseudoprime to the
base $a$ if and only if $a \in \{1, 8, 18, 47, 57, 64\}$; for every residue class $a$ modulo
$85$, $85$ is a strong pseudoprime to the base $a$ if and only if
$a \in \{1, 13, 38, 47, 72, 84\}$. In particular $65$ is a strong pseudoprime to the bases $8$
and $18$ but not to their product $8 \cdot 18 = 14$ modulo $65$, and $85$ is a strong
pseudoprime to the bases $13$ and $38$ but not to their product $13 \cdot 38 = 69$ modulo $85$.

Source: K. Conrad, [*The Miller–Rabin test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/millerrabin.pdf),
Examples 3.1–3.2, p. 5. -/
public theorem strong_nonwitnesses_65_and_85_not_multiplicative :
    (∀ a : ZMod 65, IsStrongPseudoprime 65 a ↔ a ∈ ({1,8,18,47,57,64} : Finset (ZMod 65))) ∧
    (∀ a : ZMod 85, IsStrongPseudoprime 85 a ↔ a ∈ ({1,13,38,47,72,84} : Finset (ZMod 85))) ∧
    IsStrongPseudoprime 65 8 ∧ IsStrongPseudoprime 65 18 ∧ ¬IsStrongPseudoprime 65 (8 * 18) ∧
    (8 * 18 : ZMod 65) = 14 ∧ IsStrongPseudoprime 85 13 ∧ IsStrongPseudoprime 85 38 ∧
    ¬IsStrongPseudoprime 85 (13 * 38) ∧ (13 * 38 : ZMod 85) = 69 := by
  have A := fixed (n:=65) (k:=6) (d:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have B := fixed (n:=85) (k:=2) (d:=21) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp_rw [A,B]; decide +kernel

end MetaMathlibExt
