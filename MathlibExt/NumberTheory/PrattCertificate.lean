/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Associated

/-!
# Recursive Pratt primality certificates

## References

* S. Wimmer and L. Noschinski, *A Formalization of Pratt's Primality Certificates*, §§1–3.
-/

namespace Nat

/-- **Pratt certificate tree.** A node for a natural number $n>1$ carries a residue $a$ modulo $n$
and a finite list of natural numbers whose product is $n-1$. It requires $a^{n-1}=1$ modulo $n$.
For every entry $q$ of the list it requires both $a^{(n-1)/q}\ne 1$ modulo $n$ and a Pratt
certificate for $q$. No node assumes primality of its factors. At $n=2$ the list can be empty.

Source: S. Wimmer and L. Noschinski, [*A Formalization of Pratt's Primality Certificates*](https://www.isa-afp.org/browser_info/devel/AFP/Pratt_Certificate/document.pdf), §1, pp. 1–2. The factor steps and their subproofs are grouped in a tree rather than a list of inferences. -/
public inductive PrattCertificate : ℕ → Type where
  | node (n : ℕ) (hn : 1 < n) (a : ZMod n) (factors : List ℕ)
      (product : factors.prod = n - 1) (fermat : a ^ (n - 1) = 1)
      (proper : ∀ q ∈ factors, a ^ ((n - 1) / q) ≠ 1)
      (children : ∀ q ∈ factors, PrattCertificate q) : PrattCertificate n

private lemma prime_of_tree {n : ℕ} (c : PrattCertificate n) : n.Prime := by
  induction c with
  | node n _ a fs hprod hfull hproper _ ih =>
    apply lucas_primality n a hfull
    intro p hp hd
    rw [← hprod] at hd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_multiset_dvd (s := (fs : Multiset ℕ)) hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (ih q hq)).mp hpq
    exact hproper _ hq

/-- **Soundness and completeness of Pratt certificates.** A natural number $n$ is prime if and
only if it admits a finite Pratt certificate. The assertion concerns existence, not a bound on
the size of the certificate or the time needed to find it.

Source: S. Wimmer and L. Noschinski, [*A Formalization of Pratt's Primality Certificates*](https://www.isa-afp.org/browser_info/devel/AFP/Pratt_Certificate/document.pdf), §§2–3, soundness and completeness. -/
public theorem prime_iff_nonempty_prattCertificate (n : ℕ) :
    n.Prime ↔ Nonempty (PrattCertificate n) := by
  refine ⟨?_, fun ⟨c⟩ => prime_of_tree c⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨a, hf, hd⟩ := reverse_lucas_primality n hn
    have hpos := Nat.sub_pos_of_lt hn.one_lt
    refine ⟨.node n hn.one_lt a (n - 1).primeFactorsList (Nat.prod_primeFactorsList hpos.ne') hf
      (fun q hq => hd _ (prime_of_mem_primeFactorsList hq) (dvd_of_mem_primeFactorsList hq)) ?_⟩
    intro q hq
    have hle := le_of_dvd hpos (dvd_of_mem_primeFactorsList hq)
    exact Classical.choice (ih q (by omega) (prime_of_mem_primeFactorsList hq))

end Nat
