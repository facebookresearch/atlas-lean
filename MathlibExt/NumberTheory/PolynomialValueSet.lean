/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card

/-!
# Distinct polynomial values modulo a composite number

## References

* K. Conrad, *The Chinese remainder theorem*, §4, Theorems 4.5 and 4.12.
-/

namespace Polynomial

/-- **Polynomial value counts for coprime natural moduli.**
Let $f \in \mathbb{Z}[X]$ and let $m,n \in \mathbb{N}$ be coprime. For $d \in \mathbb{N}$, let
$V_f(d)$ be the natural cardinality of the image of $f$ in $\mathbb{Z}/d\mathbb{Z}$. Here
$\mathbb{Z}/0\mathbb{Z}$ means $\mathbb{Z}$, and the natural cardinality of an infinite set is $0$.
Then $V_f(mn) = V_f(m)V_f(n)$.

Source: [K. Conrad, *The Chinese remainder theorem*
(§4, Theorems 4.5 and 4.12, pp. 6–7)][conradchineseremainder].
Theorem 4.5 treats squares at positive moduli, and Theorem 4.12 gives prime-power multiplicativity
for polynomial value counts at moduli at least $2$. The two-factor formula for arbitrary $f$,
including modulus zero, is derived here from the ring Chinese remainder theorem. -/
public theorem ncard_values_crt_of_coprime (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    (Set.range (fun x : ZMod (m*n) => f.aeval x)).ncard =
      (Set.range (fun x : ZMod m => f.aeval x)).ncard *
        (Set.range (fun x : ZMod n => f.aeval x)).ncard := by
  let e := (ZMod.chineseRemainder h).toIntAlgEquiv
  let S (d : ℕ) := Set.range (fun x : ZMod d => f.aeval x)
  change Nat.card (S _) = Nat.card (S m) * Nat.card (S n)
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv (p := fun x => x ∈ S (m*n))
    (q := fun y => y.1 ∈ S m ∧ y.2 ∈ S n) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun x => x ∈ S m) (q := fun y => y ∈ S n))
  intro x
  constructor
  · rintro ⟨b, rfl⟩
    have he := (aeval_prod_apply (e b) f).symm.trans (aeval_algHom_apply e b f)
    exact ⟨⟨(e b).1, congrArg Prod.fst he⟩, ⟨(e b).2, congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨e.symm (b,c), e.injective ?_⟩
    rw [← aeval_algHom_apply, e.apply_symm_apply, aeval_prod_apply]; exact Prod.ext hb hc

/-- **Polynomial value sets under the Chinese remainder theorem.** For an integer polynomial
$f$, the number of distinct values it takes modulo a product of coprime positive moduli is the
product of the two value-set sizes. This counts each image point once, not each root.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf), §4, Theorem 4.12, p. 7, with the two-modulus proof illustrated in Theorem 4.5, p. 6. -/
public theorem ncard_values_crt (f : ℤ[X]) {m n : ℕ} (_hm : m ≠ 0) (_hn : n ≠ 0)
    (h : m.Coprime n) :
    (Set.range (fun x : ZMod (m*n) => f.aeval x)).ncard =
      (Set.range (fun x : ZMod m => f.aeval x)).ncard *
        (Set.range (fun x : ZMod n => f.aeval x)).ncard :=
  ncard_values_crt_of_coprime f h

/-- **Prime-power factorization of a polynomial value count.** For $m>0$, the number of
distinct values of $f\in\mathbb Z[X]$ on residues modulo $m$ is the product of its image sizes
modulo the exact prime powers dividing $m$.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf), §4, Theorem 4.12, p. 7. -/
public theorem ncard_values_prime_powers (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0) :
    (Set.range (fun x : ZMod m => f.aeval x)).ncard =
      ∏ p : m.primeFactors,
        (Set.range (fun x : ZMod (p ^ m.factorization p) => f.aeval x)).ncard := by
  let e := (ZMod.equivPi m hm).toIntAlgEquiv
  let S (d : ℕ) := Set.range (fun x : ZMod d => f.aeval x)
  change Nat.card (S m) = ∏ p : m.primeFactors, Nat.card (S (p ^ m.factorization p))
  rw [← Nat.card_pi]
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv (p := fun x => x ∈ S m)
    (q := fun y => ∀ p : m.primeFactors, y p ∈ S (p ^ m.factorization p)) ?_).trans
    (Equiv.subtypePiEquivPi (p := fun (p : m.primeFactors) x => x ∈ S (p ^ m.factorization p)))
  intro x
  constructor
  · rintro ⟨b, rfl⟩ p
    exact ⟨e b p, (aeval_pi_apply₂ (e b) f p).symm.trans
      (congrFun (aeval_algHom_apply e b f) p)⟩
  · intro h
    choose b hb using h
    refine ⟨e.symm b, e.injective ?_⟩
    rw [← aeval_algHom_apply, e.apply_symm_apply, aeval_pi_apply]; exact funext hb

end Polynomial
