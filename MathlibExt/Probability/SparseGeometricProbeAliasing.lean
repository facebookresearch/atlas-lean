/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Aliasing in deterministic geometric identity probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and the univariate identity test, p. 14. Vadhan bounds error of random
evaluations. This deterministic sparse probe criterion instead uses the Vandermonde identity on
the distinct base powers.
-/

@[expose] public section
namespace MathlibExt.Probability.SparseGeometricProbeAliasing
open Finset Matrix
variable {I F : Type*} [Fintype I] [Field F]

/-- **Evaluation on a geometric schedule.** Interpret a coefficient list as a sum of
monomials with the displayed natural exponents. Probe it at the $k$-th power of a chosen
field element. Entries may repeat exponents, and distinct exponents may produce the same
base power over a finite field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and the univariate identity test, p. 14. The univariate identity test in the
source samples a field point. This deterministic sequence of evaluations is local. -/
def probe (g : F) (e : I → ℕ) (c : I → F) (k : ℕ) := ∑ i,c i*(g^k)^(e i)

/-- **Class coefficient.** Add the coefficients of all entries bearing one label. In the
probe criterion each label stands for one distinct base power; cancellation inside a class
is possible even when every listed coefficient is nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and the univariate identity test, p. 14. The book counts roots for a general
polynomial. This grouping tracks which terms the chosen probing schedule can distinguish. -/
def grouped {m : ℕ} (label : I → Fin m) (c : I → F) (j : Fin m) := ∑ i with label i=j,c i

/-- **Finite probes identify all visible coefficient sums.** Over a field, label the
entries of a finite sparse list by $m$ distinct field nodes so that entry $i$ has base power
$g^{e_i}$ equal to the node of its label. Two coefficient lists agree on their first $m$
geometric probes iff their class sums agree, and then they agree on every subsequent probe.
Unused labels are harmless. Taking exactly the occupied nodes gives the stated bound in
terms of the number of distinct base powers, not the largest exponent. This says nothing
about equality at field points outside the probing schedule when there are aliases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and the univariate identity test, p. 14. Lemma 2.4 bounds the failure chance of a
random identity probe. The exact alias criterion here uses invertibility of the Vandermonde
matrix instead. -/
theorem identify {m : ℕ} (g : F) (e : I → ℕ) (label : I → Fin m) (v : Fin m → F)
    (distinct : Function.Injective v) (link : ∀ i, g ^ e i = v (label i)) (c d : I → F) :
    ((∀ k : Fin m, probe g e c k.val=probe g e d k.val) ↔ grouped label c=grouped label d) ∧
      ((∀ k : Fin m, probe g e c k.val=probe g e d k.val) ↔
        ∀ k : ℕ, probe g e c k=probe g e d k) := by
  have expand (w : I → F) (k : ℕ) : probe g e w k=∑ j,grouped label w j*(v j)^k := by
    unfold probe; rw [← sum_fiberwise univ label]; apply sum_congr rfl; intro j _
    unfold grouped; rw [sum_mul]; apply sum_congr rfl; intro i hi
    rw [← pow_mul,Nat.mul_comm, pow_mul,link,(mem_filter.mp hi).2]
  have inv : (∀ k : Fin m, probe g e c k.val=probe g e d k.val) ↔
      grouped label c=grouped label d := by
    constructor
    · intro h
      have zero := eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
        (v := fun j ↦ grouped label c j-grouped label d j) (by
        intro k; simp_rw [sub_mul,sum_sub_distrib,← expand]; rw [h,sub_self])
      funext j; exact sub_eq_zero.mp (congrFun zero j)
    · intro h k; rw [expand c,expand d,h]
  refine ⟨inv,⟨?_,fun h k ↦ h k.val⟩⟩; intro h k; rw [expand c,expand d,inv.mp h]

end MathlibExt.Probability.SparseGeometricProbeAliasing
