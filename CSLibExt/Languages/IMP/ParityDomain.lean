/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.AbstractInterpreter
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Set.NAry
public import Mathlib.Data.Set.Lattice.Image

/-!
# The parity domain for IMP

The parity domain as a value domain for the generic abstract interpreter of
`CSLibExt.Languages.IMP.AbstractInterpreter`.

* **Domain.** A parity value is a set of Booleans, read through `Nat.bodd` (`true` means odd).
  Its four subsets form the parity lattice: `⊥`, even, odd and `⊤`.
* **Galois connection.** Abstraction and concretization are image and preimage under `Nat.bodd`,
  which form a Galois connection by `Set.image_preimage`.
* **Operations.** Abstract addition and multiplication act on parities by `^^` and `&&`.
* **Subtraction.** IMP subtraction is truncated, so `paritySub` adds `false` (even, for the value
  `0`) whenever both arguments are nonempty.

Analyses with this domain inherit the scope of the generic interpreter: no iteration strategy and
no framework over control-flow graphs. The sign domain of `CSLibExt.Languages.SignDomain`, over
the integers, is not used.

## References

* T. Nipkow, G. Klein, *Concrete Semantics*, Springer, 2014, Section 13.4, where the parity
  domain abstracts integers and subtraction is not truncated.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.IMP.Abstract

/-- Abstract truncated subtraction of parities: the parities `p ^^ q` for `p ∈ a` and `q ∈ b`,
together with `false` (even, for the value `0` of a truncated difference) when both `a` and `b`
are nonempty. -/
def paritySub (a b : Set Bool) : Set Bool :=
  Set.image2 (· ^^ ·) a b ∪ Set.image2 (fun _ _ => false) a b

/-- If `Nat.bodd m ∈ a` and `Nat.bodd n ∈ b`, then the parity of `m + n` lies in
`Set.image2 (· ^^ ·) a b`. -/
theorem bodd_add_mem_image2 {a b : Set Bool} {m n : Nat} (hm : Nat.bodd m ∈ a)
    (hn : Nat.bodd n ∈ b) : Nat.bodd (m + n) ∈ Set.image2 (· ^^ ·) a b := by
  rw [Nat.bodd_add]
  exact Set.mem_image2_of_mem hm hn

/-- If `Nat.bodd m ∈ a` and `Nat.bodd n ∈ b`, then the parity of the truncated difference
`m - n` lies in `paritySub a b`. -/
theorem bodd_sub_mem_paritySub {a b : Set Bool} {m n : Nat} (hm : Nat.bodd m ∈ a)
    (hn : Nat.bodd n ∈ b) : Nat.bodd (m - n) ∈ paritySub a b := by
  rw [paritySub]
  rcases le_or_gt n m with h | h
  · left
    have hb : Nat.bodd m = (Nat.bodd (m - n) ^^ Nat.bodd n) := by
      rw [← Nat.bodd_add, Nat.sub_add_cancel h]
    have hsub : Nat.bodd (m - n) = (Nat.bodd m ^^ Nat.bodd n) := by
      rw [hb]
      cases Nat.bodd (m - n) <;> cases Nat.bodd n <;> rfl
    rw [hsub]
    exact Set.mem_image2_of_mem hm hn
  · right
    rw [Nat.sub_eq_zero_of_le h.le]
    exact ⟨Nat.bodd m, hm, Nat.bodd n, hn, rfl⟩

/-- If `Nat.bodd m ∈ a` and `Nat.bodd n ∈ b`, then the parity of `m * n` lies in
`Set.image2 (· && ·) a b`. -/
theorem bodd_mul_mem_image2 {a b : Set Bool} {m n : Nat} (hm : Nat.bodd m ∈ a)
    (hn : Nat.bodd n ∈ b) : Nat.bodd (m * n) ∈ Set.image2 (· && ·) a b := by
  rw [Nat.bodd_mul]
  exact Set.mem_image2_of_mem hm hn

/-- The parity domain: sets of parities, related to sets of natural numbers by image and
preimage under `Nat.bodd`, with addition by `^^`, multiplication by `&&` and truncated
subtraction by `paritySub`. -/
def parity : ValueDomain (Set Bool) where
  alpha := Set.image Nat.bodd
  gamma := Set.preimage Nat.bodd
  gc := Set.image_preimage
  gamma_bot := Set.preimage_empty
  const n := {Nat.bodd n}
  add a b := Set.image2 (· ^^ ·) a b
  sub := paritySub
  mul a b := Set.image2 (· && ·) a b
  add_mono h h' := Set.image2_subset h h'
  sub_mono h h' := Set.union_subset_union (Set.image2_subset h h') (Set.image2_subset h h')
  mul_mono h h' := Set.image2_subset h h'
  const_mem _ := rfl
  add_mem := fun {a b m n} hm hn => bodd_add_mem_image2 (a := a) (b := b) (m := m) (n := n) hm hn
  sub_mem := fun {a b m n} hm hn =>
    bodd_sub_mem_paritySub (a := a) (b := b) (m := m) (n := n) hm hn
  mul_mem := fun {a b m n} hm hn => bodd_mul_mem_image2 (a := a) (b := b) (m := m) (n := n) hm hn

end Cslib.IMP.Abstract
