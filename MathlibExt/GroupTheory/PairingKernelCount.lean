/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.GroupTheory.FiniteAbelian.RatCircleDual

/-!
# The right kernel of a pairing into `ℚ/ℤ`, by counting

Let `P : M →+ N →+ ℚ/ℤ` be a pairing of abelian groups, with `ℚ/ℤ` realized as
`AddCircle (1 : ℚ)`, and let `DM ≤ M` and `DN ≤ N` be subgroups with finite quotients. If the
left kernel of `P` lies in `DM`, if `P` vanishes on `DM × N` and on `M × DN`, and if
`Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)`, then the right kernel of `P` lies in `DN`.

Write `R` for the right kernel, which contains `DN`. The pairing induces an injection of
`M ⧸ DM` into the homomorphisms `N ⧸ R →+ ℚ/ℤ`, a finite group with at most `Nat.card (N ⧸ R)`
elements (`AddCircle.natCard_addMonoidHom_le`). So the index of `DN` is at most that of `R`,
and as `DN ≤ R` the two subgroups are equal.

This is the counting argument that ends J. S. Milne's proof that the right kernel of the
Cassels–Tate pairing is the divisible subgroup (*Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Theorem 6.13(a) (p. 82) and its proof (pp. 88–89); printed page numbers), with `M`
and `N` the `m`-primary parts of the Shafarevich–Tate groups of an abelian variety and of its
dual, and `DM`, `DN` their divisible subgroups.
-/

set_option autoImplicit false

namespace AddMonoidHom

/-- **Right kernel of a pairing into $\mathbb{Q}/\mathbb{Z}$, by counting.** Let
`P : M →+ N →+ AddCircle (1 : ℚ)` be a biadditive pairing of abelian groups $M$ and $N$ with
values in $\mathbb{Q}/\mathbb{Z}$, and let $D_M \le M$ and $D_N \le N$ be subgroups with finite
quotients $M/D_M$ and $N/D_N$. Suppose that every $a \in M$ with $P(a, a') = 0$ for all
$a' \in N$ lies in $D_M$, that $P(a, a') = 0$ whenever $a \in D_M$ or $a' \in D_N$, and that
$\#(N/D_N) \le \#(M/D_M)$, both counted with `Nat.card`. Then every $a' \in N$ with
$P(a, a') = 0$ for all $a \in M$ lies in $D_N$. -/
public theorem mem_of_rightKernel_of_natCard_le {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (P : M →+ N →+ AddCircle (1 : ℚ)) (DM : AddSubgroup M)
    (DN : AddSubgroup N) [Finite (M ⧸ DM)] [Finite (N ⧸ DN)]
    (hleft : ∀ a, (∀ a', P a a' = 0) → a ∈ DM) (hkillM : ∀ a ∈ DM, ∀ a', P a a' = 0)
    (hkillN : ∀ a' ∈ DN, ∀ a, P a a' = 0)
    (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) :
    ∀ a', (∀ a, P a a' = 0) → a' ∈ DN := by
  classical
  -- The right kernel `R` of `P` contains `DN`, so it has finite index too.
  let R : AddSubgroup N := P.flip.ker
  have hDNR : DN ≤ R := fun a' ha' => AddMonoidHom.ext fun a => hkillN a' ha' a
  have : DN.FiniteIndex := ⟨AddSubgroup.index_ne_zero_of_finite⟩
  have : R.FiniteIndex := AddSubgroup.finiteIndex_of_le hDNR
  have : Finite (N ⧸ R) := inferInstance
  -- Homomorphisms from a finite group to `ℚ/ℤ` take values in the `n`-torsion, `n` the order of
  -- the group, which is finite; so they form a finite group.
  have hfin : Finite (N ⧸ R →+ AddCircle (1 : ℚ)) := by
    have hn : 0 < Nat.card (N ⧸ R) := Nat.card_pos
    have hT := (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype
    refine Finite.of_injective
      (fun f : N ⧸ R →+ AddCircle (1 : ℚ) => fun y =>
        (⟨f y, by simp [← map_nsmul, card_nsmul_eq_zero']⟩ :
          {u : AddCircle (1 : ℚ) | Nat.card (N ⧸ R) • u = 0})) ?_
    intro f g h
    ext y
    exact congrArg Subtype.val (congrFun h y)
  -- `P` induces a homomorphism `M ⧸ DM → (N ⧸ R →+ ℚ/ℤ)`, injective by the left-kernel hypothesis.
  let A : M →+ (N ⧸ R →+ AddCircle (1 : ℚ)) :=
    { toFun := fun a => QuotientAddGroup.lift R (P a) fun x hx => by
        simpa using DFunLike.congr_fun hx a
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  let α : M ⧸ DM →+ (N ⧸ R →+ AddCircle (1 : ℚ)) :=
    QuotientAddGroup.lift DM A fun a ha => by
      ext x
      simpa [A] using hkillM a ha x
  have hα : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      refine (QuotientAddGroup.eq_zero_iff a).mpr (hleft a fun a' => ?_)
      simpa [A] using DFunLike.congr_fun (show A a = 0 from hq) (a' : N ⧸ R)
  have hle : DN.index ≤ R.index := by
    rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    calc Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM) := hcard
      _ ≤ Nat.card (N ⧸ R →+ AddCircle (1 : ℚ)) := Nat.card_le_card_of_injective α hα
      _ ≤ Nat.card (N ⧸ R) := AddCircle.natCard_addMonoidHom_le (N ⧸ R)
  -- A strictly larger subgroup than `DN` would have strictly smaller index.
  intro a' ha'
  by_contra hmem
  have hlt : DN < R := lt_of_le_of_ne hDNR fun h => hmem (h ▸ AddMonoidHom.ext ha')
  exact absurd (AddSubgroup.index_strictAnti hlt) (not_lt.mpr hle)

end AddMonoidHom
