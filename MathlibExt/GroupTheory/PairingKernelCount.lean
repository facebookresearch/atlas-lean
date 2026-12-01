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
# The kernels of a pairing into `ℚ/ℤ`, by counting

Let `P : M →+ N →+ ℚ/ℤ` be a pairing of abelian groups, with `ℚ/ℤ` realized as
`AddCircle (1 : ℚ)`, and let `DM ≤ M` and `DN ≤ N` be subgroups with `N ⧸ DN` finite. If the
left kernel `P.ker` lies in `DM`, if `DN` lies in the right kernel `P.flip.ker`, and if
`Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)`, then the right kernel is `DN`
(`AddMonoidHom.ker_flip_eq_of_natCard_le`) and the left kernel is `DM`
(`AddMonoidHom.ker_eq_of_natCard_le`).

Write `R` for the right kernel. The pairing induces an injection of `M ⧸ P.ker` into the
homomorphisms `N ⧸ R →+ ℚ/ℤ`, a finite group with at most `Nat.card (N ⧸ R)` elements
(`AddCircle.natCard_addMonoidHom_le`). So `P.ker` has finite index, and
`DM.index ≤ P.ker.index ≤ R.index ≤ DN.index ≤ DM.index`: the first and third inequalities hold
as `P.ker ≤ DM` and `DN ≤ R`, the last one is the cardinality hypothesis. All these indices are
equal, and a subgroup of finite index contained in a subgroup of the same index equals it.

This is the counting argument that ends J. S. Milne's proof that the right kernel of the
Cassels–Tate pairing is the divisible subgroup (*Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Theorem 6.13(a) (p. 82) and its proof (pp. 88–89); printed page numbers), with `M`
and `N` the `m`-primary parts of the Shafarevich–Tate groups of an abelian variety and of its
dual, and `DM`, `DN` their divisible subgroups.
-/

set_option autoImplicit false

namespace AddMonoidHom

-- Homomorphisms from a finite abelian group to `ℚ/ℤ` form a finite group: they take values in
-- the `n`-torsion of `ℚ/ℤ`, `n` the order of the group, which is finite.
private lemma finite_addMonoidHom_addCircle (X : Type*) [AddCommGroup X] [Finite X] :
    Finite (X →+ AddCircle (1 : ℚ)) := by
  have hn : 0 < Nat.card X := Nat.card_pos
  have hT := (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype
  refine Finite.of_injective
    (fun f : X →+ AddCircle (1 : ℚ) => fun y =>
      (⟨f y, by simp [← map_nsmul, card_nsmul_eq_zero']⟩ :
        {u : AddCircle (1 : ℚ) | Nat.card X • u = 0})) ?_
  intro f g h
  ext y
  exact congrArg Subtype.val (congrFun h y)

-- A subgroup of finite index contained in another one, with index at most the other's, equals it.
private lemma eq_of_le_of_index_le {G : Type*} [AddGroup G] {H K : AddSubgroup G}
    [H.FiniteIndex] (hHK : H ≤ K) (hidx : H.index ≤ K.index) : H = K :=
  (lt_or_eq_of_le hHK).resolve_left fun hlt =>
    absurd (AddSubgroup.index_strictAnti hlt) (not_lt.mpr hidx)

-- The counting argument. With `R` the right kernel, `P` induces an injection of `M ⧸ P.ker`
-- into the finite group `N ⧸ R →+ ℚ/ℤ`, so `DM.index ≤ P.ker.index ≤ R.index ≤ DN.index`, and
-- `DN.index ≤ DM.index` by `hcard`.
private lemma ker_eq_and_ker_flip_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : M →+ N →+ AddCircle (1 : ℚ)) {DM : AddSubgroup M} {DN : AddSubgroup N}
    [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM) (hDN : DN ≤ P.flip.ker)
    (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) : P.ker = DM ∧ P.flip.ker = DN := by
  set R : AddSubgroup N := P.flip.ker
  have : DN.FiniteIndex := ⟨AddSubgroup.index_ne_zero_of_finite⟩
  have : R.FiniteIndex := AddSubgroup.finiteIndex_of_le hDN
  have := finite_addMonoidHom_addCircle (N ⧸ R)
  -- `P` induces `A : M →+ (N ⧸ R →+ ℚ/ℤ)`, with the same kernel as `P`.
  let A : M →+ (N ⧸ R →+ AddCircle (1 : ℚ)) :=
    { toFun := fun a => QuotientAddGroup.lift R (P a) fun x hx => by
        simpa using DFunLike.congr_fun hx a
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hA : A.ker = P.ker := by
    ext a
    simp only [mem_ker]
    constructor
    · intro h
      ext a'
      simpa [A] using DFunLike.congr_fun h (a' : N ⧸ R)
    · intro h
      ext x
      simp [A, h]
  have : Finite (M ⧸ A.ker) := Finite.of_injective _ (QuotientAddGroup.kerLift_injective A)
  have hAfin : A.ker.FiniteIndex := ⟨AddSubgroup.index_ne_zero_of_finite⟩
  have : P.ker.FiniteIndex := hA ▸ hAfin
  have h1 : DM.index ≤ P.ker.index := AddSubgroup.index_antitone hDM
  have h2 : P.ker.index ≤ R.index := by
    rw [← hA, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    calc Nat.card (M ⧸ A.ker) ≤ Nat.card (N ⧸ R →+ AddCircle (1 : ℚ)) :=
          Nat.card_le_card_of_injective _ (QuotientAddGroup.kerLift_injective A)
      _ ≤ Nat.card (N ⧸ R) := AddCircle.natCard_addMonoidHom_le (N ⧸ R)
  have h3 : R.index ≤ DN.index := AddSubgroup.index_antitone hDN
  have h4 : DN.index ≤ DM.index := by
    rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    exact hcard
  exact ⟨eq_of_le_of_index_le hDM (h2.trans (h3.trans h4)),
    (eq_of_le_of_index_le hDN (h4.trans (h1.trans h2))).symm⟩

/-- **Right kernel of a pairing into $\mathbb{Q}/\mathbb{Z}$, by counting.** Let
`P : M →+ N →+ AddCircle (1 : ℚ)` be a biadditive pairing of abelian groups $M$ and $N$ with
values in $\mathbb{Q}/\mathbb{Z}$, and let $D_M \le M$ and $D_N \le N$ be subgroups with
$N/D_N$ finite. Suppose that the left kernel of $P$, the set of $a \in M$ with $P(a, a') = 0$ for
all $a' \in N$, lies in $D_M$, that $D_N$ lies in the right kernel of $P$, the set of $a' \in N$
with $P(a, a') = 0$ for all $a \in M$, and that $\#(N/D_N) \le \#(M/D_M)$, both counted with
`Nat.card`. Then the right kernel of $P$ equals $D_N$. -/
public theorem ker_flip_eq_of_natCard_le {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : M →+ N →+ AddCircle (1 : ℚ)) {DM : AddSubgroup M} {DN : AddSubgroup N}
    [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM) (hDN : DN ≤ P.flip.ker)
    (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) : P.flip.ker = DN :=
  (ker_eq_and_ker_flip_eq P hDM hDN hcard).2

/-- **Left kernel of a pairing into $\mathbb{Q}/\mathbb{Z}$, by counting.** Let
`P : M →+ N →+ AddCircle (1 : ℚ)` be a biadditive pairing of abelian groups $M$ and $N$ with
values in $\mathbb{Q}/\mathbb{Z}$, and let $D_M \le M$ and $D_N \le N$ be subgroups with
$N/D_N$ finite. Suppose that the left kernel of $P$, the set of $a \in M$ with $P(a, a') = 0$ for
all $a' \in N$, lies in $D_M$, that $D_N$ lies in the right kernel of $P$, the set of $a' \in N$
with $P(a, a') = 0$ for all $a \in M$, and that $\#(N/D_N) \le \#(M/D_M)$, both counted with
`Nat.card`. Then the left kernel of $P$ equals $D_M$; in particular $P$ vanishes on
$D_M \times N$. -/
public theorem ker_eq_of_natCard_le {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : M →+ N →+ AddCircle (1 : ℚ)) {DM : AddSubgroup M} {DN : AddSubgroup N}
    [Finite (N ⧸ DN)] (hDM : P.ker ≤ DM) (hDN : DN ≤ P.flip.ker)
    (hcard : Nat.card (N ⧸ DN) ≤ Nat.card (M ⧸ DM)) : P.ker = DM :=
  (ker_eq_and_ker_flip_eq P hDM hDN hcard).1

end AddMonoidHom
