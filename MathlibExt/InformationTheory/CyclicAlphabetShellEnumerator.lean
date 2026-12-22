/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Distance shells over cyclic alphabets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. Vadhan counts Hamming balls for
aligned substitutions. The distance here charges circular symbol displacements, so the even
antipode must not be counted twice.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicAlphabetShellEnumerator
open Finset

/-- **Multiplicity of a single circular displacement length.** For a positive alphabet
size, a strict interior positive length below half a revolution has two orientations. The
zero displacement has one; so does an exact half revolution when the modulus is even.
Lengths beyond the half revolution are not possible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. These definitions (relative
Hamming distance, open Hamming balls and their size) are motivation only; this Lee-distance
multiplicity is defined here.
-/
def ways (q k : ℕ) := if 2*k>q then 0 else if k=0 ∨ 2*k=q then 1 else 2

/-- **Count residues at each Lee weight.** In the finite cyclic alphabet, the shortest
absolute representative gives exactly the one-symbol multiplicities above. In particular
an even-modulus antipode is not counted once for each sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. The source counts finite-alphabet
Hamming balls. Here different nonzero displacements can have different costs. -/
theorem oneShell (q : ℕ) [NeZero q] (k : ℕ) :
    #{x : ZMod q | x.valMinAbs.natAbs=k}=ways q k := by
  classical
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases big : q<2*k
  · have no (x : ZMod q) : x.valMinAbs.natAbs ≠ k := by have h := ZMod.natAbs_valMinAbs_le x; omega
    simp [no,ways,big]
  have lt : k<q := by omega
  let a : ZMod q := k
  have wa : a.valMinAbs.natAbs=k := by rw [show a.valMinAbs=(k:ℤ) from
      ZMod.valMinAbs_natCast_of_le_half (by omega)]; simp
  have set : univ.filter (fun x : ZMod q ↦ x.valMinAbs.natAbs=k)={a,-a} := by
    ext x; rw [mem_filter,mem_insert,mem_singleton,← wa,
      ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]; simp
  have tie : a= -a ↔ k=0 ∨ 2*k=q := by
    have va : a.val=k := ZMod.val_natCast_of_lt lt
    constructor
    · intro eq; by_cases z : k=0
      · exact Or.inl z
      · have nz : a ≠ 0 := by intro e; rw [e,ZMod.val_zero] at va; omega
        have e := congrArg ZMod.val eq
        rw [ZMod.neg_val a,ite_eq_right nz,va] at e; omega
    · rintro (z|h)
      · simp [a,z]
      · apply ZMod.val_injective; have nz : a ≠ 0 := by intro e; rw [e,ZMod.val_zero] at va; omega
        rw [ZMod.neg_val a,ite_eq_right nz,va]; omega
  rw [set]; by_cases h : a= -a
  · rw [insert_eq_of_mem (mem_singleton.mpr h),card_singleton]; simp [ways,big,tie.mp h]
  · rw [card_insert_of_notMem (by simpa using h),card_singleton]; simp [ways,big,mt tie.mpr h]

/-- **Exact Lee-weight shell count.** For a positive alphabet size $q$, `shell q n W` is the
number of vectors $x$ of length $n$ with entries in $\mathbb Z/q\mathbb Z$ such that the absolute
values of the absolutely least representatives of the entries sum to exactly $W$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. These definitions (relative
Hamming distance, open Hamming balls and their size) are motivation only; this exact Lee
shell count is defined here. -/
def shell (q : ℕ) [NeZero q] (n W : ℕ) := #{x : Fin n → ZMod q | (∑ i,(x i).valMinAbs.natAbs)=W}

/-- **Append one cyclic symbol.** For a positive alphabet size $q$ and all $n, W$,
`shell q (n+1) W` equals the sum over $k = 0, \dots, \lfloor q/2 \rfloor$ of `ways q k` times
`shell q n (W - k)`, where a term with $k > W$ contributes zero (so no truncated natural
subtraction enters the sum).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. These definitions (relative
Hamming distance, open Hamming balls and their size) are motivation only; this recurrence for
exact Lee shells is derived here. -/
theorem recur (q : ℕ) [NeZero q] (n W : ℕ) :
    shell q (n+1) W=∑ k ∈ range (q/2+1),ways q k*(if k ≤ W then shell q n (W-k) else 0) := by
  classical
  unfold shell; simp only [card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ ZMod q)),Fintype.sum_prod_type]
  let g := fun k ↦ if k ≤ W then shell q n (W-k) else 0
  have row (a : ZMod q) : (∑ v : Fin n → ZMod q,
      if (∑ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ ZMod q) a v i).valMinAbs.natAbs)=W
        then 1 else 0)=g a.valMinAbs.natAbs := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]; by_cases h : a.valMinAbs.natAbs ≤ W
    · simp only [g,ite_eq_left h,shell,card_filter]; apply sum_congr rfl; intro v _
      split_ifs <;> omega
    · simp only [g,ite_eq_right h]; apply sum_eq_zero; intro v _; apply ite_eq_right; omega
  change (∑ a : ZMod q, ∑ v : Fin n → ZMod q,
      if (∑ i,(Fin.cons (α := fun _ : Fin (n+1) ↦ ZMod q) a v i).valMinAbs.natAbs)=W
        then 1 else 0)=_
  simp_rw [row]
  have maps : Set.MapsTo (fun a : ZMod q ↦ a.valMinAbs.natAbs) ↑(univ : Finset (ZMod q))
      ↑(range (q/2+1)) := fun a _ ↦ mem_range.mpr (Nat.lt_succ_of_le (ZMod.natAbs_valMinAbs_le a))
  rw [← sum_fiberwise_of_maps_to maps]; apply sum_congr rfl; intro k _
  rw [sum_eq_card_nsmul (b := g k) (fun a ha ↦ congrArg g (mem_filter.mp ha).2),oneShell]
  simp only [nsmul_eq_mul,Nat.cast_id,g,shell,card_filter]

end MathlibExt.InformationTheory.CyclicAlphabetShellEnumerator
