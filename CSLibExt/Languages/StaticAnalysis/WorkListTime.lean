/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.WorkList
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.KrullDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Running time of the simple work-list algorithm

A finite run of `Step f dep` records the exact states visited, independently of the order in
which nodes are removed. We charge the primitive operations of each loop iteration. To bound the
number of iterations, count the pending nodes plus the remaining strict increases at each node
(as bounded by its coheight), weighted by the number of nodes that its next change could add.

## References

- Anders Møller and Michael I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus
  University, October 15, 2026, §5.3, pp. 60–61 (SimpleWorkListAlgorithm and Exercise 5.20),
  https://cs.au.dk/~amoeller/spa/spa.pdf.
- An earlier ATLAS formalization in `CSLibExt.Languages.StaticAnalysis.WorkList` proves
  termination via the invariant `x ≤ f x`; its `Step` and termination theorem are reused here.
-/

public section

namespace Cslib.StaticAnalysis.WorkList

open Function Order Relation
open scoped BigOperators

variable {ι L : Type*} [DecidableEq ι]

/-- **Charge for one work-list iteration.** On a `Step f dep`, charge one unit each for the
nonempty test and removal, and `k` for evaluating and comparing the constraint and, on a
change, assigning its value. On a change at node `i`, also charge `1 + (dep i).card` to retrieve
and enumerate its dependencies, and one unit for each attempted addition, even for a node already
present. This does not charge initialization, the final empty test or building `dep`. -/
inductive StepCharge [Preorder L] {f : (ι → L) →o (ι → L)} {dep : ι → Finset ι} (k : ℕ) :
    {s t : (ι → L) × Finset ι} → Step f dep s t → ℕ → Prop
  | keep {x : ι → L} {W : Finset ι} {i : ι} (hi : i ∈ W) (heq : f x i = x i) :
      StepCharge k (Step.keep (dep := dep) hi heq) (1 + 1 + k)
  | update {x : ι → L} {W : Finset ι} {i : ι} (hi : i ∈ W) (hne : f x i ≠ x i) :
      StepCharge k (Step.update (dep := dep) hi hne) (1 + 1 + k + (1 + (dep i).card) + (dep i).card)

section Charge

variable [Preorder L] {f : (ι → L) →o (ι → L)} {dep : ι → Finset ι}

private theorem step_charge_exists (k : ℕ) {s t : (ι → L) × Finset ι} (hs : Step f dep s t) :
    ∃ q, StepCharge k hs q := by
  cases hs with
  | keep hi heq => exact ⟨_, .keep hi heq⟩
  | update hi hne => exact ⟨_, .update hi hne⟩

private theorem step_charge_le {k c q : ℕ} (hk : 1 ≤ k) (hdeg : ∀ i, (dep i).card ≤ c)
    {s t : (ι → L) × Finset ι} {hs : Step f dep s t} (hq : StepCharge k hs q) :
    q ≤ (4 + 2 * c) * k := by
  have hmul := Nat.mul_le_mul_left (3 + 2 * c) hk
  rw [Nat.mul_one] at hmul
  rw [show 4 + 2 * c = (3 + 2 * c) + 1 by omega, Nat.add_mul, Nat.one_mul]
  cases hq with
  | keep => omega
  | @update _ _ i => have := hdeg i; omega

end Charge

variable [Fintype ι] [CompleteLattice L] {f : (ι → L) →o (ι → L)} {dep : ι → Finset ι}

private noncomputable def potential (dep : ι → Finset ι) (s : (ι → L) × Finset ι) : ℕ :=
  s.2.card + ∑ i, (dep i).card * (coheight (s.1 i)).toNat

private theorem step_potential (hfin : ∀ a : L, coheight a < ⊤)
    {s t : (ι → L) × Finset ι} (hx : s.1 ≤ f s.1) (hst : Step f dep s t) :
    t.1 ≤ f t.1 ∧ potential dep t + 1 ≤ potential dep s := by
  cases hst with
  | keep hi _ =>
    exact ⟨hx, by simpa [potential, Nat.add_right_comm] using Finset.card_erase_lt_of_mem hi⟩
  | @update x W i hi hne =>
    let y := update x i (f x i)
    have hxy : x ≤ y := le_update_self_iff.mpr (hx i)
    refine ⟨(update_le_iff.mpr ⟨le_rfl, fun j _ => hx j⟩).trans (f.monotone hxy), ?_⟩
    have hdrop := coheight_add_one_le (lt_of_le_of_ne (hx i) hne.symm)
    rw [← ENat.natCast_toNat (hfin (f x i)).ne, ← ENat.natCast_toNat (hfin (x i)).ne] at hdrop
    have hrank : (coheight (f x i)).toNat + 1 ≤ (coheight (x i)).toNat := by exact_mod_cast hdrop
    have hweighted := Nat.mul_le_mul_left (dep i).card hrank
    rw [Nat.mul_add, Nat.mul_one] at hweighted
    have hcard := Finset.card_union_le (W.erase i) (dep i)
    have herase := Finset.card_erase_add_one hi
    have hySum := Finset.sum_erase_add Finset.univ
      (fun j => (dep j).card * (coheight (y j)).toNat) (Finset.mem_univ i)
    have hxSum := Finset.sum_erase_add Finset.univ
      (fun j => (dep j).card * (coheight (x j)).toNat) (Finset.mem_univ i)
    have hsum : ∑ j ∈ Finset.univ.erase i, (dep j).card * (coheight (y j)).toNat =
        ∑ j ∈ Finset.univ.erase i, (dep j).card * (coheight (x j)).toNat := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [y, update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum, show y i = f x i by simp [y]] at hySum
    change (W.erase i ∪ dep i).card + (∑ j, (dep j).card * (coheight (y j)).toNat) + 1 ≤
      W.card + ∑ j, (dep j).card * (coheight (x j)).toNat
    omega

private theorem length_add_potential_le (hfin : ∀ a : L, coheight a < ⊤)
    (r : RelSeries (Set.ofPred (uncurry (Step f dep)))) (hhead : r.head.1 ≤ f r.head.1) :
    r.last.1 ≤ f r.last.1 ∧ r.length + potential dep r.last ≤ potential dep r.head := by
  induction r using RelSeries.inductionOn' with
  | singleton s => simpa using hhead
  | snoc r t hst ih =>
    obtain ⟨hx, hlen⟩ := ih (by simpa using hhead)
    obtain ⟨ht, hpot⟩ := step_potential (t := t) hfin hx hst
    simpa using And.intro ht (show r.length + 1 + potential dep t ≤ potential dep r.head by omega)

/-- **Running time of the simple work-list algorithm.** Let `L` be a complete lattice of height
`h ≥ 1` (counting strict increases, equivalently the coheight of bottom). Let `ι` have `n ≥ 1`
nodes with decidable equality, and let `f` be the monotone combined constraint function.
Suppose `dep i` contains every node whose constraint can change when only `x i` is replaced,
and both `dep i` and the set of nodes whose dependency sets contain `i` have size at most `c`.

Start at `(⊥, univ)`. For every removal order the run terminates, and every finite prefix `r`
has at most `n + h * ∑ i, (dep i).card` iterations. Each iteration has a `StepCharge` at budget
`k ≥ 1`. For any such charges, add `2 * n` (one bottom assignment and one work-list addition
per node) and one final empty-test unit to their sum. This bounds the total time of a complete
run under the primitive-operation caps in `StepCharge` and the stated initialization and final
test charges, without charging the construction of `dep`. The resulting bound, valid for prefixes
with that final unit reserved, is `2 * n + 1 + n * (1 + c * h) * ((4 + 2 * c) * k)`, hence at most
`(3 + (1 + c) * (4 + 2 * c)) * n * h * k`.

(Møller and Schwartzbach, *Static Program Analysis*, §5.3, pp. 60–61, Exercise 5.20.) -/
theorem run_charge_le (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι) (h c k : ℕ)
    (hn : 1 ≤ Fintype.card ι) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hheight : coheight (⊥ : L) = h)
    (hdep : ∀ i j, j ∉ dep i → ∀ x a, f (update x i a) j = f x j)
    (hdeg : ∀ i, (dep i).card ≤ c)
    (_hindeg : ∀ i, (Finset.univ.filter fun j => i ∈ dep j).card ≤ c) :
    let n := Fintype.card ι
    SN (Step f dep) (⊥, Finset.univ) ∧
      ∀ r : RelSeries (Set.ofPred (uncurry (Step f dep))), r.head = (⊥, Finset.univ) →
        r.length ≤ n + h * ∑ i, (dep i).card ∧
        (∃ charges : Fin r.length → ℕ, ∀ i, StepCharge k (r.step i) (charges i)) ∧
        ∀ charges : Fin r.length → ℕ, (∀ i, StepCharge k (r.step i) (charges i)) →
          let T := 2 * n + 1 + ∑ i, charges i
          T ≤ 2 * n + 1 + n * (1 + c * h) * ((4 + 2 * c) * k) ∧
            T ≤ (3 + (1 + c) * (4 + 2 * c)) * n * h * k := by
  classical
  dsimp only
  have hfin (a : L) : coheight a < ⊤ :=
    (coheight_anti bot_le).trans_lt (hheight ▸ ENat.natCast_lt_top h)
  have : WellFoundedGT L :=
    Subrelation.wf (r := (measure fun a : L => (coheight a).toNat).rel)
      (fun {a b} hab => by
        have hab' := coheight_strictAnti hab (hfin a)
        rw [← ENat.natCast_toNat (hfin a).ne, ← ENat.natCast_toNat (hfin b).ne] at hab'
        exact ENat.natCast_lt_natCast.mp hab') (measure _).wf
  refine ⟨(sn_and_isLeast_fixedPoints f dep hdep).1, fun r hr => ?_⟩
  have hpotential := (length_add_potential_le hfin r (hr.symm ▸ bot_le)).2
  have hinit : potential dep ((⊥ : ι → L), Finset.univ) =
      Fintype.card ι + h * ∑ i, (dep i).card := by
    simp [potential, hheight, Finset.mul_sum, Nat.mul_comm]
  have hlength : r.length ≤ Fintype.card ι + h * ∑ i, (dep i).card := by
    rw [hr, hinit] at hpotential
    omega
  refine ⟨hlength, ?_, fun charges hcharges => ?_⟩
  · choose charges hcharges using fun i => step_charge_exists k (r.step i)
    exact ⟨charges, hcharges⟩
  have hsum : ∑ i, (dep i).card ≤ Fintype.card ι * c :=
    (Finset.sum_le_sum fun i _ => hdeg i).trans_eq (by simp)
  have hrounds : r.length ≤ Fintype.card ι * (1 + c * h) := by
    calc
      r.length ≤ Fintype.card ι + h * ∑ i, (dep i).card := hlength
      _ ≤ Fintype.card ι + h * (Fintype.card ι * c) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left h hsum) _
      _ = Fintype.card ι * (1 + c * h) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  have hbudget : ∑ i, charges i ≤ r.length * ((4 + 2 * c) * k) :=
    (Finset.sum_le_sum fun i _ => step_charge_le hk hdeg (hcharges i)).trans_eq (by simp)
  have htotal := Nat.add_le_add_left (hbudget.trans (Nat.mul_le_mul_right _ hrounds))
    (2 * Fintype.card ι + 1)
  refine ⟨htotal, htotal.trans ?_⟩
  let n := Fintype.card ι
  have hn' : 1 ≤ n := hn
  have hnh : n ≤ n * h := by simpa using Nat.mul_le_mul_left n hh
  have hnhk : n * h ≤ n * h * k := by simpa using Nat.mul_le_mul_left (n * h) hk
  have hstart : 2 * n + 1 ≤ 3 * (n * h * k) := by omega
  have hcoeff : 1 + c * h ≤ (1 + c) * h := by rw [Nat.add_mul, Nat.one_mul]; omega
  calc
    2 * n + 1 + n * (1 + c * h) * ((4 + 2 * c) * k)
      ≤ 3 * (n * h * k) + n * ((1 + c) * h) * ((4 + 2 * c) * k) :=
        Nat.add_le_add hstart (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hcoeff))
    _ = (3 + (1 + c) * (4 + 2 * c)) * (n * h * k) := by
      rw [Nat.add_mul 3 ((1 + c) * (4 + 2 * c))]
      congr 1
      ac_rfl
    _ = (3 + (1 + c) * (4 + 2 * c)) * n * h * k := by ac_rfl

end Cslib.StaticAnalysis.WorkList
