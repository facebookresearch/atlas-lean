/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Pivot
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.MinMax

/-!
# Assembling scripts for all cycles

Enumerate one block per orbit, choose a lightest member of that block and write down its
cycle in permutation order. Concatenation is legitimate even if different partial scripts
borrow the same item: the *product* of each partial script is supported only on its own
cycle, although its intermediate states need not stay there.
-/

public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv Equiv.Perm Equiv.Perm.ItemCost _root_.Finset
variable {n : ℕ}

/-- **A list of all actual orbit blocks, without repetitions.** The enumeration includes
fixed points, so even an already-sorted item can be borrowed as a cheap helper.

Source: finite permutation orbit enumeration via Mathlib `SameCycle`. -/
@[expose] def roster (p : Perm (Fin n)) := ((List.finRange n).map (orbitSet p)).dedup

/-- **Compute one block's instructions**, returning the empty script for the empty
block. Only genuine orbit blocks are used by the full solver. Equal weights are broken
by the order of the original item IDs.

Source: choice of minimum-weight pivot and cyclic star comparison proved here. -/
def piece (p : Perm (Fin n)) (w : Fin n → ℕ) (z : Fin n) (C : Finset (Fin n)) : Script (Fin n) :=
  if h : C.sort ≠ [] then
    let a := C.sort.minOn w h
    chooseCycle w z a (p.toList a).tail
  else []

private theorem piece_spec (p : Perm (Fin n)) (w : Fin n → ℕ) (z : Fin n) (cheap : ∀ x, w z ≤ w x)
    {C : Finset (Fin n)} (mc : C ∈ blocks p) :
    (∀ x, product (piece p w z C) x = if x ∈ C then p x else x) ∧
    (bill w (piece p w z C) : ℤ) = block w (w z) C := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp mc; let C := orbitSet p u
  have um : u ∈ C := mem_orbit.mpr (SameCycle.refl ..)
  have h := List.ne_nil_of_mem ((C.mem_sort (· ≤ ·)).mpr um); let a := C.sort.minOn w h
  have am : a ∈ C := (C.mem_sort (· ≤ ·)).mp List.minOn_mem
  have orbit : orbitSet p a = C := (orbit_eq (mem_orbit.mp am)).symm
  obtain ⟨nd,set,perm⟩ := around_spec p a; rw [orbit] at set
  have pivot (x) (m : x ∈ around p a) : w a ≤ w x := List.apply_minOn_le_of_mem
    ((C.mem_sort (· ≤ ·)).mpr (set ▸ List.mem_toFinset.mpr m))
  have spec := chooseCycle_spec w z a (p.toList a).tail nd pivot cheap
  change (∀ x, product (piece p w z C) x = _) ∧ (bill w (piece p w z C) : ℤ) = _
  simp only [piece,dite_eq_left h]; change (∀ x, product (chooseCycle w z a _) x = _) ∧ _
  rw [spec.1,← show around p a = a :: (p.toList a).tail from rfl,perm]
  refine ⟨fun x => ?_,spec.2.trans (congrArg (block w (w z)) set)⟩
  rw [cycleOf_apply]; have eq : p.SameCycle a x ↔ x ∈ C := orbit ▸ mem_orbit.symm
  simp only [eq]; rfl

private theorem in_block (p : Perm (Fin n)) {C} (mc : C ∈ blocks p) (x : Fin n) :
    x ∈ C ↔ orbitSet p x = C := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp mc
  exact ⟨fun m => (orbit_eq (mem_orbit.mp m)).symm,
    fun eq => eq ▸ mem_orbit.mpr (SameCycle.refl p x)⟩

private theorem assemble (p : Perm (Fin n)) (w : Fin n → ℕ) (z) (cheap : ∀ x, w z ≤ w x)
    (L : List (Finset (Fin n))) (sub : ∀ C ∈ L, C ∈ blocks p) (nd : L.Nodup) :
    (∀ x, product (L.flatMap (piece p w z)) x = if orbitSet p x ∈ L then p x else x) ∧
    (bill w (L.flatMap (piece p w z)) : ℤ) = ∑ C ∈ L.toFinset, block w (w z) C := by
  induction L with
  | nil => simp [product,bill]
  | cons C L ih =>
    obtain ⟨action,cost⟩ := ih (fun _ m => sub _ (.tail _ m)) nd.of_cons
    obtain ⟨localAct,localCost⟩ := piece_spec p w z cheap (sub C (.head _))
    rw [List.flatMap_cons]; constructor
    · intro x; change ((product (piece p w z C ++ L.flatMap (piece p w z))) x) = _
      have append (s t : Script (Fin n)) : product (s++t) = product s * product t := by
        simp [product]
      rw [append,mul_apply,action]; by_cases m : orbitSet p x ∈ L
      · rw [ite_eq_left m,localAct]; have outside : p x ∉ C := by
          intro v; apply nd.notMem
          have sc : p.SameCycle x (p x) := ⟨1,by simp⟩
          rw [← (in_block p (sub _ (.head _)) _).mp v,← orbit_eq sc]; exact m
        simp [outside,m]
      · rw [ite_eq_right m,localAct]; simp [m,in_block p (sub _ (.head _)) x]
    · have append (s t : Script (Fin n)) : bill w (s++t) = bill w s + bill w t := by simp [bill]
      simp only [append,Nat.cast_add,localCost,cost,List.toFinset_cons]
      rw [sum_insert (by simpa using nd.notMem)]

/-- **Complete script with a specified globally cheapest helper.** Local scripts use
original IDs and resolve distinct orbits; their chronological concatenation is the
solver, not just an existence proof.

Source: cyclewise construction here. -/
@[expose] def script (p : Perm (Fin n)) (w : Fin n → ℕ) (z : Fin n) :=
  (roster p).flatMap (piece p w z)

/-- **The assembled script has exactly the input permutation as product and pays the
entire cycle potential.** In particular it restores a global helper across independent
cycles, even if the helper belongs to a different nontrivial initial cycle.

Source: disjoint-cycle assembly and the two pivot identities proved here. -/
theorem script_spec (p : Perm (Fin n)) (w : Fin n → ℕ) (z) (cheap : ∀ x, w z ≤ w x) :
    product (script p w z) = p ∧ (bill w (script p w z) : ℤ) = potential w (w z) p := by
  have mem (C) : C ∈ roster p ↔ C ∈ blocks p := by simp [roster,blocks]
  have eq : (roster p).toFinset = blocks p := by ext C; simpa using mem C
  obtain ⟨act,bill⟩ := assemble p w z cheap (roster p)
    (fun _ h => (mem _).mp h) (List.nodup_dedup _)
  refine ⟨Equiv.ext fun x => ?_,bill.trans (congrArg (fun F => ∑ C ∈ F, block w (w z) C) eq)⟩
  exact (act x).trans (ite_eq_left ((mem _).mpr (mem_image_of_mem _ (mem_univ x))))

end Cslib.Algorithms.Lean.ItemSwap
