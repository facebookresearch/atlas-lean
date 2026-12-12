/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Joint forcing of two vertices in a sampled neighborhood

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, vertex neighborhoods and bipartite graphs, pp. 81–82. Vadhan defines vertex neighborhoods
and expands small sets. The two-mark forcing measurement and the indistinguishable designs are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedNeighborForcingSpectrum
open Finset
variable {L R : Type*} [DecidableEq L] [Fintype R]

/-- **Expected untouched neighbors with specified left vertices forced in.** Each
other left vertex is omitted independently with probability $t$. A right vertex contributes
zero if it touches a forced vertex, and otherwise survives precisely when its entire original
neighborhood is omitted. Right vertices with identical neighborhoods are counted separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, vertex neighborhoods and bipartite graphs, pp. 81–82. Vadhan defines neighborhoods in
bipartite graphs. The forced selection measurement is defined here. -/
noncomputable def unseen (N : R → Finset L) (S : Finset L) (t : ℝ) :=
  ∑ r,if Disjoint (N r) S then t^(N r).card else 0

private theorem form {U : Type*} [Fintype U] (H : U → Finset L) (i j : L)
    (d : ℕ) (bound : ∀ r, (H r).card < d) (t : ℝ) :
      unseen H ∅ t-unseen H {i} t-unseen H {j} t+unseen H {i,j} t=
      ∑ h : Fin d,((univ.filter (fun r ↦ i∈H r ∧ j∈H r ∧ (H r).card=h.val)).card:ℝ)*t^h.val := by
    classical
    dsimp only [unseen]; rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    simp_rw [card_filter,Nat.cast_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro r _
    let z : Fin d := ⟨(H r).card,bound r⟩
    have pick (h : Fin d) : (H r).card=h.val ↔ h=z := by simp [z,Fin.ext_iff,eq_comm]
    by_cases a : i∈H r <;> by_cases b : j∈H r <;>
      simp [a,b,pick,disjoint_insert_right,disjoint_singleton_right,z]

/-- **Pair forcing identifies common-neighbor counts separately at each degree.**
Subtract the two singly forced readings from the unforced one and add the doubly forced
reading. If every degree is below $d$, its values at $d$ distinct omission settings identify
the number of common neighbors of each degree. Pair observations need not identify whole
neighborhoods: two designs of four triples have the same degree-specific pair counts on
six labels yet disagree on whether a specified triple occurs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, vertex neighborhoods and bipartite graphs, pp. 81–82. Vadhan studies small-set
neighborhood sizes. The two-mark inverse by degree and the finite ambiguity are proved here. -/
theorem spectrum {T : Type*} [Fintype T] (N : R → Finset L) (K : T → Finset L)
    (i j : L) (d : ℕ) (n : ∀ r, (N r).card < d) (k : ∀ r, (K r).card < d)
    (x : Fin d → ℝ) (sep : Function.Injective x) :
    let delta := fun (A B C D : ℝ) ↦ A-B-C+D
    let m := fun (t : ℝ) ↦ delta (unseen N ∅ t) (unseen N {i} t) (unseen N {j} t) (unseen N {i,j} t)
    let v := fun (t : ℝ) ↦ delta (unseen K ∅ t) (unseen K {i} t) (unseen K {j} t) (unseen K {i,j} t)
    let cnt := fun h : Fin d ↦ (univ.filter (fun r ↦ i∈N r ∧ j∈N r ∧ (N r).card=h.val)).card
    let alt := fun h : Fin d ↦ (univ.filter (fun r ↦ i∈K r ∧ j∈K r ∧ (K r).card=h.val)).card
    (∀ t,m t=∑ h,(cnt h:ℝ)*t^h.val) ∧ ((∀ z,m (x z)=v (x z)) ↔ cnt=alt) ∧
      ∃ P Q : Fin 4 → Finset (Fin 6),(∀ a b,
        (univ.filter (fun r ↦ a∈P r ∧ b∈P r)).card=(univ.filter (fun r ↦ a∈Q r ∧ b∈Q r)).card) ∧
        (∀ r,(P r).card=3 ∧ (Q r).card=3) ∧ (∃ r,P r={0,2,4}) ∧ ¬∃ r,Q r={0,2,4} := by
  classical
  intro delta m v cnt alt
  have A (t : ℝ) : m t=∑ h,(cnt h:ℝ)*t^h.val := form N i j d n t
  have B (t : ℝ) : v t=∑ h,(alt h:ℝ)*t^h.val := form K i j d k t
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · intro obs; let f := fun h : Fin d ↦ (cnt h:ℝ)-alt h
    have step z : (∑ h,f h*(x z)^h.val)=0 := by
      have e := obs z; rw [A,B] at e; dsimp only [f]; simp_rw [sub_mul,sum_sub_distrib]; linarith
    have zero := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero sep step
    funext h; have e := congrFun zero h; exact_mod_cast sub_eq_zero.mp e
  · intro eq z; rw [A,B,eq]
  · let P : Fin 4 → Finset (Fin 6) := ![{0,2,4},{0,3,5},{1,2,5},{1,3,4}]
    let Q : Fin 4 → Finset (Fin 6) := ![{0,2,5},{0,3,4},{1,2,4},{1,3,5}]
    exact ⟨P,Q,by decide,by decide,by decide,by decide⟩

end MathlibExt.Combinatorics.PairedNeighborForcingSpectrum
