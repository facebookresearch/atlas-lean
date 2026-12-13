/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # Fractional direct-entry loads under single-client clock relaying -/

@[expose] public section
namespace RelayLift
open Finset Equiv

/-- **The named clock states consist of a core and two finite populations per observation type.**
A direct state enters the core in one tick. A client must still be outside after its first
tick; the direct and client populations are indexed by the name observed at the second tick.
Both populations may be empty, and names of different types are kept distinct.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named states. The constrained relay roster is local. Defined here. -/
inductive State (I : Type*) (d u : I → ℕ)
  | core (i : I)
  | direct (i : I) (a : Fin (d i))
  | client (i : I) (a : Fin (u i))

/-- **Two-tick names identify a type but not the one-tick relay.**
On an outer state the read is its prescribed type, whether it enters the core directly or uses
a relay. On a core state it is the result of advancing the supplied permutation twice.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs. The two-tick observation is local. Defined here. -/
def observed {I : Type*} {d u : I → ℕ} (h : Perm I) : State I d u → I
  | .core i => h (h i)
  | .direct i _ => i
  | .client i _ => i

/-- **A constrained instruction fits both clocks and never gives a relay two clients.**
The supplied permutation is the one-tick instruction on the core. From each outer state
of a given type the two-tick read must be its type and the three-tick read the successor
of that type. Direct states enter the core immediately, while clients do not. Distinct
clients of the same type must have distinct one-tick images; those of different types
already have distinct two-tick images. No constraint is put on arrivals at a core state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies iterated transitions. The single-client observation is local. Defined here. -/
def fits {I : Type*} (h : Perm I) (d u : I → ℕ) (f : State I d u → State I d u) :=
  (∀ i, f (.core i) = .core (h i)) ∧
  (∀ x, f (f x) = .core (observed h x) ∧ f (f (f x)) = .core (h (observed h x))) ∧
  (∀ i a, ∃ j, f (.direct i a) = .core j) ∧ (∀ i a j, f (.client i a) ≠ .core j) ∧
  ∀ i, Function.Injective (fun a => f (.client i a))

/-- **Exact direct populations fit the two clocks if and only if adjacent relay stocks suffice.**
A permutation gives the core clock. For each observed type the direct and client populations
are specified finite counts. Each client must pass through a distinct outer relay before
entering its two-tick destination. There exists a single deterministic table fitting all
reads exactly when each type has at most as many clients as the successor type has direct
states. The test counts actual successor slots; unused direct states need not receive anyone.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic instructions. The constrained realization is local. Proved here. -/
theorem capacity {I : Type*} (h : Perm I) (d u : I → ℕ) :
    (∃ f, fits h d u f) ↔ ∀ i, u i ≤ d (h i) := by
  classical
  constructor
  · rintro ⟨f,c,t,direct,away,one⟩ i
    have through (a : Fin (u i)) : ∃ b, f (.client i a) = .direct (h i) b := by
      cases e : f (.client i a) with
      | core j => exact (away i a j e).elim
      | client j b => exact (away j b i (e ▸ (t (.client i a)).1)).elim
      | direct j b =>
        have step : f (.direct j b) = .core i := e ▸ (t (.client i a)).1
        have next := (t (.direct j b)).1
        rw [step,c] at next; have eq : h i = j := State.core.inj next
        subst j; exact ⟨b,rfl⟩
    choose g hit using through
    have inj : Function.Injective g := fun a b eq =>
      one i ((hit a).trans ((congrArg _ eq).trans (hit b).symm))
    simpa using Fintype.card_le_of_injective g inj
  · intro stock
    let f : State I d u → State I d u
      | .core i => .core (h i)
      | .direct i _ => .core (h.symm i)
      | .client i a => .direct (h i) (a.castLE (stock i))
    refine ⟨f,fun _ => rfl,?_,fun i _ => ⟨h.symm i,rfl⟩,by intros; simp [f],?_⟩
    · intro x; cases x <;> simp [f,observed]
    · intro i a b eq; apply Fin.ext
      let get : State I d u → ℕ | .direct _ p => p.val | _ => 0
      exact congrArg get eq

private def rounded {D : ℕ} (p : Fin D) (x : ℕ) := x / D + if p.val < x % D then 1 else 0
private theorem total {D : ℕ} (pos : 0 < D) (x : ℕ) : ∑ p : Fin D, rounded p x = x := by
  let r : Fin D := ⟨x % D,Nat.mod_lt _ pos⟩
  have cut : (univ.filter (fun p : Fin D => p.val < x % D)) = Iio r := by ext i; simp [r,Fin.lt_def]
  simp only [rounded,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,
    cut,Fin.card_Iio]; exact Nat.div_add_mod x D

private theorem bounded {D : ℕ} (p : Fin D) {x n : ℕ} (h : x ≤ D * n) : rounded p x ≤ n := by
  have z:=Nat.div_add_mod x D; have q:=Nat.div_le_of_le_mul h
  by_cases eq : x / D = n
  · rw [eq] at z; have r : x % D = 0 := by omega
    simp [rounded,r,eq]
  · dsimp only [rounded]; split_ifs <;> omega

private theorem coupled {D : ℕ} (p : Fin D) (a b N : ℕ) (h : D * N ≤ a + b) :
    N ≤ rounded p a + rounded p.rev b := by
  have pos : 0 < D := by have := p.isLt; omega
  have az:=Nat.div_add_mod a D; have bz:=Nat.div_add_mod b D
  have al:=Nat.mod_lt a pos; have bl:=Nat.mod_lt b pos
  let q:=a / D + b / D
  have bound : N ≤ q + 1 := by
    by_contra! no; have bad:=Nat.mul_le_mul_left D (show q + 2 ≤ N by omega)
    dsimp only [q] at bad; nlinarith
  by_cases small : N ≤ q
  · dsimp [rounded,q] at *; split_ifs <;> omega
  · have full : N = q + 1 := by omega
    have enough : D ≤ a % D + b % D := by rw [full] at h; dsimp only [q] at h; nlinarith
    dsimp only [rounded]; rw [Fin.val_rev]; dsimp only [q] at *; split_ifs <;> omega

/-- **Two copies always realize an arbitrary rational feasible load in exact uniform mixture.**
There are finitely many named outer states per type, known populations $N_i$, and a
permutation core clock. A positive denominator $D$ and integer numerators prescribe direct
populations between zero and the available stocks in these scaled units. Every type's total
scaled population is covered by its own and its successor's direct numerators. On two copies
of the outer populations there are $D$ actual single-client instructions, one per equally
weighted draw, whose direct counts sum to twice each numerator. The instructions share the
same core; the split between direct states and clients may vary with the draw.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies clocked state maps. The uniform doubled-fleet lift is local. Proved here. -/
theorem doubled {I : Type*} (h : Perm I) (N A : I → ℕ) {D : ℕ} (pos : 0 < D)
    (supply : ∀ i, A i ≤ D * N i) (cover : ∀ i, D * N i ≤ A i + A (h i)) :
    ∃ d : Fin D → I → ℕ, (∀ p i, d p i ≤ 2 * N i) ∧ (∀ i, ∑ p, d p i = 2 * A i) ∧
      ∀ p, ∃ f, fits h (d p) (fun i => 2 * N i - d p i) f := by
  let d:=fun p i => rounded (D:=D) p (A i) + rounded p.rev (A i)
  refine ⟨d,?_,?_,?_⟩
  · intro p i; have a:=bounded p (supply i); have b:=bounded p.rev (supply i)
    dsimp only [d]; omega
  · intro i; dsimp only [d]; rw [sum_add_distrib,total pos]
    have mirror : (∑ p : Fin D, rounded p.rev (A i)) = A i :=
      (Equiv.sum_comp Fin.revPerm (fun p => rounded p (A i))).trans (total pos _)
    omega
  · intro p; apply (capacity ..).mpr; intro i; dsimp only [d]
    have a:=coupled p _ _ _ (cover i); have b:=coupled p.rev _ _ _ (cover i)
    rw [Fin.rev_involutive p] at b; omega

/-- **Alternating clock types remove the need to copy the outer fleet.**
On a permutation clock a two-coloring of the types changes color on every step. A positive
denominator specifies rational direct populations with nonnegative integer numerators at most
the scaled available stock. Each type's scaled population is covered by its own and its
successor's numerators. All these means are realized simultaneously on one fleet by equally
weighted single-client tables, with the original denominator and no extra outer states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The alternating one-fleet lift is local. Proved here. -/
theorem alternating {I : Type*} (h : Perm I) (N A : I → ℕ) {D : ℕ} (pos : 0 < D)
    (supply : ∀ i, A i ≤ D * N i) (cover : ∀ i, D * N i ≤ A i + A (h i))
    (color : I → Bool) (flip : ∀ i, color (h i) = !(color i)) :
    ∃ d : Fin D → I → ℕ, (∀ p i, d p i ≤ N i) ∧ (∀ i, ∑ p, d p i = A i) ∧
      ∀ p, ∃ f, fits h (d p) (fun i => N i - d p i) f := by
  let d:=fun (p : Fin D) i => rounded (if color i then p.rev else p) (A i)
  refine ⟨d,fun p i => bounded _ (supply i),?_,?_⟩
  · intro i; dsimp only [d]; cases z:color i <;> simp only [↓reduceIte,Bool.false_eq_true]
    · exact total pos _
    · exact (Equiv.sum_comp Fin.revPerm (fun p => rounded p (A i))).trans (total pos _)
  · intro p; apply (capacity ..).mpr; intro i; dsimp only [d]; rw [flip]
    cases c : color i
    · simpa [c,Nat.sub_le_iff_le_add,add_comm] using coupled p (A i) (A (h i)) (N i) (cover i)
    · simpa [c,Nat.sub_le_iff_le_add,add_comm] using coupled p.rev (A i) (A (h i)) (N i) (cover i)

/-- **Three cyclic core states forbid a half-direct mean on a single fleet.**
Each of the three types has exactly one outer state and the core advances by one cyclically.
In every nonempty uniform family of actual single-client instructions with that clock, at
least one type is direct on strictly more than half of the draws. In particular the feasible
fractional target of one half per type needs the extra copy in the doubled-fleet result.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies discrete clocks. The odd-clock obstruction is local. Proved here. -/
theorem triangle {D : ℕ} (pos : 0 < D) (d : Fin D → Fin 3 → ℕ) (cap : ∀ p i, d p i ≤ 1)
    (tables : ∀ p, ∃ f, fits (finRotate 3) (d p) (fun i => 1 - d p i) f) :
    ∃ i, D < 2 * ∑ p, d p i := by
  by_contra! no
  have bound (p : Fin D) : 2 ≤ d p 0 + d p 1 + d p 2 := by
    have m := (capacity ..).mp (tables p)
    have a : 1 - d p 0 ≤ d p 1 := m 0
    have b : 1 - d p 1 ≤ d p 2 := m 1
    have c : 1 - d p 2 ≤ d p 0 := m 2
    have u:=cap p 0; have v:=cap p 1; have w:=cap p 2; omega
  have sum := sum_le_sum (s := (univ : Finset (Fin D))) (fun p _ => bound p)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,Nat.cast_id] at sum
  have a:=no 0; have b:=no 1; have c:=no 2; omega

end RelayLift
