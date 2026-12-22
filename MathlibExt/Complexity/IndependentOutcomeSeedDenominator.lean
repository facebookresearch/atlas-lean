/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Primitive joint weights of independent binary readouts -/

@[expose] public section
namespace ProductSeed
open Finset

/-- **An outcome records a binary answer for each pair of prescribed integer weights.**
The two weights select the false and true multiplicities respectively.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computation with
random binary choices. Defined here. -/
abbrev Outcome : List (Nat × Nat) → Type | [] => Unit | _::s => Bool × Outcome s

/-- **The domain enumerates complete ordered answer vectors.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes binary choices.
Defined here. -/
@[instance_reducible] def domain : (s : List (Nat × Nat)) → Fintype (Outcome s)
  | [] => inferInstanceAs (Fintype Unit)
  | _::s => letI := domain s; inferInstanceAs (Fintype (Bool × Outcome s))

/-- **The cell weight of an independent joint outcome is the product of its chosen weights.**
The empty outcome has weight one and impossible outcomes have weight zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the probabilistic
computation setting. Defined here. -/
def tickets : (s : List (Nat × Nat)) → Outcome s → Nat
  | [],_ => 1 | (a,b)::s,(v,x) => (if v then b else a)*tickets s x

/-- **The full ticket population multiplies the coordinate weight sums.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the model of random
choices. Defined here. -/
def population (s : List (Nat × Nat)) := (s.map (fun p => p.1+p.2)).prod

/-- **Exact independent readouts require a multiple of the product population.**
For each binary coordinate the two nonnegative integer weights are coprime, so their
sum is positive. A single deterministic decoder must realize all joint cell frequencies,
not merely the marginal frequencies. The product of the weight sums is necessary even
when two denominators share factors; deterministic coordinates and the empty vector are
allowed. Every admitted size comes with an actual decoder of its named seed values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem exactSize (s : List (Nat × Nat)) (primitive : ∀ p ∈ s, Nat.Coprime p.1 p.2) (M : Nat) :
    let _ := domain s
    let _ := Classical.decEq (Outcome s)
    let exactAt := fun m => ∃ f : Fin m → Outcome s,∀ x,
      population s*(univ.filter (fun i => f i=x)).card=m*tickets s x
    (∑ x : Outcome s,tickets s x)=population s ∧
    ((0<M ∧ exactAt M) ↔ 0<M ∧ population s ∣ M) ∧
    IsLeast {m | 0<m ∧ exactAt m} (population s) := by
  classical
  intro _ _ exactAt
  let inst (u) := domain u
  have sum (u : List (Nat × Nat)) : (∑ x : Outcome u,tickets u x)=population u := by
    induction u with
    | nil => simp [tickets,population,Outcome]
    | cons p u ih =>
      obtain ⟨a,b⟩ := p; change (∑ x : Bool × Outcome u,_) = _
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp [tickets,←mul_sum,ih,population,add_mul,add_comm]
  have indiv (u : List (Nat × Nat)) (h : ∀ p ∈ u,Nat.Coprime p.1 p.2) (z c : Nat)
      (all : ∀ x : Outcome u,z ∣ c*tickets u x) : z ∣ c := by
    induction u generalizing c with
    | nil => simpa [tickets] using all ()
    | cons p u ih =>
      obtain ⟨a,b⟩ := p; have hp : a.Coprime b := h (a,b) (by simp)
      have rest : ∀ p ∈ u,Nat.Coprime p.1 p.2 := fun p pm => h p (List.mem_cons_of_mem _ pm)
      have left := ih rest (c*a) (fun x => by simpa [tickets,mul_assoc] using all (false,x))
      have right := ih rest (c*b) (fun x => by simpa [tickets,mul_assoc] using all (true,x))
      have gcd := Nat.dvd_gcd left right; simpa [Nat.gcd_mul_left,hp.gcd_eq_one] using gcd
  have positive (u : List (Nat × Nat)) (h : ∀ p ∈ u,Nat.Coprime p.1 p.2) : 0<population u := by
    induction u with
    | nil => decide
    | cons p u ih =>
      obtain ⟨a,b⟩ := p; have co : a.Coprime b := h (a,b) (by simp)
      have more := ih (fun q qm => h q (List.mem_cons_of_mem _ qm))
      change 0<(a+b)*population u; apply Nat.mul_pos _ more
      by_contra! z; have za : a=0 := by omega
      have zb : b=0 := by omega
      simp [za,zb] at co
  have pos := positive s primitive
  have make (m) (h : population s ∣ m) : exactAt m := by
    obtain ⟨q,rfl⟩ := h; let cards (x : Outcome s) := q*tickets s x
    let T := (x : Outcome s) × Fin (cards x)
    have size : Fintype.card T=population s*q := by
      simp [T,cards,Fintype.card_sigma,←mul_sum,sum,mul_comm]
    let e : Fin (population s*q) ≃ T := (Fintype.equivFinOfCardEq size).symm
    refine ⟨fun i => (e i).1,?_⟩; intro x
    let F := univ.filter (fun i : Fin (population s*q) => (e i).1=x)
    let loc (j : Fin (cards x)) := e.symm ⟨x,j⟩
    have setEq : F=univ.image loc := by
      ext i; constructor
      · intro m; have hx := (mem_filter.mp m).2; cases eq : e i with
        | mk y j =>
          rw [eq] at hx; change y=x at hx; subst y
          exact mem_image.mpr ⟨j,mem_univ _,by change e.symm _=i; rw [←eq,e.symm_apply_apply]⟩
      · intro m; obtain ⟨j,_,rfl⟩ := mem_image.mp m; simp [F,loc]
    have cnt : F.card=cards x := by
      rw [setEq,card_image_of_injective,card_univ,Fintype.card_fin]; intro a b eq
      exact (Sigma.mk.inj_iff.mp (e.symm.injective eq)).2.eq
    change population s*F.card=_; rw [cnt]; dsimp [cards]; ring
  have criterion (m) : (0<m ∧ exactAt m) ↔ 0<m ∧ population s ∣ m := by
    constructor
    · rintro ⟨pos,dec,eq⟩; exact ⟨pos,indiv s primitive _ m (fun x => eq x ▸ dvd_mul_right ..)⟩
    · rintro ⟨pos,h⟩; exact ⟨pos,make m h⟩
  exact ⟨sum s,criterion M,(criterion _).2 ⟨pos,dvd_rfl⟩,
    fun m h => Nat.le_of_dvd h.1 ((criterion m).1 h).2⟩

end ProductSeed
