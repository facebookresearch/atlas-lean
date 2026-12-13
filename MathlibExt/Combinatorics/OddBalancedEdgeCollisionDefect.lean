/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# An odd obstruction for collisions of unoriented darts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan considers equality of independent samples. Forgetting
the orientation of a dart and extremizing over balanced supports are separate constraints.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddBalancedEdgeCollisionDefect
open Finset

/-- **Unoriented collision numerator of uniform directed-edge samples.**
On a finite loopless dart support, draw twice independently and forget the
orientation of each draw. For a fixed first dart the second can coincide with
it, or can be its reverse when that reverse is present. Dividing this numerator
by the squared positive support size gives the collision probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan measures agreement of independent draws. The
observable here discards the order of the endpoints of each draw. -/
def score {I : Type*} [DecidableEq I] (E : Finset (I × I)) :=
  ∑ e∈E, (1+(if e.swap∈E then 1 else 0) : ℕ)

private theorem paired {I : Type*} (S : Finset (I × I))
    (closed : ∀ e ∈ S, e.swap ∈ S) (loop : ∀ e ∈ S, e.1 ≠ e.2) : Even S.card := by
  classical
  by_cases emp : S.Nonempty
  · obtain ⟨x,hx⟩ := emp; have back := closed x hx
    have ne : x.swap≠x := fun e ↦ loop x hx (congrArg Prod.snd e)
    let T := (S.erase x).erase x.swap
    have pass : ∀ e∈T,e.swap∈T := by
      intro e h; simp only [T,mem_erase] at *; refine ⟨?_,?_,closed e h.2.2⟩
      · exact fun z ↦ h.2.1 (by simpa using congrArg Prod.swap z)
      · exact fun z ↦ h.1 (by simpa using congrArg Prod.swap z)
    have size : T.card+2=S.card := by
      have z := card_erase_add_one (s:=S.erase x) (mem_erase.mpr ⟨ne,back⟩)
      have y := card_erase_add_one hx; dsimp [T]; omega
    have lt : T.card<S.card := by omega
    obtain ⟨v,h⟩ := paired T pass (fun e he ↦ loop e (mem_of_mem_erase (mem_of_mem_erase he)))
    exact ⟨v+1,by omega⟩
  · simp [not_nonempty_iff_eq_empty.mp emp]
termination_by S.card

/-- **The first odd collision deficit consists of one directed triangle.**
Take a finite vertex set with loopless directed support of odd size. Each vertex
has as many incoming as outgoing darts; degrees may vary between vertices. The
unoriented collision numerator plus three is at most twice the support size.
Equality holds precisely when the unreciprocated darts are a directed triangle.
The displayed five-vertex example attains equality at constant outdegree three,
so the obstruction does not require deterministic transitions or an isolated cycle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan considers independent-sample collisions. This
extremal defect for ordered pairs with balanced marginals and hidden orientation is proved here.
-/
theorem ceiling {I : Type*} [Fintype I] [DecidableEq I] (E : Finset (I × I))
    (loop : ∀ e ∈ E, e.1 ≠ e.2) (odd : Odd E.card)
    (bal : ∀ i, (univ.filter (fun j ↦ (i, j) ∈ E)).card =
      (univ.filter (fun j ↦ (j, i) ∈ E)).card) :
    let K := E.filter (fun e ↦ e.swap∉E)
    (score E+3≤2*E.card ∧ (score E+3=2*E.card ↔
      ∃ i j k : I,i≠j ∧ j≠k ∧ k≠i ∧ K={(i,j),(j,k),(k,i)})) ∧
    ∃ A : Finset (Fin 5 × Fin 5),A.card=15 ∧ score A=27 ∧
      (∀ e∈A,e.1≠e.2) ∧ ∀ i : Fin 5,(univ.filter (fun j ↦ (i,j)∈A)).card=3 ∧
        (univ.filter (fun j ↦ (j,i)∈A)).card=3 := by
  classical
  intro K
  have inK i j : (i,j)∈K ↔ (i,j)∈E ∧ (j,i)∉E := by simp [K]
  have incr : score E+K.card=2*E.card := by
    have t : ∀ e ∈ E,(1+(if e.swap∈E then 1 else 0):ℕ)+(if e.swap∉E then 1 else 0)=2 := by
      intro e _; by_cases h : e.swap∈E <;> simp [h]
    change _+(E.filter _).card=_; rw [card_eq_sum_ones,sum_filter]; dsimp only [score]
    rw [←sum_add_distrib,sum_congr rfl t]; simp [Nat.mul_comm]
  have alive : K.Nonempty := by
    by_contra! h; have emp : K=∅ := by simpa using h
    have closed e (he : e∈E) : e.swap∈E := by
      by_contra absent; have z : e∈K := mem_filter.mpr ⟨he,absent⟩
      rw [emp] at z; exact notMem_empty _ z
    exact (Nat.not_even_iff_odd.mpr odd) (paired E closed loop)
  have kb i : (univ.filter (fun j ↦ (i,j)∈K)).card=(univ.filter (fun j ↦ (j,i)∈K)).card := by
    let out := univ.filter (fun j ↦ (i,j)∈E); let inc := univ.filter (fun j ↦ (j,i)∈E)
    have h : out.card=inc.card := bal i
    have a : univ.filter (fun j ↦ (i,j)∈K)=out\inc := by ext; simp [inK,out,inc]
    have b : univ.filter (fun j ↦ (j,i)∈K)=inc\out := by ext; simp [inK,out,inc]
    rw [a,b]; exact card_sdiff_comm h
  have follow i j (ij : (i,j)∈K) : ∃ k,(j,k)∈K := by
    have z : (univ.filter (fun k ↦ (k,j)∈K)).Nonempty := ⟨i,by simp [ij]⟩
    obtain ⟨k,h⟩ := card_pos.mp ((kb j).symm ▸ z.card_pos); exact ⟨k,(mem_filter.mp h).2⟩
  obtain ⟨⟨i,j⟩,ij⟩ := alive; obtain ⟨k,jk⟩ := follow i j ij; obtain ⟨l,kl⟩ := follow j k jk
  have a : i≠j := loop _ (inK _ _ |>.mp ij).1; have b : j≠k := loop _ (inK _ _ |>.mp jk).1
  have c : k≠i := by rintro rfl; exact (inK _ _ |>.mp ij).2 (inK _ _ |>.mp jk).1
  let T : Finset (I × I) := {(i,j),(j,k),(k,l)}
  have sub : T⊆K := by
    intro e he; simp only [T,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> assumption
  have size : T.card=3 := by simp [T,a,b,Ne.symm c]
  have lb := card_le_card sub; rw [size] at lb
  refine ⟨⟨by omega,⟨?_,?_⟩⟩,?_⟩
  · intro eq; have sets := eq_of_subset_of_card_le sub (by omega : K.card≤T.card)
    have pred : (univ.filter (fun q ↦ (q,i)∈K)).Nonempty := by
      apply card_pos.mp; rw [←kb]; exact Nonempty.card_pos ⟨j,by simp [ij]⟩
    obtain ⟨q,hq⟩ := pred; have v := (mem_filter.mp hq).2; rw [←sets] at v
    have li : l=i := by simp [T,Prod.mk.injEq] at v; grind
    exact ⟨i,j,k,a,b,c,by rw [←sets]; simp [T,li]⟩
  · rintro ⟨x,y,z,xy,yz,zx,eq⟩
    have card : K.card=3 := by simp [eq,xy,yz,Ne.symm zx]
    omega
  · refine ⟨{(0,1),(1,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,3),(3,1),(1,4),(4,1),
        (2,3),(3,2),(2,4),(4,2)},?_⟩; decide

end MathlibExt.Combinatorics.OddBalancedEdgeCollisionDefect
