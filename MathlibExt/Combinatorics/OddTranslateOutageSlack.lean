/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Cyclic translate coverage with a silent probe

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, shifted acceptance sets, p. 57. Vadhan covers seeds by translates of an acceptance set. Here
translates are inspection positions on a cycle and a single missing probe enlarges a consecutive
hole.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddTranslateOutageSlack
open Finset

/-- **Reconstruct an odd cyclic gap from the slack of alternate neighboring pairs.**
There are $2k+1$ gaps, of total length $L$. At target joined gap $R$ the
slack at $i$ is $R-g_i-g_{i+1}$. Add the next $k$ alternate slacks to the
common offset $L-kR$. Indices are read periodically on the circle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, shifted acceptance sets, p. 57. Vadhan covers seed positions by shifts of sets. The integer
slack of an inspection schedule after one lost position is defined here. -/
def gap (k : ℕ) (L R : ℤ) (s : ℕ → ℤ) (i : ℕ) :=
  L-k*R+∑ j ∈ range k,s (i+2*j+1)

private theorem pairs (k i : ℕ) (s : ℕ → ℤ) :
    (∑ j ∈ range k,s (i+2*j+1))+(∑ j ∈ range k,s (i+1+2*j+1))=
      ∑ j ∈ range (2*k),s (i+1+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, sum_range_succ (fun j ↦ s (i+1+j)) (2*k+1),
      sum_range_succ (fun j ↦ s (i+1+j)) (2*k), sum_range_succ (fun j ↦ s (i+2*j+1)) k,
      sum_range_succ (fun j ↦ s (i+1+2*j+1)) k]
    rw [show i+2*k+1=i+1+2*k by omega]; linear_combination ih

private theorem rotate (n : ℕ) (s : ℕ → ℤ) (p : ∀ i, s (i + n) = s i) (i : ℕ) :
    (∑ j∈range n,s (i+j))=∑ j∈range n,s j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := sum_range_succ' (fun j ↦ s (i+j)) n
    rw [sum_range_succ,p,add_zero,ih] at e
    rw [show (fun j : ℕ ↦ s (i+(j+1)))=(fun j ↦ s (i+1+j)) by funext j; congr 1; omega] at e; omega

/-- **Every dense optimal slack composition occurs on an odd inspection cycle.**
Fix $2k+1$ periodic gap indices, total integer length $L$ and target integer
bound $R$. For any nonnegative periodic slack row totaling $(2k+1)R-2L$,
there is exactly one periodic integer gap row with the prescribed joined
gaps: it is the displayed reconstruction. It sums to $L$; it is a physical
spacing precisely when each entry is positive. If $R$ is the least integer
above or equal to the average joined gap and $L-kR\ge1$, every such slack
row gives positive spacings. The optimum bound is actually attained, and no
positive spacing schedule of that length can improve it by even one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, shifted acceptance sets, p. 57. Vadhan discusses covering seeds by translates. This
odd-cycle inverse characterizes schedules, not just their average coverage, after one translate
becomes silent. -/
theorem schedules (k : ℕ) (L R : ℤ) :
    let n := 2*k+1; let T := (n:ℤ)*R-2*L
    let per := fun f : ℕ → ℤ ↦ ∀ i,f (i+n)=f i
    let feasible := fun g : ℕ → ℤ ↦ per g ∧ (∑ j∈range n,g j)=L ∧ ∀ i,0<g i
    (∀ s : ℕ → ℤ, per s → (∀ i,0≤s i) → (∑ j∈range n,s j)=T →
      let g := gap k L R s
      per g ∧ (∑ j∈range n,g j)=L ∧ (∀ i,g i+g (i+1)=R-s i) ∧
      (∀ h : ℕ → ℤ, per h → (∀ i,h i+h (i+1)=R-s i) → h=g) ∧
      (1≤L-(k:ℤ)*R → feasible g)) ∧
    ((n:ℤ)*(R-1)<2*L → 2*L≤n*R → 1≤L-(k:ℤ)*R →
      (∃ g,feasible g ∧ ∀ i,g i+g (i+1)≤R) ∧
      ∀ g,feasible g → ∃ i,g i+g (i+1)≥R) := by
  intro n T per feasible
  have inv (s : ℕ → ℤ) (p : per s) (nn : ∀ i,0≤s i) (total : (∑ j∈range n,s j)=T) := by
    let g := gap k L R s
    have gp : per g := by
      intro i; dsimp only [g,gap]; congr 1; apply sum_congr rfl; intro j _
      rw [show i+n+2*j+1=(i+2*j+1)+n by omega,p]
    have joins i : g i+g (i+1)=R-s i := by
      have z := (rotate n s p i).trans total; change (∑ j∈range (2*k+1),s (i+j))=T at z
      rw [sum_range_succ',add_zero] at z
      rw [show (fun j : ℕ ↦ s (i+(j+1)))=(fun j ↦ s (i+1+j)) by funext j; congr 1; omega] at z
      rw [←pairs] at z; dsimp only [T,n] at z; push_cast at z
      dsimp only [g,gap]; linear_combination z
    have sum := sum_congr (s₁:=range n) rfl (fun i _ ↦ joins i)
    have rot := rotate n g gp 1; simp_rw [add_comm 1] at rot
    rw [sum_add_distrib,sum_sub_distrib,rot,total,sum_const,card_range,nsmul_eq_mul] at sum
    have length : (∑ i∈range n,g i)=L := by dsimp only [T] at sum; linarith only [sum]
    have unique (h : ℕ → ℤ) (hp : per h) (matchRows : ∀ i,h i+h (i+1)=R-s i) : h=g := by
      let d := fun i ↦ h i-g i
      have neg i : d (i+1)= -d i := by dsimp [d]; linarith only [matchRows i,joins i]
      have even i j : d (i+2*j)=d i := by
        induction j with
        | zero => simp
        | succ j ih => rw [show i+2*(j+1)=i+2*j+1+1 by omega,neg,neg,neg_neg,ih]
      funext i; have eq : d (i+n)=d i := by dsimp [d]; rw [hp,gp]
      rw [show i+n=i+2*k+1 by dsimp [n]; omega,neg,even] at eq; dsimp [d] at eq; omega
    have dense (cap : 1≤L-(k:ℤ)*R) : feasible g := by
      refine ⟨gp,length,fun i ↦ ?_⟩; have e := sum_nonneg (s:=range k) fun j _ ↦ nn (i+2*j+1)
      dsimp [g,gap]; omega
    exact And.intro gp (And.intro length (And.intro joins (And.intro unique dense)))
  refine ⟨inv,?_⟩; intro lower upper dense
  let s := fun i : ℕ ↦ if i%n=0 then T else 0
  have perS : per s := by intro i; simp [s]
  have non i : 0≤s i := by dsimp [s,T]; split <;> omega
  have positive : 0<n := by dsimp [n]; omega
  have total : (∑ i∈range n,s i)=T := by
    have f i (h : i∈range n) : s i=if i=0 then T else 0 := by
      simp [s,Nat.mod_eq_of_lt (mem_range.mp h)]
    rw [sum_congr rfl f]; simp [mem_range.mpr positive]
  obtain ⟨_,_,j,_,d⟩ := inv s perS non total
  refine ⟨⟨_,d dense,fun i ↦ by rw [j]; linarith [non i]⟩,?_⟩
  rintro g ⟨p,size,_⟩; by_contra! no
  have sum := sum_le_sum (s:=range n) (fun i _ ↦ show g i+g (i+1)≤R-1 by have h := no i; omega)
  have rot := rotate n g p 1; simp_rw [add_comm 1] at rot
  rw [sum_add_distrib,rot,size,sum_const,card_range,nsmul_eq_mul] at sum; omega

end MathlibExt.Combinatorics.OddTranslateOutageSlack
