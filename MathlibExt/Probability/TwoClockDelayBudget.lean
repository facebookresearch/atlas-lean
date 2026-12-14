/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Two phase-uniform delay banks with different optimal-mean deadlines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan formulates finite-seed sampling. The paired modular delay
designs, simultaneous uniformity, and average-delay optimality are local.
-/

@[expose] public section

namespace MathlibExt.Probability.TwoClockDelayBudget
open Finset

private def bill (m n : ℕ) (f : ℕ → ℕ → ℤ) := ∑ j∈range n,∑ i∈range m,f i j

private theorem rotate (m a : ℕ) (f : ℕ → ℤ) :
    (∑ i∈range m,f ((a+i)%m))=∑ i∈range m,f i := by
  have wrap := sum_range_add (fun x ↦ f (x%m)) a m
  have other := sum_range_add (fun x ↦ f (x%m)) m a
  rw [Nat.add_comm a m] at wrap
  have per (i : ℕ) : f ((m+i)%m)=f (i%m) := by simp
  simp only [per] at other
  have init : (∑ i∈range m,f (i%m))=∑ i∈range m,f i := sum_congr rfl (fun i hi ↦ by rw
      [Nat.mod_eq_of_lt (mem_range.mp hi)])
  linarith only [wrap,other,init]

private theorem blocks (m q : ℕ) (f : ℕ → ℤ) :
    (∑ i∈range (q*m),f (i%m))=q*(∑ i∈range m,f i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,sum_range_add,ih]; have per (i) : f ((q*m+i)%m)=f (i%m) := by simp
    simp only [per,rotate m 0 f |> (by simpa only [Nat.zero_add] using ·),Nat.cast_succ]; ring

/-- **A delay bank uniformizes two separate clock phases.**
Choose the two seed coordinates independently and uniformly below $m$ and $n$.
Wait the nonnegative integer time assigned to that ticket. On each clock separately the
output residue must be uniform. Equality of all integer test totals expresses the exact
histogram and does not require the two phases to be independent. Bank entries outside
the stated rectangle do not participate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers built from finite uniform seeds. This
simultaneous phase-sampling contract is local. -/
def balanced (m n : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ,
    (∑ j∈range n,∑ i∈range m,f (d i j%m))=n*(∑ t∈range m,f t) ∧
    (∑ j∈range n,∑ i∈range m,f (d i j%n))=m*(∑ t∈range n,f t)

private theorem point (m q k : ℕ) :
    let n := q*m+1
    (k%n : ℕ)+(n:ℤ)*((k%m:ℕ)-(k%n%m:ℕ):ℤ) ≤ (k:ℤ) := by
  intro n; let j := k%n; let b := k/n
  have e : k=j+n*b := (Nat.mod_add_div ..).symm
  have phase : k%m=(j%m+b)%m := by
    conv_lhs => rw [e]
    rw [show j+n*b=q*b*m+(j+b) by dsimp [n]; ring,Nat.mul_add_mod_self_right,Nat.mod_add_mod]
  have bound : (k%m:ℕ)≤j%m+b := phase ▸ Nat.mod_le ..
  have size : (k:ℤ)=(j:ℤ)+(n:ℤ)*b := by exact_mod_cast e
  have bd : (k%m:ℕ) ≤ (j%m:ℕ)+(b:ℤ) := by exact_mod_cast bound
  change (j:ℤ)+(n:ℤ)*((k%m:ℕ)-(j%m:ℕ):ℤ)≤_
  rw [size]
  nlinarith only [mul_le_mul_of_nonneg_left bd (by positivity : (0:ℤ)≤n)]

/-- **Minimizing average waiting time need not exclude a full-period delay on two clocks.**
Let $m≥2$ and $n=qm+1$ with $q≥1$. On a rectangular bank of equiprobable seeds, demand
uniform residues modulo each period. A short optimal bank simply adds its seed indices,
never waiting more than $m+n-2$. Another optimal bank normally waits the longer-clock
seed index, but on its very last column makes as many additional full turns as the
shorter-clock index. It reaches $mn-1$ on one ticket. Both banks have the very same
minimum total delay among *all* banks with those two residue histograms. The long wait
is not a necessary price of optimality: the short bank certifies otherwise. Separate
phase tests are meant here, not a requirement of a uniform joint residue pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan formulates sampling with finite seeds. The two
mean-optimal timing laws and their very different maximal waits are derived here. -/
theorem optima (m q : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    let n := q*m+1
    let short := fun i j : ℕ ↦ i+j
    let long := fun i j : ℕ ↦ if j+1=n then j+n*i else j
    let total := fun d : ℕ → ℕ → ℕ ↦ ∑ j∈range n,∑ i∈range m,(d i j : ℤ)
    balanced m n short ∧ balanced m n long ∧ total short=total long ∧
      (∀ d,balanced m n d → total long≤total d) ∧
      short (m-1) (n-1)=m+n-2 ∧ long (m-1) (n-1)=m*n-1 := by
  intro n short long total
  have mp : 0<m := by omega
  have np : 0<n := by dsimp [n]; omega
  have mn : m < n := by dsimp [n]; nlinarith only [Nat.mul_le_mul_right m hq]
  have top : n-1=q*m := by simp [n]
  have last (i) : long i (q*m)=q*m+n*i := by simp [long,n]
  have away (i j : ℕ) (lt : j<q*m) : long i j=j := by simp [long,n,show j≠q*m by omega]
  have sh : balanced m n short := by
    intro f; constructor
    · have per (j) : (∑ i∈range m,f (short i j%m))=∑ i∈range m,f i := by
        simpa [short,add_comm j] using rotate m j f
      simp only [per,sum_const,card_range,nsmul_eq_mul]
    · rw [sum_comm]; have per (i) : (∑ j∈range n,f (short i j%n))=∑ j∈range n,f j := rotate n i f
      simp only [per,sum_const,card_range,nsmul_eq_mul]
  have loN (i j : ℕ) (hj : j < n) : long i j%n=j := by
    dsimp [long]; split_ifs with h
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    · exact Nat.mod_eq_of_lt hj
  have loM (i : ℕ) (hi : i < m) : long i (q*m)%m=i := by
    rw [last,show q*m+n*i=(q+q*i)*m+i by dsimp [n]; ring]; simp [Nat.mod_eq_of_lt hi]
  have lg : balanced m n long := by
    intro f; constructor
    · change (∑ j∈range (q*m+1),∑ i∈range m,f (long i j%m))=_
      rw [sum_range_succ]
      have body : (∑ j∈range (q*m),∑ i∈range m,f (long i j%m))=m*(∑ j∈range (q*m),f (j%m)) := by
        rw [mul_sum]; apply sum_congr rfl; intro j hj; simp [away _ _ (mem_range.mp hj)]
      have endBlock : (∑ i∈range m,f (long i (q*m)%m))=∑ i∈range m,f i := sum_congr rfl (fun i
          hi ↦ by rw [loM i (mem_range.mp hi)])
      rw [body,endBlock,blocks]; dsimp [n]; ring
    · rw [mul_sum]; apply sum_congr rfl; intro j hj; simp [loN _ _ (mem_range.mp hj)]
  let pot := fun (k : ℕ) ↦ (k%n:ℕ)+(n:ℤ)*((k%m:ℕ)-(k%n%m:ℕ):ℤ)
  have constant (d : ℕ → ℕ → ℕ) (h : balanced m n d) :
      bill m n (fun i j ↦ pot (d i j)) =
        m*(∑ j∈range n,((j:ℤ)-(n:ℤ)*(j%m:ℕ)))+n*(n*(∑ i∈range m,(i:ℤ))) := by
    have e (k) : pot k=((k%n:ℕ)-(n:ℤ)*(k%n%m:ℕ))+(n:ℤ)*(k%m:ℕ) := by dsimp [pot]; ring
    simp only [bill,e,sum_add_distrib,←mul_sum]
    rw [(h (fun j ↦ (j:ℤ)-(n:ℤ)*(j%m:ℕ))).2,(h (fun i ↦ (i:ℤ))).1]
  have tight (d : ℕ → ℕ → ℕ) (h : ∀ i < m,∀ j < n,pot (d i j)=d i j) :
      bill m n (fun i j ↦ pot (d i j))=total d :=
    sum_congr rfl (fun j hj ↦ sum_congr rfl (fun i hi ↦ h i (mem_range.mp hi) j (mem_range.mp hj)))
  have sExact (i j) (hi : i < m) (hj : j < n) : pot (short i j)=short i j := by
    dsimp only [short,pot]; by_cases below : i+j < n
    · rw [Nat.mod_eq_of_lt below]; ring
    · let u := i+j-n; have eq : i+j=n+u := by dsimp [u]; omega
      have un : u<n := by omega
      have um : u+1<m := by omega
      have turn : n+u=q*m+(u+1) := by dsimp [n]; omega
      rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt un,turn,Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt um,Nat.mod_eq_of_lt (by omega : u < m)]
      dsimp [n]; ring
  have lExact (i j) (hi : i < m) (hj : j < n) : pot (long i j)=long i j := by
    dsimp only [pot]; rw [loN _ _ hj]; by_cases endJ : j=q*m
    · subst j
      rw [loM i hi,last]
      simp only [Nat.mul_mod_left,Nat.cast_zero,sub_zero]
      push_cast
      ring
    · rw [away _ _ (by dsimp [n] at hj; omega)]; ring
  refine ⟨sh,lg,?_,?_,?_,?_⟩
  · rw [←tight short (fun i hi j hj ↦ sExact i j hi hj),←tight long (fun i hi j hj ↦ lExact i j
      hi hj),constant short sh,constant long lg]
  · intro d hd
    rw [←tight long (fun i hi j hj ↦ lExact i j hi hj),constant long lg,←constant d hd]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i _
    exact point m q (d i j)
  · dsimp [short]; omega
  · rw [top,last]; have e : m=m-1+1 := by omega
    dsimp [n]
    nlinarith only [congrArg (fun x ↦ x*(q*m+1)) e,Nat.sub_add_cancel (by nlinarith : 1≤m*(q*m+1))]

end MathlibExt.Probability.TwoClockDelayBudget
