/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp finite collision floor for hashing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. Vadhan defines pairwise independence and uses
a collision upper bound for static hashing. The exact best worst-pair probability for arbitrary
finite families and its attainment are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OptimalUniversalCollisionFloor
open Finset Equiv
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Bucket size.** On a finite domain, count keys taking a prescribed hash value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. The source defines sampling from function
families. Bucket counts here refer to a particular deterministic table. -/
def count (h : X → Y) (y : Y) := #{x | h x = y}

/-- **Collision mass for an ordered pair.** Choose a seed from a finite nonnegative normalized
mass table and return the probability that the two queried keys share an output. The same
formula is defined for unnormalized tables for the intermediate counting identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. The source uses collisions for dictionary
construction. This finite-seed notation permits nonuniform weights. -/
noncomputable def pair {R : Type*} [Fintype R] (p : R → ℝ) (H : R → X → Y) (x z : X) :=
  ∑ s, if H s x = H s z then p s else 0

private lemma total (h : X → Y) : ∑ y, count h y = Fintype.card X := by
  simpa only [count,sum_const,nsmul_eq_mul,mul_one,card_univ,Nat.cast_id] using
    sum_fiberwise (s := (univ : Finset X)) h (fun _ ↦ (1 : ℕ))

private lemma pairs [DecidableEq X] (h : X → Y) (w : ℝ) :
    (∑ x, ∑ z, if x ≠ z ∧ h x = h z then w else 0) =
      ∑ y, (count h y : ℝ) * (count h y - 1) * w := by
  classical
  have row x : (∑ z, if x ≠ z ∧ h x = h z then w else 0) = (count h (h x)-1 : ℝ)*w := by
    let S := univ.filter (fun z ↦ h z = h x)
    have hx : x ∈ S := by simp [S]
    have eq : univ.filter (fun z ↦ x ≠ z ∧ h x = h z) = S.erase x := by ext z; simp [S,eq_comm]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_erase_of_mem hx,
      Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
    simp [S,count]
  simp_rw [row]; rw [← sum_fiberwise univ h (fun x ↦ (count h (h x)-1 : ℝ)*w)]
  apply sum_congr rfl; intro y _
  have eq : (∑ x with h x = y, (count h (h x)-1 : ℝ)*w) = ∑ _x ∈ univ.filter (fun x ↦ h x=y),
      (count h y-1 : ℝ)*w := sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  rw [eq,sum_const]; simp [count,mul_assoc]

private lemma bound (h : X → Y) (q : ℕ) :
    (2*q : ℝ)*Fintype.card X - Fintype.card Y*q*(q+1) ≤ ∑ y, (count h y : ℝ)*(count h y-1) := by
  have localBound (c : ℕ) : (2*q : ℝ)*c-q*(q+1) ≤ (c : ℝ)*(c-1) := by
    rcases le_or_gt c q with l | l
    · have h : (c : ℝ) ≤ q := by exact_mod_cast l
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (c:ℝ)-q ≤ 0)
        (by linarith : (c:ℝ)-(q+1) ≤ 0)]
    · have h : (q : ℝ)+1 ≤ c := by exact_mod_cast l
      nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℝ)-q) (by linarith : 0 ≤ (c:ℝ)-(q+1))]
  have s := sum_le_sum (s := (univ : Finset Y)) (fun y _ ↦ localBound (count h y))
  rw [sum_sub_distrib,← mul_sum,sum_const] at s
  have t : ∑ y, (count h y : ℝ) = Fintype.card X := by exact_mod_cast total h
  simpa only [t,card_univ,nsmul_eq_mul,mul_assoc] using s

/-- **Lower bound for every hash family.** Let a finite nonempty seed choose a function from
$N$ keys to $M$ buckets with any nonnegative unit-mass weights. If $N=Mq+r$, the sum of
collision probabilities over ordered distinct keys is at least $Mq(q-1)+2rq$. Equivalently
the bound is $2qN-Mq(q+1)$. It is strongest for the integer quotient $q=\lfloor N/M\rfloor$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. The source uses a two-universal upper
collision guarantee. The lower bound for arbitrary finite random families is proved here. -/
theorem floor_sum [DecidableEq X] {R : Type*} [Fintype R] (p : R → ℝ)
    (hp : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1)
    (H : R → X → Y) (q : ℕ) :
    (2*q : ℝ)*Fintype.card X-Fintype.card Y*q*(q+1) ≤
      ∑ x, ∑ z, if x = z then 0 else pair p H x z := by
  classical
  let b : ℝ := 2*q*Fintype.card X-Fintype.card Y*q*(q+1)
  have e (x z : X) : (if x = z then 0 else pair p H x z) =
      ∑ s, if x ≠ z ∧ H s x = H s z then p s else 0 := by by_cases h : x=z <;> simp [h,pair]
  simp_rw [e]; conv_rhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]; simp_rw [pairs,← sum_mul]
  have r := sum_le_sum (s := univ) fun s _ ↦ mul_le_mul_of_nonneg_right (bound (H s) q) (hp s)
  simpa only [← mul_sum,h1,mul_one] using r

/-- **Balanced tables attain the counting bound.** If every bucket of a finite hash table has
size $q$ or $q+1$, its number of ordered colliding distinct keys attains the lower bound.
This statement does not assume keys are already in random order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. The exact balanced-bucket equality for
unequal domain and range sizes is derived here. -/
theorem balanced [DecidableEq X] (h : X → Y) (q : ℕ) (hs : ∀ y, count h y = q ∨ count h y = q + 1) :
    (∑ x, ∑ z, if x ≠ z ∧ h x = h z then (1:ℝ) else 0) =
      2*q*Fintype.card X-Fintype.card Y*q*(q+1) := by
  classical
  rw [pairs]; have eq y : (count h y : ℝ)*(count h y-1)*1 = 2*q*(count h y)-q*(q+1) := by
    rcases hs y with a | a <;> rw [a] <;> push_cast <;> ring
  simp_rw [eq]; rw [sum_sub_distrib,← mul_sum,sum_const]
  have t : ∑ y, (count h y : ℝ) = Fintype.card X := by exact_mod_cast total h
  rw [t]; simp [mul_assoc]


omit [Fintype X] in
private lemma reindex (a b u v : X) (ab : a ≠ b) (uv : u ≠ v) :
    ∃ e : Perm X, e a = u ∧ e b = v := by
  classical
  let e := Equiv.swap a u
  have eb : e b ≠ u := by
    rw [← show e a = u from Equiv.swap_apply_left ..]; exact e.injective.ne ab.symm
  refine ⟨e.trans (Equiv.swap (e b) v),?_,?_⟩
  · simp only [Equiv.trans_apply, e, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne eb.symm uv
  · simp [e]

/-- **Permuting the keys makes balanced hashing optimal for every pair.** For a finite table
whose bucket occupancies are all $q$ or $q+1$, draw a uniform permutation of the keys before
hashing. On every ordered pair of distinct keys the resulting collision probability, times
$N(N-1)$, is $2qN-Mq(q+1)$, where $N$ is the key count and $M$ is the bucket count. Since
this realizes the lower bound on the average, no other family can lower the worst pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. This achieving distribution uses a balanced
deterministic table and uniform key permutations, not the book's finite-field family. -/
theorem symmetric [DecidableEq X] (h : X → Y) (q : ℕ)
    (hs : ∀ y, count h y = q ∨ count h y = q + 1) (a b : X) (ab : a ≠ b) :
    let N : ℝ := Fintype.card X
    let p := fun _ : Perm X ↦ (Fintype.card (Perm X) : ℝ)⁻¹
    let H := fun (σ : Perm X) x ↦ h (σ x)
    N*(N-1)*pair p H a b = 2*q*N-Fintype.card Y*q*(q+1) := by
  classical
  intro N p H
  have same (x z : X) (hx : x ≠ z) : pair p H x z = pair p H a b := by
    obtain ⟨e,ea,eb⟩ := reindex a b x z ab hx
    apply Fintype.sum_equiv (Equiv.mulRight e); intro σ
    change (if h (σ x) = h (σ z) then _ else _) = (if h (σ (e a)) = h (σ (e b)) then _ else _)
    rw [ea,eb]
  have agg (σ : Perm X) : (∑ x, ∑ z, if x ≠ z ∧ h (σ x) = h (σ z) then (1:ℝ) else 0) =
      2*q*N-Fintype.card Y*q*(q+1) := by
    apply Eq.trans _ (balanced h q hs)
    apply Fintype.sum_equiv σ; intro x; apply Fintype.sum_equiv σ; intro z
    simp only [ne_eq,EmbeddingLike.apply_eq_iff_eq]
  have one (x z : X) : (if x=z then (0:ℝ) else pair p H a b) =
      (∑ σ : Perm X, (if x ≠ z ∧ h (σ x) = h (σ z) then (1:ℝ) else 0) * p σ) := by
    by_cases e : x=z
    · simp [e]
    · rw [ite_eq_right e,← same x z e]; unfold pair; apply sum_congr rfl; intro σ _
      by_cases y : h (σ x) = h (σ z) <;> simp [e,y,H]
  have row x : (∑ z : X, if x=z then 0 else pair p H a b) = (N-1)*pair p H a b := by
    have del : univ.filter (fun z : X ↦ x ≠ z) = univ.erase x := by ext; simp [ne_comm]
    have non : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [sum_ite]; simp only [sum_const_zero,zero_add,del,sum_const,card_erase_of_mem (mem_univ _),
      card_univ,nsmul_eq_mul,Nat.cast_sub non,Nat.cast_one,N]
  have tot : (∑ x : X, ∑ z : X, if x=z then 0 else pair p H a b) = N*(N-1)*pair p H a b := by
    simp only [row,sum_const,card_univ,nsmul_eq_mul,N,mul_assoc]
  rw [← tot]; simp_rw [one]; conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]; simp_rw [← sum_mul,agg]
  have nz : (Fintype.card (Perm X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [p,sum_const,card_univ,nsmul_eq_mul]; field_simp

/-- **Explicit balanced domain.** Take $q$ full copies of a finite set of $m$ buckets and one
extra copy of its first $r≤m$ buckets. Projection gives exactly $q+1$ keys in the first $r$
buckets and $q$ in every other bucket. Combining this table with relabeling attains the floor
for every positive bucket count and every Euclidean quotient and remainder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. This balanced construction for nondivisible
sizes is local; it is not credited to the static dictionary analysis. -/
theorem construction (q m r : ℕ) (hr : r ≤ m) :
    let h : ((Fin q × Fin m) ⊕ Fin r) → Fin m := Sum.elim Prod.snd (Fin.castLE hr)
    ∀ y, count h y = q + if y.val < r then 1 else 0 := by
  intro h y
  rw [count,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have first : (∑ x : Fin q, ∑ j : Fin m, if h (.inl (x,j)) = y then 1 else 0) = q := by
    change (∑ _ : Fin q, ∑ j : Fin m, if j=y then (1:ℕ) else 0) = q
    simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
  rw [first]; congr 1; by_cases hy : y.val < r
  · let i : Fin r := ⟨y.val,hy⟩
    have eq (k : Fin r) : h (.inr k) = y ↔ k=i := by
      change Fin.castLE hr k = y ↔ _; simp [Fin.ext_iff,i]
    simp [eq,hy]
  · have neq (k : Fin r) : h (.inr k) ≠ y := by
      intro he; have e := congrArg Fin.val he; change k.val = y.val at e; omega
    simp [neq,hy]

end MathlibExt.Probability.OptimalUniversalCollisionFloor
