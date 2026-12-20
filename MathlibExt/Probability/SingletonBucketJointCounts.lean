/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Joint singleton counts in random hash tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31, p. 72. Vadhan specifies joint uniformity
on distinct queried keys. The occupancy count for isolation from all other keys and its factorial
moments are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingletonBucketJointCounts
open Finset Function
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I]

/-- **Isolated key.** A key is alone in its bucket if all keys with that value coincide
with it. This is a condition on the entire table, not just on its marked inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31, p. 72. The source defines joint
uniformity on specified distinct keys. Isolation also tests the unmarked keys. -/
def Alone (h : I → B) (i : I) := ∀ j, h j=h i → j=i

private noncomputable def splitTable (S : Finset I) :
    {h : I → B // ∀ i ∈ S, Alone h i} ≃
      (e : S ↪ B) × ({i : I // i ∉ S} → {b : B // b ∉ Set.range e}) := by
  classical
  let emb := fun h : {h : I → B // ∀ i ∈ S, Alone h i} ↦
    (⟨fun i ↦ h.val i,fun i j eq ↦ Subtype.ext (h.property j j.property i eq)⟩ : S ↪ B)
  let join := fun z : (e : S ↪ B) × ({i : I // i ∉ S} → {b : B // b ∉ Set.range e}) ↦
    fun i ↦ if m : i ∈ S then z.1 ⟨i,m⟩ else (z.2 ⟨i,m⟩).val
  refine ⟨fun h ↦ ⟨emb h,fun i ↦ ⟨h.val i,?_⟩⟩,fun z ↦ ⟨join z,?_⟩,?_,?_⟩
  · rintro ⟨j,eq⟩; exact i.property ((h.property j j.property i eq.symm) ▸ j.property)
  · intro i hi j eq; by_cases e : j ∈ S
    · have same : z.1 ⟨j,e⟩ = z.1 ⟨i,hi⟩ := by
        simpa only [join,dite_eq_left e,dite_eq_left hi] using eq
      exact congrArg Subtype.val (z.1.injective same)
    · exfalso; exact (z.2 ⟨j,e⟩).property ⟨⟨i,hi⟩,by simpa [join,e,hi] using eq.symm⟩
  · intro h; apply Subtype.ext; funext i; by_cases e : i ∈ S <;> simp [join,emb,e]; rfl
  · rintro ⟨e,f⟩
    have re : emb ⟨join ⟨e,f⟩,by
        intro i hi j eq; by_cases hj : j ∈ S
        · have same : e ⟨j,hj⟩ = e ⟨i,hi⟩ := by
            simpa only [join,dite_eq_left hj,dite_eq_left hi] using eq
          exact congrArg Subtype.val (e.injective same)
        · exfalso; exact (f ⟨j,hj⟩).property ⟨⟨i,hi⟩,by simpa [join,hi,hj] using eq.symm⟩⟩ = e := by
      ext i; simp [emb,join]
    apply Sigma.ext re; apply Function.hfunext rfl; intro i j eq; cases eq
    apply (Subtype.heq_iff_coe_eq (fun b ↦ by
      exact congrArg (fun t : S ↪ B ↦ b ∉ Set.range t) re |>.to_iff)).mpr; simp [join,i.property]

open Classical in
/-- **Simultaneous singleton count.** For a uniformly chosen map from $n$ keys to $q$
buckets, the number of maps isolating every one of $k$ specified keys is the falling
factorial $(q)_k$ times $(q-k)^{n-k}$. If $k>q$ the first factor vanishes. The count includes
the case with no unmarked keys using the convention $0^0=1$. Dividing by $q^n$ gives the
probability when the table space is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31, p. 72. Vadhan specifies finite joint
output laws. The count here is for the entire uniformly random map, not an arbitrary
pairwise-independent family. -/
theorem joint (S : Finset I) :
    #{h : I → B | ∀ i ∈ S, Alone h i} =
      (Fintype.card B).descFactorial S.card * (Fintype.card B-S.card)^(Fintype.card I-S.card) := by
  classical
  have size (e : S ↪ B) : Fintype.card {b : B // b ∉ Set.range e} = Fintype.card B-S.card := by
    rw [Fintype.card_subtype_compl]; have c := Fintype.card_congr (Equiv.ofInjective e e.injective)
    change Fintype.card B - Fintype.card (Set.range e) = _
    rw [← c,Fintype.card_coe]
  have eq := Fintype.card_congr (splitTable (B := B) S)
  rw [Fintype.card_subtype, Fintype.card_sigma] at eq
  simp only [Fintype.card_fun,size,Fintype.card_subtype_compl,Fintype.card_coe,sum_const,card_univ,
    smul_eq_mul,Fintype.card_embedding_eq] at eq; exact eq

open Classical in
/-- **Factorial moments of the isolated-key count.**
Let $I$ be a finite set of $n$ keys and $B$ a finite set of $q$ buckets, and for a map
$h : I \to B$ let $A(h)$ be the number of keys alone in their bucket (`Alone`). Summing over all
maps $h$, $\sum_h A(h) = n\,(q)_1\,(q-1)^{n-1}$ and
$\sum_h A(h)\,(A(h)-1) = n(n-1)\,(q)_2\,(q-2)^{n-2}$; that is,
$\sum_h (A(h))_r = (n)_r\,(q)_r\,(q-r)^{n-r}$ for $r = 1, 2$. Here $(m)_r$ is the falling
factorial, subtraction of natural numbers is truncated at $0$, and $0^0 = 1$. When there is at
least one map, dividing by the number $q^n$ of maps gives the first and second factorial moments
of $A$ for a uniformly random map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31, p. 72. Definition 3.31 concerns
independence at distinct queries. These occupancy moment identities for full uniform hashing are
proved here. -/
theorem moments :
    let n := Fintype.card I; let q := Fintype.card B
    let a := fun h : I → B ↦ #{i | Alone h i}
    (∑ h, a h) = n * (q.descFactorial 1 * (q-1)^(n-1)) ∧
      (∑ h, a h*(a h-1)) = n*(n-1)*(q.descFactorial 2 * (q-2)^(n-2)) := by
  classical
  intro n q a
  have one i : #{h : I → B | Alone h i} = q.descFactorial 1*(q-1)^(n-1) := by
    simpa [n,q] using joint (B := B) {i}
  have two i j (ne : i ≠ j) : #{h : I → B | Alone h i ∧ Alone h j} =
      q.descFactorial 2*(q-2)^(n-2) := by
    simpa [n,q,ne] using joint (B := B) {i,j}
  constructor
  · dsimp [a]; simp only [card_filter]; rw [sum_comm]; simp_rw [← card_filter,one]; simp [n]
  · have id (h : I → B) : a h*(a h-1) = ∑ i, ∑ j ∈ univ.erase i,
        if Alone h i ∧ Alone h j then 1 else 0 := by
      let T := univ.filter (Alone h)
      have row i : (∑ j ∈ univ.erase i, if Alone h i ∧ Alone h j then 1 else 0) =
          if Alone h i then a h-1 else 0 := by
        by_cases e : Alone h i
        · simp only [e,true_and,ite_true,← card_filter]
          have eq : (univ.erase i).filter (Alone h) = T.erase i := by ext; simp [T]
          rw [eq,card_erase_of_mem (by simpa [T] using e)]
        · simp [e]
      simp_rw [row]; rw [← sum_filter,sum_const]; simp [a]
    simp_rw [id]; rw [sum_comm]; apply Eq.trans (sum_congr rfl (fun i _ ↦ Finset.sum_comm))
    simp_rw [← card_filter]
    have val i : (∑ j ∈ univ.erase i, #{h : I → B | Alone h i ∧ Alone h j}) =
        (n-1)*(q.descFactorial 2*(q-2)^(n-2)) := by
      rw [sum_congr rfl (fun j hj ↦ two i j (ne_of_mem_erase hj).symm)]; simp [n]
    simp_rw [val]; simp [n,mul_assoc]

end MathlibExt.Probability.SingletonBucketJointCounts
