/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Finding pure keys in a bucket-weighted collision table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, address laws and collisions, pp. 64–67. Vadhan studies hashing and collisions. The
efficiencies and pure rows are assumed. Recognition of the pure rows and reconstruction are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PureBucketCollisionSupports
open Finset

/-- **Detected collision rate between independent address draws.** Given their two
address laws, a collision at bucket $k$ is registered with its own positive efficiency.
A diagonal entry uses independent replicates, not a draw compared to itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, address laws and collisions, pp. 64–67. Vadhan measures address collisions of keys.
The bucket-dependent sensitivity model is defined here. -/
noncomputable def detect {K : Type*} [Fintype K] (e p q : K → ℝ) := ∑ k,e k*p k*q k

/-- **Minimal collision supports find pure keys without supplying their names.**
Assume nonnegative normalized address rows on a finite bucket alphabet, positive bucket
efficiencies and at least one pure row per bucket. Order named keys by inclusion of the sets
of keys with which they can produce detected collisions. Minimal rows are precisely pure
rows. Two pure rows have the same support exactly when they use the same bucket. Within
that class the diagonal rate is the efficiency and normalized collision rates give its column.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, address laws and collisions, pp. 64–67. Vadhan treats address tables and two-key
collisions. The recognition of hidden pure rows and the weighted reconstruction are proved here.
-/
theorem reconstruct {I K : Type*} [Fintype K] [DecidableEq K] (p : I → K → ℝ) (e : K → ℝ)
    (nn : ∀ i k, 0 ≤ p i k) (norm : ∀ i, (∑ k, p i k) = 1) (pos : ∀ k, 0 < e k)
    (anchors : ∀ k, ∃ i, ∀ t, p i t = if t = k then 1 else 0) :
    let pure := fun i k ↦ ∀ t,p i t=if t = k then 1 else 0
    let G := fun i j ↦ detect e (p i) (p j)
    let le := fun i j ↦ ∀ o,0 < G i o → 0 < G j o
    (∀ i j,le i j ↔ ∀ t,0 < p i t → 0 < p j t) ∧
      (∀ i,(∀ j,le j i → le i j) ↔ ∃ k,pure i k) ∧
      (∀ i j k l,pure i k → pure j l → (le i j ↔ k=l)) ∧
      ∀ i k,pure i k → G i i=e k ∧ ∀ j,G j i/G i i=p j k := by
  classical
  intro pure G le
  have column i k (hi : pure i k) j : G j i=e k*p j k := by
    have hh : ∀ t,p i t=if t = k then 1 else 0 := hi
    simp [G,detect,hh,mul_ite]
  have hit i j : 0 < G i j ↔ ∃ k,0 < p i k ∧ 0 < p j k := by
    have ge k : 0 ≤ e k*p i k*p j k := mul_nonneg (mul_nonneg (pos k).le (nn i k)) (nn j k)
    constructor
    · intro h; by_contra! no
      have z k : e k*p i k*p j k=0 := by
        rcases (nn i k).eq_or_lt with eq|yes
        · rw [← eq,mul_zero,zero_mul]
        · rw [(no k yes).antisymm (nn j k),mul_zero]
      change 0 < ∑ k,e k*p i k*p j k at h; simp [z] at h
    · rintro ⟨k,a,b⟩; exact sum_pos' (fun t _ ↦ ge t) ⟨k,mem_univ _,mul_pos (mul_pos (pos k) a) b⟩
  have order i j : le i j ↔ ∀ t,0 < p i t → 0 < p j t := by
    constructor
    · intro bound k pk; obtain ⟨o,ho⟩ := anchors k
      have h := bound o (by rw [column o k ho]; exact mul_pos (pos k) pk)
      rw [column o k ho] at h; exact pos_of_mul_pos_right h (pos k).le
    · intro incl o h; obtain ⟨k,a,b⟩ := (hit i o).mp h; exact (hit j o).mpr ⟨k,incl k a,b⟩
  have single i k (hi : pure i k) t : 0 < p i t ↔ t=k := by rw [hi]; split_ifs <;> simp_all
  refine ⟨order,?_,?_,?_⟩
  · intro i; constructor
    · intro minimal; obtain ⟨k,pk⟩ : ∃ k,0 < p i k := by
        by_contra! h; have z k := (h k).antisymm (nn i k); have n := norm i; simp [z] at n
      obtain ⟨o,ho⟩ := anchors k
      have back : le o i := (order o i).mpr (fun t h ↦ (single o k ho t).mp h ▸ pk)
      have off t (ne : t≠k) : p i t=0 := by
        apply le_antisymm _ (nn i t); by_contra! h
        exact ne ((single o k ho t).mp ((order i o).mp (minimal o back) t h))
      have val := (sum_eq_single k (fun t _ ht ↦ off t ht) (by simp)).symm.trans (norm i)
      exact ⟨k,fun t ↦ by by_cases eq : t=k <;> simp [eq,val,off]⟩
    · rintro ⟨k,hi⟩ j le'; apply (order i j).mpr; intro t pt; obtain rfl := (single i k hi t).mp pt
      have off u (ne : u≠t) : p j u=0 := by
        apply le_antisymm _ (nn j u); by_contra! h
        exact ne ((single i t hi u).mp ((order j i).mp le' u h))
      have v := (sum_eq_single t (fun u _ hu ↦ off u hu) (by simp)).symm.trans (norm j); linarith
  · intro i j k l hi hj; rw [order]; simp_rw [single i k hi,single j l hj]; simp
  · intro i k hi; have d : G i i=e k := by rw [column i k hi,hi]; simp
    exact ⟨d,fun j ↦ by rw [column i k hi,d,mul_div_cancel_left₀ _ (pos k).ne']⟩

end MathlibExt.Combinatorics.PureBucketCollisionSupports
