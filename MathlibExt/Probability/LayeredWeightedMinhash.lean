/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimum-rank sketches of integer-weighted sets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. Vadhan defines pairwise-independent
random functions and asks about collision agreement as a code parameter. Neither source passage
gives this weighted minimum-rank law.
-/

@[expose] public section
namespace MathlibExt.Probability.LayeredWeightedMinhash
open Finset Equiv
variable {X K : Type*} [LinearOrder X]

/-- **Lowest-ranked tag.** Permute the ranks of a finite nonempty tag set, select its
least rank and return the original tag. In weighted sketches the tag retains both a key
and a layer; reducing the tag to its key can introduce extra collisions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. The book discusses random hash
families, not minimum-rank sketches. This particular selection is defined here. -/
def pick (σ : Perm X) (S : Finset X) (hs : S.Nonempty) := σ.symm ((S.image σ).min' (hs.image _))

private lemma spec (σ : Perm X) (S : Finset X) (hs : S.Nonempty) (x : X) :
    pick σ S hs = x ↔ x ∈ S ∧ ∀ y ∈ S, σ x ≤ σ y := by
  unfold pick; rw [Equiv.symm_apply_eq,min'_eq_iff]; simp

/-- **Common winner criterion.** For any two nonempty finite tag sets ordered by one
permutation, their minimum tags agree exactly when the union's winning tag lies in their
intersection. This equivalence holds for every draw rather than only on average.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. The shared-winner characterization
is derived here. The source's collision question has a different hash family. -/
theorem common (σ : Perm X) (S T : Finset X) (hs : S.Nonempty) (ht : T.Nonempty) :
    let x := pick σ (S ∪ T) (hs.mono subset_union_left)
    pick σ S hs = pick σ T ht ↔ x ∈ S ∩ T := by
  intro x
  have W := (spec σ _ (hs.mono (subset_union_left (s₂ := T))) x).mp rfl
  constructor
  · intro e; let z := pick σ T ht; have a := (spec σ S hs z).mp e
    have b := (spec σ T ht z).mp rfl
    have un : x=z := (spec σ _ _ z).mpr ⟨mem_union_left _ a.1, fun i hi ↦
      (mem_union.mp hi).elim (a.2 i) (b.2 i)⟩
    exact un ▸ mem_inter.mpr ⟨a.1,b.1⟩
  · intro e; obtain ⟨xs,xt⟩ := mem_inter.mp e
    exact ((spec σ S hs x).mpr ⟨xs,fun i hi ↦ W.2 i (mem_union_left _ hi)⟩).trans
      ((spec σ T ht x).mpr ⟨xt,fun i hi ↦ W.2 i (mem_union_right _ hi)⟩).symm

/-- **Uniform winning tag on the union.** For uniform permutations of a finite ordered tag
space, each tag of any nonempty subset has the same winner count. Thus the count for any
event inside the subset, times its size, is its event size times the total number of seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. This exchangeability argument for
minima is local and does not assume pairwise independent outputs. -/
theorem uniform [Fintype X] (S E : Finset X) (hs : S.Nonempty) (sub : E ⊆ S) :
    #S * #{σ : Perm X | pick σ S hs ∈ E} = #E * Fintype.card (Perm X) := by
  let N := fun x ↦ #{σ : Perm X | pick σ S hs=x}
  have eq (a b : X) (ha : a ∈ S) (hb : b ∈ S) : N a=N b := by
    let t := Equiv.swap a b
    have stable (x : X) : x ∈ S → t x ∈ S := by
      intro hx; by_cases xa : x=a <;> by_cases xb : x=b <;>
        simp [t,Equiv.swap_apply_def,xa,xb,ha,hb,hx]
    apply card_equiv (Equiv.mulRight t); intro σ
    simp only [mem_filter,mem_univ,true_and,spec,Equiv.coe_mulRight,Perm.mul_apply]
    have tb : t b=a := Equiv.swap_apply_right ..
    rw [tb]; simp only [ha,hb,true_and]; constructor
    · intro h y hy; exact h _ (stable _ hy)
    · intro h y hy; simpa [t] using h (t y) (stable y hy)
  obtain ⟨a,ha⟩ := (show ∃ a, a ∈ S from hs)
  have mass (D : Finset X) : #{σ : Perm X | pick σ S hs ∈ D} = ∑ x ∈ D, N x := by
    dsimp [N]; simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro σ _; simp
  have event := mass E; have all := mass S
  have wt (σ : Perm X) : pick σ S hs ∈ S := ((spec σ S hs _).mp rfl).1
  rw [filter_true_of_mem (fun σ _ ↦ wt σ),card_univ] at all
  rw [sum_congr rfl fun x hx ↦ eq x a (sub hx) ha,sum_const,smul_eq_mul] at event
  rw [sum_congr rfl fun x hx ↦ eq x a hx ha,sum_const,smul_eq_mul] at all
  rw [event,all]; ring

/-- **Nested tags for integer weights.** Give key $i$ the initial segment of layers below its
weight, truncated at a finite maximum height. The size of this set is the sum of weights when
all weights obey the height cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. Vadhan's hashing question is on
ordinary keys. The weighted encoding into distinct tags is local. -/
def layers [Fintype K] (H : ℕ) (w : K → ℕ) := univ.filter fun t : K × Fin H ↦ t.2.val < w t.1

/-- **Weighted overlap formula for full tags.**
On finite keys with linearly ordered key-layer tags and weights at most a fixed integer height,
run both nonempty weighted inputs with the same uniform tag
permutation. Their equality count times the sum of coordinatewise maxima equals the number
of permutations times the sum of coordinatewise minima. Divide to obtain weighted Jaccard
similarity. The full tag, not just its key, is compared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §6.4, Problem 6.3(3), p. 204. Problem 6.3(3) asks about collision
probabilities as agreements. The min/max formula for this weighted sketch is proved here. -/
theorem weighted [Fintype K] (H : ℕ) [LinearOrder (K × Fin H)] (v w : K → ℕ) (hv : ∀ i, v i ≤ H)
    (hw : ∀ i, w i ≤ H) (ne : (layers H v).Nonempty) (nf : (layers H w).Nonempty) :
    (∑ i, max (v i) (w i)) *
      #{σ : Perm (K × Fin H) | pick σ (layers H v) ne = pick σ (layers H w) nf} =
      (∑ i, min (v i) (w i)) * Fintype.card (Perm (K × Fin H)) := by
  let S := layers H v; let T := layers H w
  have count (u : K → ℕ) (hu : ∀ i, u i ≤ H) : #(layers H u) = ∑ i, u i := by
    simp only [layers,card_filter,Fintype.sum_prod_type]; apply sum_congr rfl; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j<u i then 1 else 0) H,← sum_filter]
    have eq : (range H).filter (fun j ↦ j<u i) = range (u i) := by ext j; simp; grind [hu i]
    simp [eq]
  have lo : S ∩ T = layers H (fun i ↦ min (v i) (w i)) := by ext x; simp [S,T,layers,lt_min_iff]
  have hi : S ∪ T = layers H (fun i ↦ max (v i) (w i)) := by ext x; simp [S,T,layers,lt_max_iff]
  have u := uniform (S ∪ T) (S ∩ T) (ne.mono subset_union_left)
    (inter_subset_left.trans subset_union_left)
  have e : univ.filter (fun σ : Perm (K × Fin H) ↦ pick σ S ne = pick σ T nf) =
      univ.filter (fun σ ↦ pick σ (S ∪ T) (ne.mono subset_union_left) ∈ S ∩ T) := by
    ext σ; simp only [mem_filter,mem_univ,true_and]; exact common σ S T ne nf
  change _ * #{σ : Perm (K × Fin H) | pick σ S ne = pick σ T nf} = _; rw [e]
  rw [← count _ (fun i ↦ max_le (hv i) (hw i)),← hi,
    ← count _ (fun i ↦ (min_le_left ..).trans (hv i)),← lo]; exact u

end MathlibExt.Probability.LayeredWeightedMinhash
