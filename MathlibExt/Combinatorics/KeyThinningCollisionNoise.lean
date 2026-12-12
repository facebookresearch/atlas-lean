/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Thinned collision pair counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary collisions, pp. 66–67. Vadhan discusses
collisions in static hash tables. The thinning experiment on resident keys and its noise formula
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.KeyThinningCollisionNoise
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Collision-pair count after key thinning.** Represent each colliding unordered
key pair by its two-element endpoint set, included once. Among the retained keys count
those pairs with both endpoints retained. A fixed hash table supplies all pairs of
resident keys in a common bucket.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary collisions, pp. 66–67. Vadhan discusses
collisions under hashing. Here the collision pairs are fixed and resident keys are randomly
subsampled. -/
def observed (P : Finset (Finset I)) (S : Finset I) := #(P.filter (· ⊆ S))

/-- **Noise of the thinned collision count.** Suppose every endpoint set of up to
four keys survives jointly with probability $t$ to the power of its size, as for independent
retention at rate $t$. Let $M$ be the number of collision pairs and $W$ the number of ordered
distinct collision pairs sharing a key. The mean count is $Mt^2$ and the variance is
$Mt^2(1-t^2)+Wt^3(1-t)$. For positive $t$, dividing the count by $t^2$ is unbiased and
its variance is the displayed variance divided by $t^4$. The sampling law below is
specified by these inclusion masses; no independence beyond four keys is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary collisions, pp. 66–67. Vadhan studies
collision probabilities of address functions. The resident-key inclusion model and variance
identities here are proved here. -/
theorem noise (P : Finset (Finset I)) (two : ∀ e ∈ P, e.card = 2) (p : Finset I → ℝ) (t : ℝ)
    (inc : ∀ A : Finset I,A.card ≤ 4 → (∑ S,if A ⊆ S then p S else 0)=t^A.card) :
    let E := fun f : Finset I → ℝ ↦ ∑ S,p S*f S
    let M : ℝ := P.card
    let W : ℝ := ∑ e ∈ P, #{f ∈ P | f ≠ e ∧ ¬Disjoint e f}
    let v := M*t^2*(1-t^2)+W*t^3*(1-t)
    E (fun S ↦ (observed P S:ℝ))=M*t^2 ∧
      E (fun S ↦ ((observed P S:ℝ)-M*t^2)^2)=v ∧
      (0<t → E (fun S ↦ (observed P S:ℝ)/t^2)=M ∧
        E (fun S ↦ ((observed P S:ℝ)/t^2-M)^2)=v/t^4) := by
  classical
  intro E M W v
  let z := fun (A S : Finset I) ↦ if A ⊆ S then (1:ℝ) else 0
  have haveZ A (h : A.card≤4) : E (z A)=t^A.card := by simpa [E,z,mul_ite] using inc A h
  have ob S : (observed P S:ℝ)=∑ e ∈ P,z e S := by
    dsimp only [observed,z]; rw [card_filter]; push_cast; rfl
  have mean : E (fun S ↦ (observed P S:ℝ))=M*t^2 := by
    dsimp only [E]; simp_rw [ob,mul_sum]; rw [sum_comm]; change (∑ e ∈ P,E (z e))=_
    rw [sum_congr rfl (fun e he ↦ (haveZ e (by rw [two e he]; decide)).trans (by rw [two e he]))]
    simp [M]
  have joint (e f : Finset I) (he : e ∈ P) (hf : f ∈ P) :
      E (fun S ↦ z e S*z f S)=if e=f then t^2 else if Disjoint e f then t^4 else t^3 := by
    have pt S : z e S*z f S=z (e ∪ f) S := by dsimp [z]; split_ifs <;> simp_all
    simp_rw [pt,haveZ (e ∪ f) ((card_union_le ..).trans (by rw [two e he,two f hf]))]
    by_cases eq : e=f
    · subst f; simp [two e he]
    · by_cases dj : Disjoint e f
      · rw [ite_eq_right eq,ite_eq_left dj,card_union_of_disjoint dj,two e he,two f hf]
      · have non := not_disjoint_iff_nonempty_inter.mp dj
        have hlt : (e ∩ f).card<2 := by
          by_contra! g
          have a : e ∩ f=e := eq_of_subset_of_card_le inter_subset_left
            (by rw [two e he]; exact g)
          have sub : e ⊆ f := a ▸ inter_subset_right
          exact eq (eq_of_subset_of_card_le sub (by rw [two e he,two f hf]))
        have id := card_union_add_card_inter e f; have pos := card_pos.mpr non
        rw [ite_eq_right eq,ite_eq_right dj,
          show (e ∪ f).card=3 by rw [two e he,two f hf] at id; omega]
  have raw : E (fun S ↦ (observed P S:ℝ)^2)=M^2*t^4+M*(t^2-t^4)+W*(t^3-t^4) := by
    have pt S : (observed P S:ℝ)^2=∑ e ∈ P,∑ f ∈ P,z e S*z f S := by
      rw [ob,sq,sum_mul]; simp_rw [mul_sum]
    dsimp only [E]; simp_rw [pt,mul_sum]; rw [sum_comm]; simp_rw [sum_comm (s := univ) (t := P)]
    have cells e (he : e ∈ P) : (∑ f ∈ P,E (fun S ↦ z e S*z f S))=
        (P.card:ℝ)*t^4+(t^2-t^4)+(#{f ∈ P | f ≠ e ∧ ¬Disjoint e f}:ℕ)*(t^3-t^4) := by
      have term f (hf : f ∈ P) : E (fun S ↦ z e S*z f S)=t^4+(if f=e then t^2-t^4 else 0)+
          (if f ≠ e ∧ ¬Disjoint e f then t^3-t^4 else 0)  := by
        rw [joint e f he hf]; by_cases a : f=e
        · subst f; simp
        · by_cases dj : Disjoint e f <;> simp [a,Ne.symm a,dj]
      rw [sum_congr rfl term]; simp_rw [sum_add_distrib]; simp [he,← sum_filter]; ring
    change (∑ e ∈ P,∑ f ∈ P,E (fun S ↦ z e S*z f S))=_; rw [sum_congr rfl cells]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]; dsimp [M,W]; ring
  have norm : (∑ S,p S)=1 := by simpa using inc ∅ (by simp)
  have var : E (fun S ↦ ((observed P S:ℝ)-M*t^2)^2)=v := by
    have term S : p S*((observed P S:ℝ)-M*t^2)^2=p S*(observed P S:ℝ)^2-
        (2*M*t^2)*(p S*(observed P S:ℝ))+p S*(M*t^2)^2 := by ring
    dsimp only [E]; simp_rw [term,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm,one_mul]
    dsimp only [E] at mean raw; rw [mean,raw]; dsimp [v]; ring
  refine ⟨mean,var,?_⟩; intro pos
  constructor
  · dsimp only [E]; simp_rw [← mul_div_assoc,← sum_div]; change E _/t^2=_; rw [mean]; field_simp
  · have pt S : p S*((observed P S:ℝ)/t^2-M)^2=p S*((observed P S:ℝ)-M*t^2)^2/t^4 := by field_simp
    dsimp only [E]; simp_rw [pt,← sum_div]; rw [← var]

end MathlibExt.Combinatorics.KeyThinningCollisionNoise
