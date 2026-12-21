/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Joint monochromatic triple events

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.3.4, Definition 2.37 and random coloring, pp. 31–32, for
coloring the vertices with independent fair bits; §3.5.4, second moments, pp. 68–69, for expanding
the square of a sum into a double sum over pairs. The cited pages do not contain the joint
monochromatic triple counts. The calculations here concern three-vertex constraints under random
vertex colors, not edge-color Ramsey existence or a worst-case triangle bound. -/

@[expose] public section
namespace MathlibExt.Combinatorics.MonochromeTripleColorRisk
open Finset
variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T]

/-- **Single-color constraint on a vertex set.** All vertices in a marked triple must
have the same bit, but the bit is not specified. For nonempty sets satisfying this constraint
the bit is unique, a distinction used when two constraints overlap.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.3.4, Definition 2.37 and random coloring, pp. 31–32, for
coloring the vertices with independent fair bits; §3.5.4, second moments, pp. 68–69, for expanding
the square of a sum into a double sum over pairs. The constancy condition is defined here. -/
@[reducible] def mono (S : Finset V) (c : V → Bool) := ∃ b : Bool,∀ v ∈ S,c v=b

private theorem fixed (A B : Finset V) (a b : Bool) :
    #{c : V → Bool | (∀ i ∈ A,c i=a) ∧ (∀ i ∈ B,c i=b)}=
      if a=b ∨ Disjoint A B then 2^(Fintype.card V-(A ∪ B).card) else 0 := by
  classical
  let f := fun i (v : Bool) ↦ if (i ∈ A → v=a) ∧ (i ∈ B → v=b) then (1:ℕ) else 0
  have pt (c : V → Bool) : (if (∀ i ∈ A,c i=a) ∧ (∀ i ∈ B,c i=b) then 1 else 0)=∏ i,f i (c i) := by
    split_ifs with h; · symm; apply prod_eq_one; intro i _; exact ite_eq_left ⟨h.1 i,h.2 i⟩
    symm; by_contra nz; apply h; constructor <;> intro i hi <;> by_contra ne <;>
      exact nz (prod_eq_zero (mem_univ i) (ite_eq_right (by grind)))
  rw [card_filter]; simp_rw [pt]; rw [← Fintype.prod_sum f]; split_ifs with h
  · have row i : (∑ v,f i v)=if i ∈ A ∪ B then 1 else 2 := by
      have z : i ∈ A → i ∈ B → a=b := by
        intro x y; rcases h with h|h
        · exact h
        · exact (disjoint_left.mp h x y).elim
      cases a <;> cases b <;> by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> simp_all [f]
    simp_rw [row]; rw [prod_ite]
    have outside : univ.filter (fun x : V ↦ x ∉ (A ∪ B))=univ \ (A ∪ B) := by ext; simp
    simp only [prod_const,one_pow,one_mul,outside,card_sdiff_of_subset (subset_univ _),card_univ]
  · obtain ⟨ne,nd⟩ := not_or.mp h; obtain ⟨v,x,y⟩ := not_disjoint_iff.mp nd
    exact prod_eq_zero (mem_univ v) (by cases a <;> cases b <;> simp_all [f])

/-- **First two unnormalized moments of a weighted monochrome-triple score.** In a
finite family of three-vertex sets, joint monochromaticity has four feasible color pairs
for disjoint triples and just two for intersecting triples. All vertices outside their
union remain free. Summing these joint counts with the products of the signed triple
weights gives the exact second moment; the first moment follows from a triple paired
with itself. Division by the total number of colorings gives the uniform expectation.
Different labels may designate the very same triple and need not have the same weight.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.3.4, Definition 2.37 and random coloring, pp. 31–32, for
coloring the vertices with independent fair bits; §3.5.4, second moments, pp. 68–69, for expanding
the square of a sum into a double sum over pairs. The cited pages do not contain the joint
monochromatic triple counts. These calculations use joint three-vertex constraints, not a
deterministic lower bound on monochrome triangles in an edge coloring. -/
theorem moments (S : T → Finset V) (size : ∀ t, (S t).card = 3) (w : T → ℝ) :
    let n := Fintype.card V
    let pair := fun t u ↦ (if Disjoint (S t) (S u) then 4 else 2)*2^(n-(S t ∪ S u).card)
    let val := fun (c : V → Bool) ↦ ∑ t,@ite ℝ (mono (S t) c) (Classical.propDecidable _) (w t) 0
    (∀ t u,#{c : V → Bool | mono (S t) c ∧ mono (S u) c}=pair t u) ∧
      (∑ c,val c)=(∑ t,w t*(2*2^(n-3):ℕ)) ∧ (∑ c,(val c)^2)=∑ t,∑ u,w t*w u*(pair t u:ℕ) := by
  classical
  intro n pair val
  let ind := fun (t : T) (c : V → Bool) ↦ if mono (S t) c then (1:ℕ) else 0
  have ne t : (S t).Nonempty := card_pos.mp (by rw [size]; decide)
  have sumColors t c : ind t c=∑ b : Bool,if ∀ i ∈ S t,c i=b then 1 else 0 := by
    dsimp [ind]; by_cases m : mono (S t) c
    · obtain ⟨b,h⟩ := m; have only (v : Bool) : (∀ i ∈ S t,c i=v) ↔ b=v := by
        obtain ⟨i,inS⟩ := ne t; exact ⟨fun all ↦ (h i inS).symm.trans (all i inS),fun e ↦ e ▸ h⟩
      simp only [ite_eq_left (show mono (S t) c from ⟨b,h⟩)]; simp_rw [only]; simp
    · have no b : ¬∀ i ∈ S t,c i=b := fun h ↦ m ⟨b,h⟩; simp [m,no]
  have together t u : (∑ c,ind t c*ind u c)=pair t u := by
    have dot a b : (∑ c : V → Bool,(if ∀ i ∈ S t,c i=a then 1 else 0)*
        (if ∀ i ∈ S u,c i=b then 1 else 0))= if a=b ∨ Disjoint (S t) (S u) then
          2^(n-(S t ∪ S u).card) else 0 := by
      rw [← fixed,card_filter]; apply sum_congr rfl; intro c _; split_ifs <;> simp_all
    simp_rw [sumColors,sum_mul,mul_sum]; rw [sum_comm];
    simp_rw [sum_comm (s := (univ : Finset (V → Bool))) (t := (univ : Finset Bool)),dot]
    by_cases dj : Disjoint (S t) (S u) <;> simp [pair,dj]; ring
  have joint t u : #{c : V → Bool | mono (S t) c ∧ mono (S u) c}=pair t u := by
    rw [← together,card_filter]; apply sum_congr rfl; intro c _; dsimp [ind]; split_ifs <;> simp_all
  have single t : (∑ c,ind t c)=2*2^(n-3) := by
    have h := together t t
    have nd : ¬Disjoint (S t) (S t) := fun e ↦ (ne t).ne_empty (disjoint_self.mp e)
    have idem c : ind t c*ind t c=ind t c := by dsimp [ind]; split_ifs <;> decide
    simpa only [idem,pair,ite_eq_right nd,union_idempotent,size] using h
  have expr c : val c=∑ t,w t*(ind t c:ℕ) := by
    apply sum_congr rfl; intro t _; dsimp [ind]; split_ifs <;> simp_all
  refine ⟨joint,?_,?_⟩
  · simp_rw [expr]; rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [← mul_sum,← Nat.cast_sum,single]
  · have pt c : (val c)^2=∑ t,∑ u,w t*w u*((ind t c*ind u c:ℕ):ℝ) := by
      rw [expr,sq,sum_mul]; apply sum_congr rfl; intro t _
      rw [mul_sum]; apply sum_congr rfl; intro u _; push_cast; ring
    simp_rw [pt]; rw [sum_comm]; apply sum_congr rfl; intro t _
    rw [sum_comm]; apply sum_congr rfl; intro u _
    rw [← mul_sum,← Nat.cast_sum,together]

end MathlibExt.Combinatorics.MonochromeTripleColorRisk
