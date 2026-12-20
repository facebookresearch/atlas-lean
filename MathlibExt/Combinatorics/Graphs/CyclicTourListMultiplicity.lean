/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Starting positions and orientations in undirected tour certificates -/

@[expose] public section
namespace TourLabels

/-- **Choose a starting position and direction in an indexed cyclic tour.**
For any $n$, a sequence $w$ indexed by `ZMod n` and a key $(a, d)$, the listing sends $i$ to
$w(a+i)$ when the direction $d$ is false and to $w(a-i)$ when $d$ is true. When $n>0$ the
index space is cyclic, so the indices wrap around from the last entry to the first.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.2 and the verification paragraph, pp. 204–205,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This reindexes the
sequence certificate in the Hamilton-cycle example. -/
def listing {V : Type*} {n : Nat} (w : ZMod n → V) (key : ZMod n × Bool) (i : ZMod n) :=
  w (if key.2 then key.1-i else key.1+i)

/-- **The $2n$ rooted directed listings of one simple tour are all distinct for $n\ge3$.**
Assume an injective cyclic sequence whose consecutive entries are adjacent in a symmetric
relation. Each start-direction choice gives the same vertex set and again joins adjacent
entries, including at wraparound. Comparing positions zero and one distinguishes all the
choices. If the original listing covers the graph, all these are Hamilton certificates.
This is a count for one given tour; the vertices alone do not determine its edge order.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.2 and the verification paragraph, pp. 204–205,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text verifies
Hamilton cycles using vertex sequences. The number of their reindexings and the role of the
size restriction are proved here. -/
theorem census {V : Type*} [DecidableEq V] (k : Nat) (w : ZMod (k + 3) → V)
    (inj : Function.Injective w) (R : V → V → Prop) (sym : ∀ {x y}, R x y → R y x)
    (tour : ∀ i, R (w i) (w (i + 1))) :
    (Finset.univ.image (listing w)).card=2*(k + 3) ∧ ∀ key,
      Set.range (listing w key)=Set.range w ∧ ∀ i, R (listing w key i) (listing w key (i + 1)) := by
  classical
  have nz : (2 : ZMod (k + 3)) ≠ 0 := by
    change ((2:Nat):ZMod (k + 3)) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have sep : Function.Injective (listing w) := by
    rintro ⟨a,d⟩ ⟨b,e⟩ eq
    have z := inj (congrFun eq 0); have o := inj (congrFun eq 1)
    have ab : a=b := by cases d <;> cases e <;> simpa using z
    subst b; cases d <;> cases e <;> try rfl
    · exfalso; apply nz; change a+1=a-1 at o; linear_combination o
    · exfalso; apply nz; change a-1=a+1 at o; linear_combination -o
  refine ⟨by rw [Finset.card_image_of_injective _ sep]; simp [Nat.mul_comm],?_⟩
  rintro ⟨a,d⟩; constructor
  · ext v; constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩; cases d with
      | false => exact ⟨i-a,by simp [listing]⟩
      | true => exact ⟨a-i,by simp [listing]⟩
  · intro i; cases d with
    | false => simpa [listing,add_assoc] using tour (a+i)
    | true =>
      have h := sym (tour (a-(i + 1)))
      simpa [listing,show a-(i + 1)+1=a-i by ring] using h

end TourLabels
