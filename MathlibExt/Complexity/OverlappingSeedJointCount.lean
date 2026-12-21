/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Exact joint acceptance for two seed views with shared coordinates -/

@[expose] public section
namespace SeedOverlap

/-- **Count accepting private assignments after freezing the common seed slice.**
A view receives the shared bits and its own private bits. More generally both may range
over arbitrary finite enumerated types. Multiple different private seeds are counted even
if the view produces the same answer on them.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.2.2, Definition 16.16 and proof of Lemma 16.19, pp. 290–291,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the fixed-overlap counting
profile for one projected computation. -/
def profile {S U : Type*} [Fintype U] (f : S → U → Bool) (s : S) : ℚ :=
  ∑ u, ((f s u).toNat : ℚ)

/-- **Count joint successes on the full product seed space.**
This counts the triples $(s,u,v)$ at which both views accept (zero when a factor is empty).
Under the uniform product law the two outputs are conditionally independent given the shared
slice $s$, but they need not be independent unconditionally. Counts are rational to allow
signed differences of the profiles in the criterion below.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.2.2, Definition 16.16 and proof of Lemma 16.19, pp. 290–291,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This counts two evaluations using
possibly overlapping parts of one seed. -/
def joint {S U V : Type*} [Fintype S] [Fintype U] [Fintype V] (f : S → U → Bool)
    (g : S → V → Bool) : ℚ := ∑ s, ∑ u, ∑ v, (((f s u && g s v).toNat : Nat) : ℚ)

/-- **Shared-slice profile differences exactly measure the failure of independence.**
With nonempty finite shared and private seed spaces and the uniform product law, joint
successes sum as the product of the two private counts at each shared seed. The centered
cross-product of the totals, doubled, is the sum over all ordered shared-seed pairs of
the products of the two profile differences. Thus independence of the two Boolean outputs
is equivalent to this signed sum vanishing; disjoint private positions alone do not suffice.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.2.2, Definition 16.16 and proof of Lemma 16.19, pp. 290–291,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses overlapping projections
in the NW generator. This exact joint count and criterion describe two views only, not
pseudorandomness of the generator. -/
theorem correlation {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
    [Nonempty S] [Nonempty U] [Nonempty V] (f : S → U → Bool) (g : S → V → Bool) :
    let a := profile f; let b := profile g
    let d := ∑ s, ∑ t, (a s-a t)*(b s-b t)
    joint f g=∑ s, a s*b s ∧
      d=2*((Fintype.card S:ℚ)*joint f g-(∑ s,a s)*(∑ t,b t)) ∧
      (d=0 ↔ joint f g/(Fintype.card S*Fintype.card U*Fintype.card V:ℚ)=
        ((∑ s,a s)/(Fintype.card S*Fintype.card U:ℚ))*
          ((∑ t,b t)/(Fintype.card S*Fintype.card V:ℚ))) := by
  intro a b d
  have count : joint f g=∑ s, a s*b s := by
    unfold joint; apply Finset.sum_congr rfl; intro s _
    dsimp [a,b,profile]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
    cases f s u <;> cases g s v <;> norm_num
  have expand : d=2*((Fintype.card S:ℚ)*joint f g-(∑ s,a s)*(∑ t,b t)) := by
    dsimp only [d]; simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
    simp [←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,count]; ring
  refine ⟨count,expand,?_⟩
  have ns : (Fintype.card S:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have nu : (Fintype.card U:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have nv : (Fintype.card V:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [expand]; field_simp; constructor <;> intro h <;> nlinarith

end SeedOverlap
