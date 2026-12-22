/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem packed (s : Finset ℕ) (k : ℕ) (room : ∀ i ∈ s, i ≤ k) :
    (s.card:ℤ)*((s.card:ℤ)-1) ≤ ∑ i∈s,2*((k:ℤ)-i) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s lt ih =>
    have ne : a∉s := fun h => (lt a h).false
    have ak := room a (mem_insert_self ..)
    have sub : s⊆Icc (a+1) k := fun x hx => mem_Icc.mpr
      ⟨lt x hx,room x (mem_insert_of_mem hx)⟩
    have sz := card_le_card sub; rw [Nat.card_Icc] at sz
    have size : (s.card:ℤ)≤(k:ℤ)-a := by omega
    have old := ih (fun x hx => room x (mem_insert_of_mem hx))
    rw [card_insert_of_notMem ne,sum_insert ne]; push_cast; nlinarith only [old,size]

/-- **Half-tick regret hidden by two integer offer audits has a sharp triangular bound.**
Prices are nonnegative integers. Each hint is indexed by its lower price $a$, distinct across
hints, and has an upper price $b_a>a$; upper prices may repeat. Let
$T_{a,b}(x)=\max(0,\min(x-2a,2b-x))$ and let $D(x)=\sum_a T_{a,b_a}(x)$ over the hints, so that
$D=0$ when there are no hints. For every nonnegative integer $k$, with $c$ the number of hints
centered at the half-tick, that is with $a+b_a=2k+1$, we have $2D(2k+1)=D(2k)+D(2k+2)+2c$, and
$D(2k)$ and $D(2k+2)$ are each at least $c(c-1)$. The missed loss need not be detectable by any
integer audit: for each positive even $n$, take the hints $(i,2n-1-i)$ for $0\le i<n$ and swap
the upper prices of the hints with indices $2j$ and $2j+1$. Both books have the same tickets and
the same number of hints, they agree at $x=2u$ for every nonnegative integer $u$, and the original
exceeds the swapped one by $n$ at $x=2n-1$.

Read with at least one hint, a uniform ticket offering one of the two prices of a uniformly
chosen hint, the hint being disclosed before a known alternative paying $x/2$ must be accepted
or declined, and a seller with foresight taking the higher offer, $D(x)$ is the seller's loss
relative to foresight multiplied by four times the number of hints; the theorem proves the
statements about $D$ above, not this model.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1 and the chapter opening, p. 207, set up products of
finite probability spaces, possibly with different factors. The uniform laws on the hints and on
the two endpoints are chosen here. The hidden half-tick bound and the all-integer pairing aliases
are proved here. -/
theorem half_tick_hint_regret :
    let T := fun (a b : ℕ) (x : ℤ) => max 0 (min (x-2*a) (2*b-x))
    let D := fun (s : Finset ℕ) (b : ℕ → ℕ) x => ∑ a∈s,T a (b a) x
    (∀ (s : Finset ℕ) (b : ℕ → ℕ) (k : ℕ),(∀ a∈s,a<b a) →
      let c : ℤ := (s.filter (fun a => a+b a=2*k+1)).card
      let x := 2*(k:ℤ)
      2*D s b (x+1)=D s b x+D s b (x+2)+2*c ∧ c*(c-1)≤min (D s b x) (D s b (x+2))) ∧
      ∀ m : ℕ,let k := 2*m+1
        let V := fun (sw : Bool) (z : ℤ) => ∑ j∈range (m+1),
          let a := 2*j; let b := 2*k+1-a
          if sw then T a (b-1) z+T (a+1) b z else T a b z+T (a+1) (b-1) z
        (∀ u : ℕ,V true (2*u)=V false (2*u)) ∧
          V false (2*k+1)=V true (2*k+1)+2*(m+1:ℤ) := by
  intro T D
  have law (s : Finset ℕ) (b : ℕ → ℕ) (k : ℕ) (good : ∀ a∈s,a<b a) :
      let z := s.filter (fun a => a+b a=2*k+1); let c : ℤ := z.card; let x := 2*(k:ℤ)
      2*D s b (x+1)=D s b x+D s b (x+2)+2*c ∧ c*(c-1)≤min (D s b x) (D s b (x+2)) := by
    intro z c x
    have each a (ha : a∈s) : 2*T a (b a) (x+1)=T a (b a) x+T a (b a) (x+2)+
        2*(if a+b a=2*k+1 then 1 else 0) := by
      have width := good a ha; dsimp only [T,x]; split_ifs <;> omega
    have id := sum_congr rfl each
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,sum_boole] at id
    have tags a (ha : a∈z) : a≤k ∧ T a (b a) x=2*((k:ℤ)-a) ∧
        T a (b a) (x+2)=2*((k:ℤ)-a) := by
      obtain ⟨h,center⟩ := mem_filter.mp ha; have width := good a h; dsimp only [T,x]; omega
    have count := packed z k (fun a ha => (tags a ha).1)
    have sub : z⊆s := filter_subset ..
    refine ⟨id,le_min ?_ ?_⟩
    · exact count.trans ((sum_congr rfl (fun a ha => (tags a ha).2.1.symm)).le.trans
        (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => le_max_left ..)))
    · exact count.trans ((sum_congr rfl (fun a ha => (tags a ha).2.2.symm)).le.trans
        (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => le_max_left ..)))
  refine ⟨law,?_⟩
  intro m k V
  have bound j (hj : j∈range (m+1)) : 2*j+1≤k := by
    have h := mem_range_succ_iff.mp hj; dsimp only [k]; omega
  constructor
  · intro u; dsimp only [V,ite_true,ite_false]; apply sum_congr rfl; intro j hj
    have h := bound j hj; dsimp only [T]; by_cases l : u≤k <;> omega
  · have each j (hj : j∈range (m+1)) :
        T (2*j) (2*k+1-2*j) (2*k+1)+T (2*j+1) (2*k+1-2*j-1) (2*k+1)=
        (T (2*j) (2*k+1-2*j-1) (2*k+1)+T (2*j+1) (2*k+1-2*j) (2*k+1))+2 := by
      have h := bound j hj; dsimp only [T]; omega
    have h := sum_congr rfl each
    simpa [V,sum_add_distrib,nsmul_eq_mul,mul_comm] using h

end MathlibExt.Probability
