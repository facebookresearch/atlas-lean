/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.QueryAlgorithms

open Finset
open scoped BigOperators

/-- **Inputs for complete NAND trees.** A zero-height tree reads one bit. An input for the
next height gives an input for each of its two children.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242. -/
def NandInput : ℕ → Type
  | 0 => Bool
  | d+1 => NandInput d × NandInput d

/-- **Random evaluation orders for a NAND tree.** Each internal node receives a bit deciding
which child to inspect first. All such orderings have equal probability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242. -/
def NandCoins : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × NandCoins d × NandCoins d

instance (d) : Fintype (NandCoins d) := by induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih => exact @instFintypeProd _ _ inferInstance (@instFintypeProd _ _ ih ih)
instance (d) : Nonempty (NandCoins d) := by induction d with
  | zero => exact ⟨()⟩
  | succ d ih => exact ⟨true,Classical.choice ih,Classical.choice ih⟩

/-- **Recursive NAND value.** A pair of child inputs evaluates to false precisely when both
children evaluate to true.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242. -/
def nandValue : (d : ℕ) → NandInput d → Bool
  | 0, b => b
  | d+1,x => !(nandValue d x.1 && nandValue d x.2)

/-- **Random-order NAND evaluation.** On an input and a choice of orders, return the Boolean
output together with the number of inspected leaves. A false first child settles the gate;
the other child is queried only after a true first result.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242. -/
def runNand : (d : ℕ) → NandInput d → NandCoins d → Bool × ℕ
  | 0,x,_ => (x,1)
  | d+1,x,c =>
    let combine (a : Bool × ℕ) (next : Unit → Bool × ℕ) : Bool × ℕ :=
      if a.1 then let b := next (); (!b.1,a.2+b.2) else (true,a.2)
    if c.1 then combine (runNand d x.1 c.2.1) (fun _ => runNand d x.2 c.2.2)
      else combine (runNand d x.2 c.2.2) (fun _ => runNand d x.1 c.2.1)

private lemma correct (d) (x : NandInput d) (c : NandCoins d) :
    (runNand d x c).1 = nandValue d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases c with ⟨b,l,r⟩; cases b <;> simp [runNand,ih,nandValue] <;> grind

private noncomputable def bounds : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | d+1 => (2*(bounds d).2,(bounds d).1+(bounds d).2/2)

private lemma prodAvg {d} (g : Bool → NandCoins d → NandCoins d → ℝ) :
    (𝔼 c : NandCoins (d+1), g c.1 c.2.1 c.2.2) = 𝔼 b, 𝔼 l, 𝔼 r, g b l r := by
  change (𝔼 c : Bool × NandCoins d × NandCoins d, g c.1 c.2.1 c.2.2) = _
  rw [← univ_product_univ,expect_product]; apply expect_congr rfl; intro b _
  rw [← univ_product_univ,expect_product]

/-- **Output-specific query bounds for random NAND evaluation.** Let $F_0=T_0=1$ and put
$F_{d+1}=2T_d$, $T_{d+1}=F_d+T_d/2$. Randomly ordering the children independently gives the
correct output for every order. Its expected leaf count on a fixed input is at most $F_d$ for
a false output and $T_d$ for a true one. In particular at height two the cost is at most three.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242.
Only the recursion and the four-leaf upper bound are asserted. -/
theorem recursive_nand_cost_bound :
    ∃ B : ℕ → ℝ × ℝ, B 0 = (1,1) ∧ (∀ d, B (d+1) = (2*(B d).2,(B d).1+(B d).2/2)) ∧
      (∀ d (x : NandInput d), (∀ c, (runNand d x c).1 = nandValue d x) ∧
        (𝔼 c : NandCoins d, ((runNand d x c).2 : ℝ)) ≤ if nandValue d x then (B d).2 else (B d).1) ∧
      ∀ x : NandInput 2, (𝔼 c : NandCoins 2, ((runNand 2 x c).2 : ℝ)) ≤ 3 := by
  let cost (d) (x : NandInput d) := 𝔼 c : NandCoins d, ((runNand d x c).2 : ℝ)
  have pos (d) : 0 ≤ (bounds d).1 ∧ 0 ≤ (bounds d).2 := by
    induction d with
    | zero => norm_num [bounds]
    | succ d ih => dsimp only [bounds]; constructor <;> linarith [ih.1,ih.2]
  have bound (d) (x : NandInput d) :
      cost d x ≤ if nandValue d x then (bounds d).2 else (bounds d).1 := by
    induction d with
    | zero => cases x <;> simp [cost,bounds,runNand,nandValue]
    | succ d ih =>
      rcases x with ⟨x,y⟩
      let f (z : NandInput d) (c : NandCoins d) : ℝ := (runNand d z c).2
      have pt (c : NandCoins (d+1)) : ((runNand (d+1) (x,y) c).2 : ℝ) =
          if c.1 then f x c.2.1 + (if nandValue d x then f y c.2.2 else 0)
          else f y c.2.2 + (if nandValue d y then f x c.2.1 else 0) := by
        rcases c with ⟨b,l,r⟩; cases b <;> cases hx : nandValue d x <;> cases hy : nandValue d y <;>
          simp [runNand,correct,hx,hy,f]
      change (𝔼 c, ((runNand (d+1) (x,y) c).2 : ℝ)) ≤ _
      simp_rw [pt]; rw [prodAvg (fun b l r => if b then f x l + (if nandValue d x then f y r else 0)
        else f y r + (if nandValue d y then f x l else 0)),
        Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      have ex := ih x; have ey := ih y
      cases hx : nandValue d x <;> cases hy : nandValue d y <;>
        simp only [hx,hy,nandValue,bounds,Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true,
          Bool.false_eq_true,ite_false,ite_true,add_zero,expect_add_distrib,Fintype.expect_const,
          Fintype.card_bool,Nat.cast_ofNat] at ex ey ⊢ <;>
        change _ ≤ _ <;> dsimp only [cost,f] at * <;> linarith [(pos d).2]
  refine ⟨bounds,rfl,fun _ => rfl,fun d x => ⟨correct d x,bound d x⟩,?_⟩
  intro x; apply (bound 2 x).trans; split <;> norm_num [bounds]

end MathlibExt.Complexity.QueryAlgorithms
