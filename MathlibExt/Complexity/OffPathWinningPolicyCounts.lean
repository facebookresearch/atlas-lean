/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Full policies at existential and universal game nodes -/

@[expose] public section
namespace PolicyCensus

/-- **A finite binary game ends in a Boolean payoff or offers a choice to one player.**
A pick node belongs to the existential player and a test node to the universal player.
The game tree is explicitly unfolded; there is no sharing between histories.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, TQBF recursion and perfect-information strategies, pp. 81–83,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the branch and terminal cases
of quantified Boolean evaluation. -/
inductive Game where
  | leaf (b : Bool) | pick (l r : Game) | test (l r : Game)

/-- **A full existential policy specifies choices even at histories it never reaches.**
At a universal node only the two child policies are stored. At an existential node store
these and a bit choosing which one to follow. This is a strategy on histories, not a
positional strategy that identifies unrelated nodes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, TQBF recursion and perfect-information strategies, pp. 81–83,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This fixes the precise policy space
used to count witnesses to quantified truth. -/
def Policy : Game → Type
  | .leaf _ => Unit | .pick l r => Bool × Policy l × Policy r | .test l r => Policy l × Policy r

@[instance_reducible] private def finitePolicy : (g : Game) → Fintype (Policy g)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .pick l r => let _ := finitePolicy l; let _ := finitePolicy r
                 inferInstanceAs (Fintype (Bool × Policy l × Policy r))
  | .test l r => let _ := finitePolicy l; let _ := finitePolicy r
                 inferInstanceAs (Fintype (Policy l × Policy r))

/-- **Check whether the supplied policy wins against every universal move.**
At an existential position the selected continuation alone matters to the verdict, even
though the other continuation is still stored and contributes policy multiplicity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, TQBF recursion and perfect-information strategies, pp. 81–83,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This checks the perfect-information
strategy required at the existential choices. -/
def wins : (g : Game) → Policy g → Bool
  | .leaf b,_ => b
  | .pick l r,(b,x,y) => if b then wins r y else wins l x
  | .test l r,(x,y) => wins l x && wins r y

/-- **Compute total policies, winning policies and the alternating truth verdict together.**
At a pick the unplayed subtree contributes all its policies; at a test both stored
policies must win. Totals remain positive even for an always-false game.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, TQBF recursion and perfect-information strategies, pp. 81–83,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This augments the existential/universal
truth recursion by integer counts. -/
def stats : Game → Nat × Nat × Bool
  | .leaf b => (1,b.toNat,b)
  | .pick l r => let (a,x,p) := stats l; let (b,y,q) := stats r
                 (2*a*b,x*b+a*y,p || q)
  | .test l r => let (a,x,p) := stats l; let (b,y,q) := stats r
                 (a*b,x*y,p && q)

/-- **The winning-policy count includes every off-path choice and is positive exactly at truth.**
The number returned by the recursion is the actual cardinality of the subtype of full
winning policies. In particular, existence alone does not determine its multiplicity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, TQBF recursion and perfect-information strategies, pp. 81–83,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the winning-strategy
interpretation of alternating truth. The cardinality with all off-path decisions retained is a
refinement for the displayed tree model. -/
theorem census (g : Game) :
    (stats g).1=Nat.card (Policy g) ∧ (stats g).2.1=Nat.card {p : Policy g // wins g p=true} ∧
    ((stats g).2.2=true ↔ 0<(stats g).2.1) := by
  classical
  let _ (t : Game) : Fintype (Policy t) := finitePolicy t
  have law (t : Game) : (stats t).1=Fintype.card (Policy t) ∧
      (stats t).2.1=∑ p : Policy t, (wins t p).toNat ∧ (stats t).1>0 ∧
      ((stats t).2.2=true ↔ 0<(stats t).2.1) := by
    induction t with
    | leaf b =>
      have cd (c : Bool) : Fintype.card (Policy (.leaf c))=1 := by
        let _ : Subsingleton (Policy (.leaf c)) := inferInstanceAs (Subsingleton Unit)
        exact Fintype.card_ofSubsingleton (show Policy (.leaf c) from ())
      cases b <;> simp [stats,wins,cd]
    | pick l r il ir =>
      change _=Fintype.card (Bool × Policy l × Policy r) ∧
        _=(∑ p : Bool × Policy l × Policy r, (wins (.pick l r) p).toNat) ∧ _
      refine ⟨?_,?_,by dsimp only [stats]
                       exact Nat.mul_pos (Nat.mul_pos (by decide) il.2.2.1) ir.2.2.1,?_⟩
      · simp [stats,il.1,ir.1,Nat.mul_assoc]
      · simp [stats,wins,Fintype.sum_prod_type,il.1,ir.1,il.2.1,ir.2.1,Finset.sum_mul,
          Finset.mul_sum,Nat.mul_comm,Nat.add_comm]
      · have plus (a b x y : Nat) (pa : 0<a) (pb : 0<b) :
            (0<x ∨ 0<y) ↔ 0<x*b+a*y := by
          constructor
          · rintro (hx|hy)
            · exact Nat.add_pos_left (Nat.mul_pos hx pb) _
            · exact Nat.add_pos_right _ (Nat.mul_pos pa hy)
          · intro pos; by_contra! z; obtain ⟨z1,z2⟩ := z; simp_all
        change ((_ || _)=true ↔ 0<_*_+_*_)
        rw [Bool.or_eq_true,il.2.2.2,ir.2.2.2]; exact plus _ _ _ _ il.2.2.1 ir.2.2.1
    | test l r il ir =>
      change _=Fintype.card (Policy l × Policy r) ∧ _=(∑ p : Policy l × Policy r, _) ∧ _
      have both (x y : Bool) : (x && y).toNat=x.toNat*y.toNat := by cases x <;> cases y <;> rfl
      refine ⟨?_,?_,by dsimp only [stats]; exact Nat.mul_pos il.2.2.1 ir.2.2.1,?_⟩
      · simp [stats,il.1,ir.1]
      · have interchange := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
            (f:=fun x y => (wins r x).toNat*(wins l y).toNat)
        simpa [stats,wins,Fintype.sum_prod_type,both,il.2.1,ir.2.1,Finset.sum_mul,Finset.mul_sum,
          Nat.mul_comm] using interchange
      · simp only [stats,Bool.and_eq_true,il.2.2.2,ir.2.2.2]; constructor
        · rintro ⟨x,y⟩; exact Nat.mul_pos x y
        · intro h; grind
  obtain ⟨allP,c,_,truth⟩ := law g; refine ⟨by simpa using allP,?_,truth⟩
  rw [c,Nat.card_eq_fintype_card,Fintype.card_subtype]; simp [Bool.toNat]

end PolicyCensus
