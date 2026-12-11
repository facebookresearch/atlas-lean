/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol
private def relabel {X Y : Type*} (xmap : X → X) (ymap : Y → Y) : Protocol X Y → Protocol X Y
  | .output b => .output b
  | .alice q l r => .alice (q ∘ xmap) (relabel xmap ymap l) (relabel xmap ymap r)
  | .bob q l r => .bob (q ∘ ymap) (relabel xmap ymap l) (relabel xmap ymap r)
private lemma spec {X Y : Type*} (a : X → X) (b : Y → Y) (T : Protocol X Y) (x : X) (y : Y) :
    (relabel a b T).depth = T.depth ∧ (relabel a b T).eval x y=T.eval (a x) (b y) := by
  induction T with
  | output v => exact ⟨rfl,rfl⟩
  | alice q l r L R => simp [relabel,depth,eval,L,R]
  | bob q l r L R => simp [relabel,depth,eval,L,R]

private lemma prob {X Y U : Type*} [Fintype U] [Nonempty U] (f : X → Y → Bool)
    (t : PublicCoinProtocol X Y U) (x : X) (y : Y) : t.errorProb f x y =
      𝔼 r, if (t.run r).eval x y ≠ f x y then (1:ℚ) else 0 := by
  rw [PublicCoinProtocol.errorProb,Fintype.expect_eq_sum_div_card,natCast_card_filter]

/-- **Public randomness equalizes protocol error along input orbits.**
Suppose a finite group acts on each party's input space and the Boolean target is unchanged
when the same group element acts on both inputs. For any protocol with a finite nonempty
uniform public seed, there is a protocol with one additional independent uniform group
element and exactly the same maximum depth. Its pointwise error probability equals the
mean old error over simultaneous group translates of that input. Consequently its error is
constant along each orbit, with no assumption that different orbits have the same error.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 3, definitions and Theorem 3.3, pp. 48–49.
The draft defines average and worst-case error. This is the finite symmetry construction. -/
theorem protocol_orbit_symmetrization {X Y G R : Type*} [Group G] [Fintype G] [MulAction G X]
    [MulAction G Y] [Fintype R] [Nonempty R] (f : X → Y → Bool)
    (invariant : ∀ (g : G) x y, f (g • x) (g • y) = f x y) (p : PublicCoinProtocol X Y R) :
    ∃ q : PublicCoinProtocol X Y (G × R), q.cost = p.cost ∧
      (∀ x y, q.errorProb f x y = 𝔼 g : G, p.errorProb f (g • x) (g • y)) ∧
      ∀ (g : G) x y, q.errorProb f (g • x) (g • y) = q.errorProb f x y := by
  classical
  let q : PublicCoinProtocol X Y (G × R) := ⟨fun (g,r) => relabel (g • ·) (g • ·) (p.run r)⟩
  have depthEq g r : (q.run (g,r)).depth=(p.run r).depth := by
    change (relabel (g • ·) (g • ·) (p.run r)).depth = _
    generalize p.run r = T; induction T <;> simp_all [relabel,depth]
  have cost : q.cost=p.cost := by
    apply le_antisymm
    · exact Finset.sup_le fun (g,r) _ => (depthEq g r).le.trans (p.depth_le_cost r)
    · exact Finset.sup_le fun r _ => (depthEq 1 r) ▸ q.depth_le_cost (1,r)
  have err x y : q.errorProb f x y = 𝔼 g : G,p.errorProb f (g • x) (g • y) := by
    rw [prob]; simp_rw [prob]; rw [← univ_product_univ,expect_product]
    apply expect_congr rfl; intro g _; apply expect_congr rfl; intro r _
    change (if (relabel _ _ (p.run r)).eval x y ≠ f x y then _ else _) = _
    rw [(spec (g • ·) (g • ·) (p.run r) x y).2,invariant]
  refine ⟨q,cost,err,fun g x y => ?_⟩; rw [err,err]; simp only [← mul_smul]
  exact Fintype.expect_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

end MathlibExt.Computability.CommunicationComplexity
