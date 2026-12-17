/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.NewmanPrivateCoins

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

private def fixSeeds {X Y A B : Type*} (a : A) (b : B) : Protocol (X × A) (Y × B) → Protocol X Y
  | .output bit => .output bit
  | .alice t p q => .alice (fun x => t (x, a)) (fixSeeds a b p) (fixSeeds a b q)
  | .bob t p q => .bob (fun y => t (y, b)) (fixSeeds a b p) (fixSeeds a b q)

private theorem eval_fixSeeds {X Y A B : Type*} (a : A) (b : B) (p : Protocol (X × A) (Y × B))
    (x : X) (y : Y) : (fixSeeds a b p).eval x y = p.eval (x, a) (y, b) := by
  induction p <;> simp_all [fixSeeds, Protocol.eval]

private theorem depth_fixSeeds {X Y A B : Type*} (a : A) (b : B)
    (p : Protocol (X × A) (Y × B)) : (fixSeeds a b p).depth = p.depth := by
  induction p <;> simp_all [fixSeeds, Protocol.depth]

/-- **Public simulation of independent private coins.** Suppose the parties choose private seeds
independently and uniformly from nonempty finite sets $A,B$. A public-coin protocol using a
uniform seed in $A\times B$ has the same communication cost and, for any Boolean function and
input, exactly the same error probability as the given private-coin protocol.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
T. Roughgarden, [*Communication Complexity (for Algorithm
Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §2.2, p. 21, states that
public random bits simulate independent private coins without loss. The finite seed-pair
construction and exact inputwise error identity are proved here. -/
theorem exists_public_simulation_private {X Y A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (p : Protocol (X × A) (Y × B)) :
    ∃ P : PublicCoinProtocol X Y (A × B), P.cost = p.depth ∧
      ∀ (f : X → Y → Bool) x y, P.errorProb f x y = privateErrorProb p f x y := by
  classical
  let P : PublicCoinProtocol X Y (A × B) := ⟨fun r => fixSeeds r.1 r.2 p⟩
  refine ⟨P, le_antisymm (Finset.sup_le fun r _ => (depth_fixSeeds r.1 r.2 p).le) ?_, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact (depth_fixSeeds a b p).symm.le.trans (P.depth_le_cost (a, b))
  · intro f x y
    simp [P, PublicCoinProtocol.errorProb, privateErrorProb, eval_fixSeeds, Fintype.card_prod]

end MathlibExt.Computability.CommunicationComplexity
