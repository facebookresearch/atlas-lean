/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormSubgame
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

public section

namespace MathlibExt.GameTheory.ExtensiveFormGame.ReducedSize

private def Info (m : ℕ) : Bool → Type | false => Unit | true => Fin m
private abbrev Act (m : ℕ) : (i : Bool) → Info m i → Type
  | false, _ => Fin m
  | true, _ => Bool
private abbrev Game (m : ℕ) := ExtensiveFormGame Bool (Info m) (Act m)
private def tree (m : ℕ) : Game m :=
  .decision false () fun j => .decision true j fun b =>
    .terminal fun _ => if (b : Bool) = true then 1 else 0

private def profile {m : ℕ} (j : Fin m) (s : Fin m → Bool) : ∀ i, PureStrategy (Act m) i
  | false => fun _ => j
  | true => s

private def leaf {m : ℕ} (j : Fin m) (b : Bool) : (tree m).Leaf := ⟨j, b, PUnit.unit⟩
private noncomputable def response {m : ℕ} (s : Fin m → Bool) (j : Fin m) :=
  (tree m).pureDistribution (profile j s)

private theorem law {m : ℕ} (s : Fin m → Bool) (j : Fin m) :
    response s j = PMF.pure (leaf j (s j)) := by
  simp only [response, leaf, tree, pureDistribution, behaviorDistribution, profile, PMF.pure_bind]
  change ((PMF.pure PUnit.unit : PMF PUnit).map (fun u => (⟨s j, u⟩ : Σ _ : Bool, PUnit))).map
    (fun u => (⟨j, u⟩ : Σ _ : Fin m, Σ _ : Bool, PUnit)) = PMF.pure _
  rw [PMF.pure_map, PMF.pure_map]
  rfl

private theorem inj (m : ℕ) : Function.Injective (@response m) := by
  intro s s' he; funext j
  have hj := congrFun he j
  rw [law, law] at hj
  have hs : leaf j (s j) ∈ (PMF.pure (leaf j (s' j))).support :=
    hj ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  have h := (PMF.mem_support_pure_iff _ _).1 hs
  exact congrArg (fun l : (tree m).Leaf => l.2.1) h

private theorem size (m : ℕ) : Nat.card (tree m).Occurrence = 3 * m + 1 := by
  change Nat.card (Option (Σ _ : Fin m, Option (Σ _ : Bool, PUnit))) = _
  classical
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_option]; omega

/-- **A two-stage game can have exponentially many reduced plans.** For every $m>0$ there
is a tree on $3m+1$ nodes where a first player chooses one of $m$ distinct branches, then a
second player observes that choice and has two moves. The terminal-history laws induced by
the second player's plans, as functions of the first player's choice, are $2^m$ distinct
functions. Thus identifying plans that no opposing choice can distinguish does not reduce
this number.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §2.12, pp. 54–55. Figure 2.14 has $m$ root choices and two
replies on each branch; the text gives $2^m$ strategies for the second player even after
reduction. The exact count of $3m+1$ node occurrences and the separation of all reply plans
by their terminal-history laws are proved here. -/
theorem exponential_reduced_size (n : ℕ) :
    let m := n + 1
    ∃ (I : Bool → Type) (A : ∀ i, I i → Type) (t : ExtensiveFormGame Bool I A)
      (π : Fin m → (Fin m → Bool) → ∀ i, PureStrategy A i),
      Nat.card t.Occurrence = 3 * m + 1 ∧
      (∀ j s s', π j s false = π j s' false) ∧
      (∀ j j' s, π j s true = π j' s true) ∧
      (∀ ρ : ∀ i, PureStrategy A i, ∃ j s, π j s = ρ) ∧
      Nat.card (Set.range fun s : Fin m → Bool => fun j => t.pureDistribution (π j s)) = 2 ^ m := by
  dsimp only
  refine ⟨Info _, Act _, tree _, profile, size _, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro ρ; refine ⟨ρ false (), ρ true, ?_⟩
    funext i; cases i with
    | false => funext u; cases u; rfl
    | true => rfl
  · change Nat.card (Set.range (@response (n + 1))) = _
    rw [← Nat.card_congr (Equiv.ofInjective _ (inj _))]; simp [Nat.card_eq_fintype_card]

end MathlibExt.GameTheory.ExtensiveFormGame.ReducedSize
