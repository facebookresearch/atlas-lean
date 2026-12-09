/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.AggregateSignatureBinding

/-!
# Appending a collision-resistant hash (tests)

Concrete checks on a toy scheme over `Bool`: correctness of `appendHash`, a binding win
extracted to a collision, the losing cases (equal pairs, wrong digest), a forgery through
`stripDigest`, a querying forger that loses for lack of freshness, the main theorem
applied to an injective hash with every binding adversary admissible, and its
unforgeability conclusion applied to the querying forger through `stripDigest`.
-/

namespace CSLibExtTest.ComputerScience.AggregateSignatureBinding

open Cslib.Crypto.AggregateSignatureBinding
open Cslib.Crypto.Framework

/-- Toy signature scheme: the signature is the message; verification checks equality. -/
private noncomputable def toySig : SigScheme Bool Bool Bool Bool where
  gen := PMF.pure (true, false)
  sign := fun _ m => PMF.pure m
  verify := fun _ m s => decide (s = m)

private theorem toySig_gen : toySig.gen = PMF.pure (true, false) := rfl

private theorem toySig_sign (sk m : Bool) : toySig.sign sk m = PMF.pure m := rfl

private theorem toySig_verify (pk m s : Bool) : toySig.verify pk m s = decide (s = m) := rfl

/-- The toy signature scheme is correct. -/
private theorem toySig_correct : toySig.Correct := by
  intro kp hkp m s hs
  simp only [toySig_gen, toySig_sign, PMF.support_pure, Set.mem_singleton_iff] at hkp hs
  subst hkp
  subst hs
  rw [toySig_verify]
  exact decide_eq_true rfl

/-- Toy aggregate scheme: aggregation is constantly `true`; verification checks the flag. -/
private noncomputable def toyAgg : AggregateScheme Bool Bool Bool Bool Bool where
  signature := toySig
  aggregate := fun _ _ => PMF.pure true
  verify := fun _ a => a

private theorem toyAgg_signature : toyAgg.signature = toySig := rfl

private theorem toyAgg_aggregate (x : Statement Bool Bool) (ss : Fin x.1 → Bool) :
    toyAgg.aggregate x ss = PMF.pure true :=
  rfl

private theorem toyAgg_verify (x : Statement Bool Bool) (a : Bool) :
    toyAgg.verify x a = a :=
  rfl

/-- The toy aggregate scheme is correct. -/
private theorem toyAgg_correct : toyAgg.Correct := by
  refine ⟨toySig_correct, fun x ss _ a ha => ?_⟩
  simp only [toyAgg_aggregate, PMF.support_pure, Set.mem_singleton_iff] at ha
  subst ha
  rw [toyAgg_verify]

/-- Toy hash: the digest records whether the vector is empty. -/
private noncomputable def toyHash : HashFamily Unit (Statement Bool Bool) Bool where
  gen := PMF.pure ()
  hash := fun _ x => decide (x.1 = 0)

private theorem toyHash_gen : toyHash.gen = PMF.pure () := rfl

private theorem toyHash_hash (u : Unit) (x : Statement Bool Bool) :
    toyHash.hash u x = decide (x.1 = 0) :=
  rfl

/-- Two length-one vectors that agree on keys but differ on messages. -/
private def stmt₁ : Statement Bool Bool := ⟨1, (fun _ => true), (fun _ => true)⟩

private def stmt₂ : Statement Bool Bool := ⟨1, (fun _ => true), (fun _ => false)⟩

private theorem stmt_ne : stmt₁ ≠ stmt₂ := by decide

/-- Binding adversary replaying one aggregate under the two distinct colliding vectors. -/
private noncomputable def bindAdvWin : BindingAdversary Unit Bool Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ => ((true, false), stmt₁, stmt₂)

private theorem bindAdvWin_coins : bindAdvWin.coins = PMF.pure () := rfl

private theorem bindAdvWin_run (u : Unit) (r : Unit) :
    bindAdvWin.run u r = ((true, false), stmt₁, stmt₂) :=
  rfl

/- The replay wins with probability one: distinct pairs, both verifications pass. -/
example : bindingAdvantage toyHash.gen (appendHash toyAgg toyHash) bindAdvWin = 1 := by
  simp only [bindingAdvantage, toyHash_gen, bindAdvWin_coins, bindAdvWin_run, PMF.pure_bind,
    PMF.pure_map, winProb_pure]
  rfl

/-- Replaying one aggregate under the same pair twice loses: the pairs are not distinct. -/
private noncomputable def bindAdvSame : BindingAdversary Unit Bool Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ => ((true, false), stmt₁, stmt₁)

private theorem bindAdvSame_coins : bindAdvSame.coins = PMF.pure () := rfl

private theorem bindAdvSame_run (u : Unit) (r : Unit) :
    bindAdvSame.run u r = ((true, false), stmt₁, stmt₁) :=
  rfl

/- The same-pair replay loses with probability one. -/
example : bindingAdvantage toyHash.gen (appendHash toyAgg toyHash) bindAdvSame = 0 := by
  simp only [bindingAdvantage, toyHash_gen, bindAdvSame_coins, bindAdvSame_run, PMF.pure_bind,
    PMF.pure_map, winProb_pure]
  rfl

/-- A wrong digest loses: the digest check fails on the first pair. -/
private noncomputable def bindAdvBadDigest : BindingAdversary Unit Bool Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ => ((true, true), stmt₁, stmt₂)

private theorem bindAdvBadDigest_coins : bindAdvBadDigest.coins = PMF.pure () := rfl

private theorem bindAdvBadDigest_run (u : Unit) (r : Unit) :
    bindAdvBadDigest.run u r = ((true, true), stmt₁, stmt₂) :=
  rfl

/- The wrong-digest replay loses with probability one. -/
example : bindingAdvantage toyHash.gen (appendHash toyAgg toyHash) bindAdvBadDigest = 0 := by
  simp only [bindingAdvantage, toyHash_gen, bindAdvBadDigest_coins, bindAdvBadDigest_run,
    PMF.pure_bind, PMF.pure_map, winProb_pure]
  rfl

/- The reduction outputs the two colliding vectors. -/
example : IsCollision (toyHash.hash ()) ((bindingReduction bindAdvWin).find () ()) := by
  have h1 : stmt₁.1 = 1 := rfl
  have h2 : stmt₂.1 = 1 := rfl
  have hhash : toyHash.hash () stmt₁ = toyHash.hash () stmt₂ := by
    rw [toyHash_hash, toyHash_hash, h1, h2]
  exact ⟨stmt_ne, hhash⟩

/-- Forger outputting `stmt₁` with aggregate `(true, false)` and no oracle queries. -/
private noncomputable def forgWin : Forger Unit Bool Bool Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ _ => .pure (stmt₁, (true, false))

private theorem forgWin_coins : forgWin.coins = PMF.pure () := rfl

private theorem forgWin_run (u : Unit) (pk : Bool) (r : Unit) :
    forgWin.run u pk r = .pure (stmt₁, (true, false)) :=
  rfl

/-- The honest key's message in `stmt₁` is fresh against the empty transcript. -/
private theorem fresh_stmt₁ : Fresh true stmt₁ ([] : List (Bool × Bool)) := by
  refine ⟨⟨0, by decide⟩, rfl, by simp⟩

/- The forger wins with probability one: the aggregate verifies and the message is fresh. -/
example : forgeryAdvantage toyHash.gen (appendHash toyAgg toyHash) forgWin = 1 := by
  have hsig : ∀ d, (appendHash toyAgg toyHash d).signature = toySig := fun _ => rfl
  have hP : (appendHash toyAgg toyHash ()).verify stmt₁ (true, false) = true ∧
      Fresh true stmt₁ [] :=
    ⟨rfl, fresh_stmt₁⟩
  simp only [forgeryAdvantage, toyHash_gen, hsig, toySig_gen, forgWin_coins, forgWin_run,
    PMF.pure_bind, OracleComp.evalLog_pure, PMF.pure_map, winProb_pure]
  rw [ite_eq_left]
  rw [decide_eq_true_eq]
  exact hP

/- Stripping drops the digest and keeps the statement. -/
example : (stripDigest toyHash forgWin).run () true ((), ()) = .pure (stmt₁, true) := rfl

/- The stripped forgery still wins: dropping the digest check preserves acceptance. -/
example : forgeryAdvantage (PMF.pure ()) (fun _ => toyAgg) (stripDigest toyHash forgWin) = 1 := by
  have hP : toyAgg.verify stmt₁ true = true ∧ Fresh true stmt₁ [] :=
    ⟨rfl, fresh_stmt₁⟩
  have hcoins : (stripDigest toyHash forgWin).coins
      = toyHash.gen.bind fun d => forgWin.coins.map fun r => (d, r) := rfl
  have hrun : ∀ (u : Unit) (pk : Bool) (dr : Unit × Unit),
      (stripDigest toyHash forgWin).run u pk dr
        = PFunctor.FreeM.bind (forgWin.run dr.1 pk dr.2) fun out => .pure (out.1, out.2.1) :=
    fun _ _ _ => rfl
  simp only [forgeryAdvantage, hcoins, hrun, PMF.pure_bind, toyHash_gen, forgWin_coins,
    forgWin_run, toyAgg_signature, toySig_gen, PFunctor.FreeM.bind, OracleComp.evalLog_pure,
    PMF.pure_map, winProb_pure]
  rw [ite_eq_left]
  rw [decide_eq_true_eq]
  exact hP

/-- Forger querying the signing oracle on `true`, then outputting `stmt₁`. -/
private noncomputable def forgQuery : Forger Unit Bool Bool Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ _ => .liftBind true fun _ => .pure (stmt₁, (true, false))

private theorem forgQuery_coins : forgQuery.coins = PMF.pure () := rfl

private theorem forgQuery_run (u : Unit) (pk : Bool) (r : Unit) :
    forgQuery.run u pk r = .liftBind true fun _ => .pure (stmt₁, (true, false)) :=
  rfl

/-- The message under the honest key in `stmt₁` is the queried one, so it is not fresh. -/
private theorem notFresh_stmt₁_queried :
    ¬ ((appendHash toyAgg toyHash ()).verify stmt₁ (true, false) = true ∧
      Fresh true stmt₁ [(true, true)]) := by
  rintro ⟨-, i, -, hm⟩
  have hi : stmt₁.2.2 i = true := rfl
  rw [hi] at hm
  simp at hm

/- The querying forger loses: it forges the message it queried, so nothing is fresh. -/
example : forgeryAdvantage toyHash.gen (appendHash toyAgg toyHash) forgQuery = 0 := by
  have hsig : ∀ d, (appendHash toyAgg toyHash d).signature = toySig := fun _ => rfl
  simp only [forgeryAdvantage, toyHash_gen, hsig, toySig_gen, forgQuery_coins, forgQuery_run,
    PMF.pure_bind, OracleComp.evalLog_liftBind, toySig_sign, OracleComp.evalLog_pure,
    PMF.pure_map, winProb_pure]
  rw [ite_eq_right]
  rw [decide_eq_true_eq]
  exact notFresh_stmt₁_queried

/- The stripped querying forgery still loses: the transcript survives digest-stripping. -/
private theorem stripped_forgQuery_zero :
    forgeryAdvantage (PMF.pure ()) (fun _ => toyAgg) (stripDigest toyHash forgQuery) = 0 := by
  have hP : ¬ (toyAgg.verify stmt₁ true = true ∧ Fresh true stmt₁ [(true, true)]) := by
    rintro ⟨-, i, -, hm⟩
    have hi : stmt₁.2.2 i = true := rfl
    rw [hi] at hm
    simp at hm
  have hcoins : (stripDigest toyHash forgQuery).coins
      = toyHash.gen.bind fun d => forgQuery.coins.map fun r => (d, r) := rfl
  have hrun : ∀ (u : Unit) (pk : Bool) (dr : Unit × Unit),
      (stripDigest toyHash forgQuery).run u pk dr
        = PFunctor.FreeM.bind (forgQuery.run dr.1 pk dr.2) fun out => .pure (out.1, out.2.1) :=
    fun _ _ _ => rfl
  simp only [forgeryAdvantage, hcoins, hrun, PMF.pure_bind, toyHash_gen, forgQuery_coins,
    forgQuery_run, toyAgg_signature, toySig_gen, PFunctor.FreeM.bind,
    OracleComp.evalLog_liftBind, toySig_sign, OracleComp.evalLog_pure, PMF.pure_map,
    winProb_pure]
  rw [ite_eq_right]
  rw [decide_eq_true_eq]
  exact hP

private def admB0 : ((n : ℕ) → BindingAdversary Unit Bool Bool (Bool × Bool) Unit) → Prop :=
  fun _ => False

private def admC0 : ((n : ℕ) → CollisionFinder Unit (Statement Bool Bool) Unit) → Prop :=
  fun _ => False

private def admF0 : ((n : ℕ) → Forger Unit Bool Bool Bool (Bool × Bool) Unit) → Prop :=
  fun _ => False

private def admU0 : ((n : ℕ) → Forger Unit Bool Bool Bool Bool (Unit × Unit)) → Prop :=
  fun _ => False

/- The main theorem applies to the constant toy families, giving correctness. -/
example : (appendHash toyAgg toyHash ()).Correct :=
  (appendHash_binding_and_unforgeability (fun _ => toyAgg) (fun _ => toyHash)
    admB0 admC0 admF0 admU0 (fun _ => toyAgg_correct) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)).1 0 ()

/-- Identity hash on statements: the digest is the statement, so distinct vectors never collide. -/
private noncomputable def idHash : HashFamily Unit (Statement Bool Bool) (Statement Bool Bool) where
  gen := PMF.pure ()
  hash := fun _ x => x

private theorem idHash_gen : idHash.gen = PMF.pure () := rfl

private theorem idHash_hash (u : Unit) (x : Statement Bool Bool) :
    idHash.hash u x = x :=
  rfl

private theorem idHash_injective (u : Unit) : Function.Injective (idHash.hash u) :=
  fun _ _ h => h

/-- The constant identity-hash family is collision resistant against every finder family. -/
private theorem idHash_collisionResistant :
    CollisionResistant (fun _ => idHash) (fun _ => Unit) (fun _ => True) := by
  intro A _
  have hz : ∀ n, collAdvantage ((fun _ => idHash) n) (A n) = 0 := fun n =>
    collAdvantage_eq_zero_of_injective idHash idHash_injective (A n)
  simp only [hz]
  exact negligibleAdv_zero

/-- Binding adversary replaying one aggregate under two distinct vectors, identity digest. -/
private noncomputable def bindAdvId
    : BindingAdversary Unit Bool Bool (Bool × Statement Bool Bool) Unit where
  coins := PMF.pure ()
  run := fun _ _ => ((true, stmt₁), stmt₁, stmt₂)

private def admBTrue
    : ((n : ℕ) → BindingAdversary Unit Bool Bool (Bool × Statement Bool Bool) Unit) → Prop :=
  fun _ => True

private def admCTrue : ((n : ℕ) → CollisionFinder Unit (Statement Bool Bool) Unit) → Prop :=
  fun _ => True

private def admF1
    : ((n : ℕ) → Forger Unit Bool Bool Bool (Bool × Statement Bool Bool) Unit) → Prop :=
  fun _ => False

/- The main theorem applies with every binding adversary admissible: the identity hash has no
collisions, so a concrete binding adversary family has negligible advantage. -/
example : NegligibleAdv fun n =>
    bindingAdvantage idHash.gen (appendHash toyAgg idHash) ((fun _ => bindAdvId) n) :=
  (appendHash_binding_and_unforgeability (fun _ => toyAgg) (fun _ => idHash)
    admBTrue admCTrue admF1 admU0 (fun _ => toyAgg_correct) (fun _ _ => trivial)
    (fun _ h => False.elim h) idHash_collisionResistant (fun _ h => False.elim h)).2.1 _ trivial

private def admUZero
    : ((n : ℕ) → Forger Unit Bool Bool Bool Bool (Unit × Unit)) → Prop :=
  fun U => ∀ n, forgeryAdvantage (PMF.pure ()) (fun _ => toyAgg) (U n) = 0

private def admFZero
    : ((n : ℕ) → Forger Unit Bool Bool Bool (Bool × Bool) Unit) → Prop :=
  fun Adv => admUZero (fun n => stripDigest toyHash (Adv n))

/-- Forger families with zero advantage at every `n` are asymptotically secure. -/
private theorem hunforgeableZero :
    AsymptoticallySecure
      (fun _ Adv => forgeryAdvantage (PMF.pure ()) (fun _ => toyAgg) Adv) admUZero := by
  intro U hU
  have hz : ∀ n, forgeryAdvantage (PMF.pure ()) (fun _ => toyAgg) (U n) = 0 := hU
  simp only [hz]
  exact negligibleAdv_zero

/-- The constant querying-forger family is admissible: its stripped advantage is zero. -/
private theorem forgQuery_mem_admFZero : admFZero (fun _ => forgQuery) :=
  fun _ => stripped_forgQuery_zero

/- The main theorem's unforgeability conclusion applies with a non-vacuous forger class:
the querying forger family has negligible advantage against the transformed scheme. -/
example : NegligibleAdv fun n =>
    forgeryAdvantage toyHash.gen (appendHash toyAgg toyHash) ((fun _ => forgQuery) n) :=
  (appendHash_binding_and_unforgeability (fun _ => toyAgg) (fun _ => toyHash)
    admB0 admC0 admFZero admUZero (fun _ => toyAgg_correct) (fun _ h => False.elim h)
    (fun _ h => h) (fun _ h => False.elim h) hunforgeableZero).2.2 _ forgQuery_mem_admFZero

end CSLibExtTest.ComputerScience.AggregateSignatureBinding
