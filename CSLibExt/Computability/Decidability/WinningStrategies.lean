/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.PartrecCode
public import MathlibExt.SetTheory.Determinacy.GaleStewart
import CSLibExt.Computability.Decidability.Enumerators
import CSLibExt.Computability.Decidability.SimpleExistence
import Mathlib.Computability.Halting
import Mathlib.Topology.Instances.Nat

/-!
# Winning strategies and computability in games of finite length

Every alternating game of positive finite length with natural-number moves and a Boolean
payoff has exactly one winner under perfect information. If the payoff is computable, it still
need not be decidable from its program which player wins, even with just one move. Rabin's
three-move example also shows that a winning player need not have a computable strategy.

## References

* M. O. Rabin, “Effective computability of winning strategies”, in M. Dresher, A. W. Tucker
  and P. Wolfe (eds.), *Contributions to the Theory of Games, Volume III*, Annals of Mathematics
  Studies 39, Princeton University Press, 1957, pp. 147–157.
* B. Poonen, “Undecidable problems: a sampler”, in J. Kennedy (ed.), *Interpreting Gödel:
  Critical Essays*, Cambridge University Press, 2014, pp. 211–241. See §14.1
  (Theorems 14.1 and 14.2 in arXiv:1204.0299v2, p. 21).

For finite determinacy we specialize ATLAS's open Gale–Stewart theorem to the payoff obtained
by reading only the finite initial segment of a play.
-/

public section

namespace Cslib.Decidability

open MathlibExt.SetTheory.Determinacy
open Nat.Partrec (Code)

private theorem finite_game_determined (m : ℕ) (W : (Fin m → ℕ) → Bool) :
    Determined {x : ℕ → ℕ | W (fun i ↦ x i) = false} := by
  have h : Continuous (fun x : ℕ → ℕ ↦ fun i : Fin m ↦ x i) :=
    continuous_pi fun i ↦ continuous_apply i.val
  exact determined_of_isOpen (h.isOpen_preimage _ (isOpen_discrete {v | W v = false}))

private theorem no_one_move_winner_decider :
    ¬ ∃ D : Code →. Bool, Partrec D ∧ ∀ c : Code,
      (∀ x, 0 ∈ c.eval x ∨ 1 ∈ c.eval x) →
      ∃ b ∈ D c, (b = true ↔ ∃ x, 1 ∈ c.eval x) := by
  classical
  -- A chooses a simulation bound; the resulting payoff program is total for every `c`.
  let sim (n : ℕ) : ℕ :=
    bif (Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) 0).isSome then 1 else 0
  have hsim : Primrec sim :=
    Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.unpair)
        ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0))))
      (Primrec.const 1) (Primrec.const 0)
  obtain ⟨template, htemplate⟩ := Code.exists_code.mp (Computable.partrec hsim.to_comp)
  let rule (c : Code) : Code := template.curry (Encodable.encode c)
  have hrule : Computable rule :=
    Code.primrec₂_curry.to_comp.comp (Computable.const template) Computable.encode
  have heval (c : Code) (x : ℕ) : (rule c).eval x =
      Part.some (bif (Code.evaln x c 0).isSome then 1 else 0) := by
    simp [rule, Code.eval_curry, htemplate, sim, Nat.unpair_pair, Denumerable.ofNat_encode]
  have htotal (c : Code) (x : ℕ) : 0 ∈ (rule c).eval x ∨ 1 ∈ (rule c).eval x := by
    rw [heval]
    cases (Code.evaln x c 0).isSome <;> simp
  have hwin (c : Code) : (∃ x, 1 ∈ (rule c).eval x) ↔ (c.eval 0).Dom := by
    constructor
    · rintro ⟨x, hx⟩
      rw [heval] at hx
      cases h : (Code.evaln x c 0).isSome with
      | false => simp [h] at hx
      | true =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
        exact Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩
    · intro h
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
      obtain ⟨x, hx⟩ := Code.evaln_complete.mp hv
      exact ⟨x, by rw [heval]; simp [Option.isSome_iff_exists.mpr ⟨v, hx⟩]⟩
  rintro ⟨D, hD, hc⟩
  have hb (c : Code) : ∃ b ∈ D (rule c), (b = true ↔ (c.eval 0).Dom) := by
    obtain ⟨b, hm, hb⟩ := hc (rule c) (htotal c)
    exact ⟨b, hm, hb.trans (hwin c)⟩
  let decideHalt (c : Code) : Bool := (hb c).choose
  have hcomp : Computable decideHalt :=
    (hD.comp hrule).of_eq_tot fun c ↦ (hb c).choose_spec.1
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
    ⟨decideHalt, hcomp, funext fun c ↦ propext (hb c).choose_spec.2.symm⟩)

private theorem rabin_three_moves :
    ∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
      (∃ w : ℕ → ℕ, ∀ x z, W (x, w x, z) = true) ∧
      ¬ ∃ w : ℕ → ℕ, Computable w ∧ ∀ x z, W (x, w x, z) = true := by
  classical
  obtain ⟨S, hS⟩ := Cslib.SimpleSetExistenceWanted.simple_exists
  obtain ⟨hinf, hfinite⟩ := simple_complement_immune hS
  obtain ⟨e, he, heS⟩ :=
    (tm2Recognizable_iff_rePred.mpr (simple_re hS)).exists_enumerator
  obtain ⟨a, ha⟩ : ∃ a, S a := by
    by_contra! h
    have htrue : ComputablePred (fun _ : ℕ ↦ True) :=
      Computable.computablePred (Computable.const true)
    have hfin := hfinite _ htrue.to_re (fun n _ ↦ h n)
    exact Set.infinite_univ (by simpa using hfin)
  let g (n : ℕ) : ℕ := (e n).getD a
  have hg : Computable g := he.option_getD (Computable.const a)
  have hmem (t : ℕ) : S t ↔ ∃ n, g n = t := by
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := (heS t).mp ht
      exact ⟨n, by simp [g, hn]⟩
    · rintro ⟨n, rfl⟩
      cases hn : e n with
      | none => simpa [g, hn] using ha
      | some t => simpa [g, hn] using (heS t).mpr ⟨n, hn⟩
  let W (p : ℕ × ℕ × ℕ) : Bool := !decide (p.1 + p.2.1 = g p.2.2)
  have hW : Computable W := Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
    (hg.comp (Computable.snd.comp Computable.snd)))
  refine ⟨W, hW, ?_, ?_⟩
  · have hx (x : ℕ) : ∃ t, ¬ S t ∧ x < t := hinf.exists_gt x
    refine ⟨fun x ↦ (hx x).choose - x, fun x z ↦ ?_⟩
    have ht := (hx x).choose_spec
    have hsum : x + ((hx x).choose - x) = (hx x).choose := Nat.add_sub_of_le ht.2.le
    simpa [W, hsum, ne_comm] using fun h : g z = (hx x).choose ↦
      ht.1 ((hmem _).mpr ⟨z, h⟩)
  · rintro ⟨w, hw, hwin⟩
    let f (x : ℕ) := x + w x
    have hf : Computable f := Primrec.nat_add.to_comp.comp Computable.id hw
    have he' : Enumerates (fun x ↦ some (f x)) (fun t ↦ t ∈ Set.range f) := by
      intro t
      simp only [Set.mem_range, Option.some.injEq]
    have hre : REPred (fun t ↦ t ∈ Set.range f) := tm2Recognizable_iff_rePred.mp
      (tm2Recognizable_of_enumerates (Computable.option_some.comp hf) he')
    have hsub : ∀ t ∈ Set.range f, ¬ S t := by
      rintro _ ⟨x, rfl⟩ hs
      obtain ⟨z, hz⟩ := (hmem _).mp hs
      simpa [W, ← show g z = x + w x from hz] using hwin x z
    have hfin : (Set.range f).Finite := hfinite _ hre hsub
    obtain ⟨b, hb⟩ := hfin.bddAbove
    have hle : f (b + 1) ≤ b := hb ⟨b + 1, rfl⟩
    dsimp [f] at hle
    omega

/-- **A three-move game with no computable winning strategy.** The second player B can win
some game with three alternating natural-number moves and a computable rule, but no computable
function of A's first move wins for B against all first and third moves of A. The Boolean
payoff is `true` for a B win and `false` for an A win.

In the general finite game of positive length `m`, exactly one player has a winning strategy:
apply the payoff to the first `m` moves of a Gale–Stewart play, so later moves are irrelevant.
This assertion holds for arbitrary Boolean payoffs, without a computability hypothesis.
Nevertheless, even for one move there is no partial recursive algorithm that returns a
correct answer on every code for a total binary payoff: in the code the output `1` denotes
an A win and `0` a B win; the algorithm would return `true` exactly when A has a winning
move. No behavior is required of the algorithm on invalid codes.

See Poonen, *Undecidable problems: a sampler*, §14.1 (Theorems 14.1 and 14.2 in
arXiv:1204.0299v2), the latter due to Rabin. -/
theorem exists_three_move_winning_not_computable :
    (∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
      (∃ w : ℕ → ℕ, ∀ x z, W (x, w x, z) = true) ∧
      ¬ ∃ w : ℕ → ℕ, Computable w ∧ ∀ x z, W (x, w x, z) = true) ∧
    (∀ (m : ℕ), 0 < m → ∀ W : (Fin m → ℕ) → Bool,
      let S : Set (ℕ → ℕ) := {x | W (fun i ↦ x i) = false}
      Determined S ∧ ¬ (IWins S ∧ IIWins S)) ∧
    (¬ ∃ D : Code →. Bool, Partrec D ∧ ∀ c : Code,
      (∀ x, 0 ∈ c.eval x ∨ 1 ∈ c.eval x) →
      ∃ b ∈ D c, (b = true ↔ ∃ x, 1 ∈ c.eval x)) :=
  ⟨rabin_three_moves, fun m _ W ↦ ⟨finite_game_determined m W, not_iWins_and_iiWins _⟩,
    no_one_move_winner_decider⟩

end Cslib.Decidability
