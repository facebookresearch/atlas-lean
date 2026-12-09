/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Filter
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.GameTheory

abbrev Contract (I B : Type*) (h : ℕ) := I × B × Fin (h + 1)

def IsAllocation {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (q qf : B → ℕ) (X : Finset (Contract I B h)) : Prop :=
  (∀ i : I, (X.filter (fun x => x.1 = i)).card ≤ 1) ∧
  (∀ b : B, (X.filter (fun x => x.2.1 = b)).card ≤ q b) ∧
  (∀ b : B, (X.filter (fun x => x.2.1 = b ∧ x.2.2 ≠ 0)).card ≤ qf b)

noncomputable def assignment {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (X : Finset (Contract I B h)) (i : I) : Option (B × Fin (h + 1)) :=
  ((X.filter (fun x => x.1 = i)).toList.head?.map (fun x => (x.2.1, x.2.2)))

def AdmissiblePref {B : Type*} (h : ℕ) (price : Fin (h + 1) → ℝ)
    (r : Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop) : Prop :=
  IsStrictTotalOrder _ r ∧
    ∀ (b : B) (t t' : Fin (h + 1)), price t < price t' → r (some (b, t)) (some (b, t'))

abbrev PrefSpace (B : Type*) (h : ℕ) (price : Fin (h + 1) → ℝ) :=
  { r : Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop //
    AdmissiblePref h price r }

structure Mechanism {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (q qf : B → ℕ) (S : I → Type*) where
  outcome : (∀ i, S i) → { X : Finset (Contract I B h) // IsAllocation h q qf X }

def MechHas {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (q qf : B → ℕ) (P : Finset (Contract I B h) → Prop) {S : I → Type*}
    (M : Mechanism h q qf S) : Prop :=
  ∀ s, P (M.outcome s).val

def HasReducedClaim {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (price : Fin (h + 1) → ℝ)
    (pref : I → (Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop))
    (omega : B → (I × Fin (h + 1) → I × Fin (h + 1) → Prop))
    (X : Finset (Contract I B h)) (i j : I) : Prop :=
  j ≠ i ∧ ∃ (b : B) (t : Fin (h + 1)), assignment h X i = some (b, t) ∧
    ∃ t' : Fin (h + 1), price t' < price t ∧
      pref j (some (b, t')) (assignment h X j) ∧ omega b (j, t') (i, t)

def HasElevatedClaim {I B : Type*} [DecidableEq I] [DecidableEq B] (h : ℕ)
    (price : Fin (h + 1) → ℝ) (qf : B → ℕ)
    (pref : I → (Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop))
    (omega : B → (I × Fin (h + 1) → I × Fin (h + 1) → Prop))
    (X : Finset (Contract I B h)) (i j : I) : Prop :=
  j ≠ i ∧ ∃ (b : B) (t : Fin (h + 1)), assignment h X i = some (b, t) ∧
    t ≠ Fin.last h ∧
    (∃ t' : Fin (h + 1), price t < price t' ∧
      pref j (some (b, t')) (assignment h X j) ∧ omega b (j, t') (i, t)) ∧
    (X.filter (fun x => x.2.1 = b ∧ x.2.2 ≠ 0)).card < qf b

structure CadetBranchingPredicates.{w} {I B : Type*} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] (h : ℕ) (price : Fin (h + 1) → ℝ)
    (q qf : B → ℕ)
    (pref : I → (Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop))
    (prio : B → (I → I → Prop))
    (omega : B → (I × Fin (h + 1) → I × Fin (h + 1) → Prop)) where
  IsScheme : B → (I × Fin (h + 1) → I × Fin (h + 1) → Prop) → Prop
  scheme_iff : ∀ (b : B) (w : I × Fin (h + 1) → I × Fin (h + 1) → Prop),
    IsScheme b w ↔
      (IsStrictTotalOrder _ w ∧
      (∀ i j t, w (i, t) (j, t) ↔ prio b i j) ∧
      (∀ i t t', price t < price t' → w (i, t') (i, t)))
  IsIR : Finset (Contract I B h) → Prop
  ir_iff : ∀ X, IsIR X ↔ ∀ i, ¬ pref i none (assignment h X i)
  IsNonwasteful : Finset (Contract I B h) → Prop
  nonwasteful_iff : ∀ X, IsNonwasteful X ↔
    ∀ b i, (X.filter (fun x => x.2.1 = b)).card < q b →
      assignment h X i = none → pref i none (some (b, 0))
  NoPriorityReversal : Finset (Contract I B h) → Prop
  noreversal_iff : ∀ X, NoPriorityReversal X ↔
    ∀ i j b t, assignment h X j = some (b, t) →
      pref i (assignment h X j) (assignment h X i) → prio b j i
  RespectsScheme : Finset (Contract I B h) → Prop
  respects_iff : ∀ X, RespectsScheme X ↔
    ∀ i j, ¬ HasReducedClaim h price pref omega X i j ∧
      ¬ HasElevatedClaim h price qf pref omega X i j
  MechProp : (Finset (Contract I B h) → Prop) → {S : I → Type w} →
    Mechanism (I := I) (B := B) h q qf S → Prop
  mechprop_iff : ∀ (P : Finset (Contract I B h) → Prop) {S : I → Type w}
    (M : Mechanism (I := I) (B := B) h q qf S),
    MechProp P M ↔ MechHas (I := I) (B := B) h q qf P M
  IsStrategyProof : Mechanism (I := I) (B := B) h q qf (fun _ => PrefSpace B h price) → Prop
  strategyproof_iff : ∀ M, IsStrategyProof M ↔
    ∀ (s : I → PrefSpace B h price) (i : I) (r' : PrefSpace B h price),
      ¬ (s i).val (assignment h (M.outcome (Function.update s i r')).val i)
        (assignment h (M.outcome s).val i)

/-- **Cadet branching with price responsiveness schemes.** Finite cadets `I` seek positions at
finite branches `B`; branch `b` has `q b` identical positions. Prices are indexed by
`Fin (h + 1)` with strictly increasing nonnegative values `price`, so index `0` is the base
price `t^0`, `Fin.last h` is the top price `t^h`, and indices `≠ 0` are the increased prices
`T⁺`. At most `qf b ≤ q b` positions at `b` may be assigned at an increased price. Each
cadet's preference is an admissible order (`AdmissiblePref`): a strict total order on
branch-price pairs plus unmatched (`none`) that prefers a cheaper position at the same branch
(`price t < price t'` implies `r (some (b, t)) (some (b, t'))`). Each branch has a baseline
priority order `prio b`, a strict total order on cadets. `omega b` is the branch's price
responsiveness scheme, as witnessed by `homega`.

A contract is a triple `(i, b, t)` (`Contract`) with cadet, branch and price index. An
allocation (`IsAllocation`) is a finite set of contracts with at most one contract per cadet,
at most `q b` contracts with branch `b`, and at most `qf b` contracts with branch `b` at an
increased price. The assignment (`assignment`) of cadet `i` is `some (b, t)` if `(i, b, t)`
belongs to the allocation and `none` (unmatched `∅`) otherwise. A mechanism (`Mechanism`) has
a message space `S i` for each cadet and an outcome function selecting an allocation for each
message profile; it is direct when every message space is the admissible preference space
(`PrefSpace`).

The bundled predicates characterize: price responsiveness schemes `IsScheme` (a strict total
order `w` on cadet-price pairs that agrees with the baseline priority at equal prices,
`w (i, t) (j, t) ↔ prio b i j` for all cadets `i j` and prices `t`, and ranks a higher price
above a lower one for the same cadet, `price t < price t'` implies `w (i, t') (i, t)`);
individual rationality `IsIR` (`Xᵢ ≽ᵢ ∅` for every cadet, read as
`¬ pref i none (assignment … i)`); nonwastefulness `IsNonwasteful` (if branch `b` holds fewer
than `q b` contracts and cadet `i` is unmatched, then `∅ ≻ᵢ (b, t⁰)`, i.e.
`pref i none (some (b, 0))`); absence of priority reversals `NoPriorityReversal` (if `Xⱼ` is
at branch `b` and `Xⱼ ≻ᵢ Xᵢ` then `prio b j i`); legitimate price-reduced claims
`HasReducedClaim` (`j ≠ i`, `Xᵢ = (b, t)`, and some cheaper price `t'` with `(b, t') ≻ⱼ Xⱼ`
and `omega b (j, t') (i, t)`); legitimate price-elevated claims `HasElevatedClaim` (`j ≠ i`,
`Xᵢ = (b, t)` with `t ≠ Fin.last h`, some dearer price `t'` with `(b, t') ≻ⱼ Xⱼ` and
`omega b (j, t') (i, t)`, and fewer than `qf b` increased-price contracts at `b`); respect for
the scheme `RespectsScheme` (no cadet has a legitimate claim of either kind on another cadet's
assignment, for any `i` and `j`); mechanism-level properties `MechProp` (a mechanism has
allocation property `P` exactly when every allocation it selects has it,
`MechProp P M ↔ MechHas … P M`, that is `∀ s, P (M.outcome s).val`); and strategy-proofness
`IsStrategyProof` of direct mechanisms (for every preference profile `s`, cadet `i` and report
`r'`, `¬ (s i).val` of the `i`-assignment under the misreported profile
`Function.update s i r'` over the `i`-assignment under `s`, i.e. truth-telling is weakly
preferred).

Source: Kyle Greenberg, Parag A. Pathak and Tayfun Sönmez, *Redesigning the US Army's branching
process: A case study in minimalist market design*, American Economic Review 114 (2024),
1070–1106, Section II.A–II.D, Definitions 1–7. `https://doi.org/10.1257/aer.20211743` -/
public def_wanted cadetBranchingWithPriceResponsiveness {I B : Type*} [Fintype I]
    [Fintype B] [DecidableEq I] [DecidableEq B] (h : ℕ) (price : Fin (h + 1) → ℝ)
    (hprice_nonneg : ∀ t, 0 ≤ price t) (hprice_strict : StrictMono price)
    (q qf : B → ℕ) (hqf : ∀ b, qf b ≤ q b)
    (pref : I → (Option (B × Fin (h + 1)) → Option (B × Fin (h + 1)) → Prop))
    (hpref : ∀ i, AdmissiblePref h price (pref i))
    (prio : B → (I → I → Prop)) (hprio : ∀ b, IsStrictTotalOrder I (prio b))
    (omega : B → (I × Fin (h + 1) → I × Fin (h + 1) → Prop))
    (homega : ∀ b, IsStrictTotalOrder _ (omega b) ∧
      (∀ i j t, omega b (i, t) (j, t) ↔ prio b i j) ∧
      (∀ i t t', price t < price t' → omega b (i, t') (i, t))) :
    CadetBranchingPredicates h price q qf pref prio omega

end WantedExt.GameTheory
