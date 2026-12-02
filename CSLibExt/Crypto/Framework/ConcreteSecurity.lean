/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Monadic

/-!
# Concrete security of experiments

Bound the distinguishing advantage of each adversary admitted by both a fixed machine's
running-time bound and a worst-case query bound for each oracle kind. The machine supplies
`runsWithin` on the same adversaries passed to the experiments; query-tree depth is not a model
of machine time. Private sampling is free for the query bound, not necessarily for running time.
The reduction and asymptotic lemmas keep the resource transformations and advantage losses
explicit.

## References

* Mihir Bellare, Anand Desai, Eron Jokipii, and Phillip Rogaway, *A Concrete Security Treatment of
  Symmetric Encryption: Analysis of the DES Modes of Operation*, FOCS 1997, Section 2,
  Definition 1 (time and distinct oracle budgets), and Section 3 (concrete reductions). This
  module uses the blueprint's common query cap and the framework's absolute distinguishing
  advantage, not the source's bit-length budgets or its accounting for code size and challenger
  time.
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Sections 2.3.2–2.3.3 (negligibility and efficient interactive machines). The bridge here uses
  worst-case polynomial bounds, not the textbook's more general tail bound on running time.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u

variable {A B K L X Y : Type*} {P Q : PFunctor.{u, u}} {Smp Smp' : SampleFam.{u}}

local notation "queryCost(" kind ", " k ")" =>
  Sum.elim (fun _ => false) (fun a => decide (kind a = k))

/-- **Concrete security.** For every adversary `a` that runs in time at most `t` in the fixed model
(`runsWithin a t`) and makes at most `q` oracle calls of each kind along every path of `code a`,
the absolute difference of the two experiments' probabilities of returning `true` is at most `ε`.
The adversary code can return any type `X`; only the experiments' outcomes must be Boolean.
The total classification `kind` labels oracle calls only, not private sampling. In particular, a
zero query cap allows private draws but no oracle calls. If no adversary satisfies both caps, the
security bound is vacuous. This is the two-experiment form of the resource accounting in Bellare,
Desai, Jokipii, and Rogaway, Section 2, Definition 1. -/
def ConcretelySecure [DecidableEq K] (G₀ G₁ : A → PMF Bool) (runsWithin : A → ℕ → Prop)
    (code : A → (WithSample Smp P).FreeM X) (kind : P.A → K) (t q : ℕ) (ε : ℝ) : Prop :=
  ∀ a, runsWithin a t →
    (∀ k, FreeM.CostBoundedWith (queryCost(kind, k)) (fun _ _ => True) q (code a)) →
    advantage (G₀ a) (G₁ a) ≤ ε

variable [DecidableEq K] {G₀ G₁ : A → PMF Bool} {runsWithin : A → ℕ → Prop}
  {code : A → (WithSample Smp P).FreeM X} {kind : P.A → K} {t q : ℕ} {ε : ℝ}

/-- **Excluding counterexamples.** A concrete security bound holds exactly when every adversary
whose advantage strictly exceeds `ε` either misses the fixed machine deadline or exceeds the
query cap for at least one oracle kind. -/
theorem concretelySecure_iff_counterexamples_exceed_budget :
    ConcretelySecure G₀ G₁ runsWithin code kind t q ε ↔
      ∀ a, ε < advantage (G₀ a) (G₁ a) → ¬ runsWithin a t ∨
        ∃ k, ¬ FreeM.CostBoundedWith (queryCost(kind, k)) (fun _ _ => True) q (code a) := by
  classical
  constructor
  · intro h a hAdv
    by_cases ht : runsWithin a t
    · right
      by_contra hq
      push Not at hq
      exact (not_lt_of_ge (h a ht hq)) hAdv
    · exact .inl ht
  · intro h a ht hq
    by_contra hAdv
    rcases h a (lt_of_not_ge hAdv) with htime | ⟨k, hkind⟩
    · exact htime ht
    · exact hkind (hq k)

/-- **One oracle kind, query-only code.** Embedding code without sampling preserves exactly the
original pathwise query bound: all oracle calls have the single kind `()`. -/
theorem concrete_one_kind_embed {c : P.FreeM X} {q : ℕ} :
    FreeM.CostBoundedWith (queryCost((fun _ : P.A => ()), ())) (fun _ _ => True) q
      (embed (Smp := Smp) c) ↔ FreeM.IsQueryBounded q c := by
  have hcost : queryCost((fun _ : P.A => ()), ()) =
      (Sum.isRight : (WithSample Smp P).A → Bool) := by
    funext op
    cases op <;> rfl
  rw [hcost]
  change OracleBounded q (embed (Smp := Smp) c) ↔ FreeM.IsQueryBounded q c
  refine ⟨?_, fun h => oracleBoundedWith_embed (fun _ _ _ => trivial) h⟩
  induction c generalizing q with
  | pure x => exact fun _ => FreeM.isQueryBounded_pure q x
  | lift_bind a k ih =>
    change OracleBounded q (queryThen a (fun r => embed (Smp := Smp) (k r))) →
      FreeM.IsQueryBounded q (.liftBind a k)
    cases q with
    | zero => exact fun h => (FreeM.not_costBoundedWith_zero_of_costly rfl h).elim
    | succ q =>
      intro h
      apply FreeM.isQueryBounded_liftBind
      exact fun r => ih r ((FreeM.costBoundedWith_liftBind_of_costly rfl q).mp h r)

/-- **Concrete security by reduction.** The reduction maps each adversary within the source caps
into one within the given target time and per-kind query caps. If it bounds source advantage by
`f` of target advantage and `f` is monotone, a target bound `ε` gives the source bound `f ε`. -/
theorem ConcretelySecure.of_reduction [DecidableEq L]
    {H₀ H₁ : B → PMF Bool} {targetTime : B → ℕ → Prop}
    {targetCode : B → (WithSample Smp' Q).FreeM Y} {targetKind : Q.A → L}
    {t' q' : ℕ} (hB : ConcretelySecure H₀ H₁ targetTime targetCode targetKind t' q' ε)
    (red : A → B) {f : ℝ → ℝ} (hf : Monotone f)
    (hresources : ∀ a, runsWithin a t →
      (∀ k, FreeM.CostBoundedWith (queryCost(kind, k)) (fun _ _ => True) q (code a)) →
      targetTime (red a) t' ∧ ∀ k, FreeM.CostBoundedWith (queryCost(targetKind, k))
        (fun _ _ => True) q' (targetCode (red a)))
    (hadv : ∀ a, runsWithin a t →
      (∀ k, FreeM.CostBoundedWith (queryCost(kind, k)) (fun _ _ => True) q (code a)) →
      advantage (G₀ a) (G₁ a) ≤ f (advantage (H₀ (red a)) (H₁ (red a)))) :
    ConcretelySecure G₀ G₁ runsWithin code kind t q (f ε) :=
  fun a ht hq =>
    let ⟨ht', hq'⟩ := hresources a ht hq
    (hadv a ht hq).trans (hf (hB (red a) ht' hq'))

/-- **Passing from concrete to asymptotic security.** Suppose each admissible family has a
polynomial machine deadline and a polynomial common query cap (both holding for every `n`). If
for every pair of polynomial budgets the concrete bounds at those budgets have a negligible
error family, then the advantage of each admissible family is negligible. The negligible
error family may depend on the chosen pair of polynomials. -/
theorem ConcretelySecure.asymptoticallySecure
    {Adv Kind Result : ℕ → Type*} {Sig : ℕ → PFunctor.{u, u}} {Samples : ℕ → SampleFam.{u}}
    [∀ n, DecidableEq (Kind n)] {G₀ G₁ : (n : ℕ) → Adv n → PMF Bool}
    {runsWithin : (n : ℕ) → Adv n → ℕ → Prop}
    {code : (n : ℕ) → Adv n → (WithSample (Samples n) (Sig n)).FreeM (Result n)}
    {kind : (n : ℕ) → (Sig n).A → Kind n} {Admissible : ((n : ℕ) → Adv n) → Prop}
    (hconcrete : ∀ pt pq : Polynomial ℕ, ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧
      ∀ n, ConcretelySecure (G₀ n) (G₁ n) (runsWithin n) (code n) (kind n)
        (pt.eval n) (pq.eval n) (ε n))
    (htime : ∀ a, Admissible a → ∃ pt : Polynomial ℕ, ∀ n, runsWithin n (a n) (pt.eval n))
    (hquery : ∀ a, Admissible a →
      PolyQueryBounded (fun n q a => ∀ k, FreeM.CostBoundedWith (queryCost(kind n, k))
        (fun _ _ => True) q (code n a)) a) :
    AsymptoticallySecure (fun n a => advantage (G₀ n a) (G₁ n a)) Admissible := by
  intro a ha
  obtain ⟨pt, ht⟩ := htime a ha
  obtain ⟨pq, hq⟩ := hquery a ha
  obtain ⟨ε, hε, h⟩ := hconcrete pt pq
  exact hε.mono fun n => h n (a n) (ht n) (hq n)

end Cslib.Crypto.Framework
