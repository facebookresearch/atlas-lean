/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Wanted: recursive multiple-priors representation
-/

@[expose] public noncomputable section

open Set Convexity

namespace WantedExt.Economics.RecursiveMultiplePriorsWanted

abbrev Lottery (C : Type*) := StdSimplex ℝ C

abbrev Process (T : ℕ) (Ω C : Type*) := Fin (T + 1) → Ω → Lottery C

abbrev Preference (T : ℕ) (Ω C : Type*) :=
  Fin (T + 1) → Ω → Process T Ω C → Process T Ω C → Prop

structure Information (T : ℕ) (Ω A : Type*) where
  terminal : Ω → A
  representative : A → Ω
  node : Fin (T + 1) → A → A
  representative_terminal : ∀ a, terminal (representative a) = a
  initial_trivial : ∀ a b, node 0 a = node 0 b
  terminal_identity : node (Fin.last T) = id
  refines : ∀ s t, s ≤ t → ∀ a b, node t a = node t b → node s a = node s b

def cell {T : ℕ} {Ω A : Type*} (I : Information T Ω A)
    (t : Fin (T + 1)) (ω : Ω) : A :=
  I.node t (I.terminal ω)

def IsAct {T : ℕ} {Ω A C : Type*} (I : Information T Ω A)
    (h : Process T Ω C) : Prop :=
  ∀ t ω ω', cell I t ω = cell I t ω' → h t ω = h t ω'

def IsEvent {T : ℕ} {Ω A : Type*} (I : Information T Ω A)
    (t : Fin (T + 1)) (E : Set Ω) : Prop :=
  ∀ ω ω', cell I t ω = cell I t ω' → (ω ∈ E ↔ ω' ∈ E)

def lotteryAct {T : ℕ} {Ω C : Type*}
    (c : Fin (T + 1) → Lottery C) : Process T Ω C :=
  fun t _ => c t

def mixLottery {C : Type*} (a : StdSimplex ℝ (Fin 2))
    (p q : Lottery C) : Lottery C :=
  a.iConvexComb ![p, q]

def mix {T : ℕ} {Ω C : Type*} (a : StdSimplex ℝ (Fin 2))
    (h k : Process T Ω C) : Process T Ω C :=
  fun t ω => mixLottery a (h t ω) (k t ω)

def Interior (a : StdSimplex ℝ (Fin 2)) : Prop :=
  0 < a.weights 0 ∧ a.weights 0 < 1

def Strict {T : ℕ} {Ω C : Type*} (R : Preference T Ω C)
    (t : Fin (T + 1)) (ω : Ω) (h k : Process T Ω C) : Prop :=
  R t ω h k ∧ ¬ R t ω k h

def Indifferent {T : ℕ} {Ω C : Type*} (R : Preference T Ω C)
    (t : Fin (T + 1)) (ω : Ω) (h k : Process T Ω C) : Prop :=
  R t ω h k ∧ R t ω k h

def NullEvent {T : ℕ} {Ω A C : Type*} (I : Information T Ω A)
    (R : Preference T Ω C) (t : Fin (T + 1)) (ω : Ω) (E : Set Ω) : Prop :=
  ∀ h k, IsAct I h → IsAct I k →
    (∀ τ ω', ω' ∉ E → h τ ω' = k τ ω') → Indifferent R t ω h k

def CP {T : ℕ} {Ω A C : Type*} (I : Information T Ω A)
    (R : Preference T Ω C) : Prop :=
  (∀ t ω ω', cell I t ω = cell I t ω' →
    ∀ h k, IsAct I h → IsAct I k → (R t ω h k ↔ R t ω' h k)) ∧
  (∀ t ω h k, IsAct I h → IsAct I k →
    (∀ τ, t ≤ τ → ∀ ω', cell I t ω' = cell I t ω → h τ ω' = k τ ω') →
    Indifferent R t ω h k)

def MP {T : ℕ} {Ω A C : Type*} (I : Information T Ω A)
    (R : Preference T Ω C) : Prop :=
  ∀ t ω,
    (∀ h k, IsAct I h → IsAct I k → R t ω h k ∨ R t ω k h) ∧
    (∀ h k l, IsAct I h → IsAct I k → IsAct I l →
      R t ω h k → R t ω k l → R t ω h l) ∧
    (∀ h k, IsAct I h → IsAct I k → ∀ c a, Interior a →
      (Strict R t ω h k ↔
        Strict R t ω (mix a h (lotteryAct c)) (mix a k (lotteryAct c)))) ∧
    (∀ h k l, IsAct I h → IsAct I k → IsAct I l →
      Strict R t ω h k → Strict R t ω k l →
      ∃ a b, Interior a ∧ Interior b ∧
        Strict R t ω (mix a h l) k ∧ Strict R t ω k (mix b h l)) ∧
    (∀ h k, IsAct I h → IsAct I k →
      (∀ ω', R t ω (lotteryAct (fun τ => h τ ω'))
        (lotteryAct (fun τ => k τ ω'))) → R t ω h k) ∧
    (∀ h k, IsAct I h → IsAct I k → Indifferent R t ω h k →
      ∀ a, Interior a → R t ω (mix a h k) k) ∧
    (∃ h k, IsAct I h ∧ IsAct I k ∧ Strict R t ω h k)

def twoPayments {T : ℕ} {C : Type*} (c : Fin (T + 1) → Lottery C)
    (τ σ : Fin (T + 1)) (p p' : Lottery C) : Fin (T + 1) → Lottery C :=
  fun s => if s = τ then p else if s = σ then p' else c s

def RP {T : ℕ} {Ω C : Type*} (R : Preference T Ω C) : Prop :=
  ∀ c p p' q q',
    (∃ t ω τ σ, σ.val = τ.val + 1 ∧ t ≤ τ ∧
      R t ω (lotteryAct (twoPayments c τ σ p p'))
        (lotteryAct (twoPayments c τ σ q q'))) →
    ∀ t ω τ σ, σ.val = τ.val + 1 → t ≤ τ →
      R t ω (lotteryAct (twoPayments c τ σ p p'))
        (lotteryAct (twoPayments c τ σ q q'))

def DC {T : ℕ} {Ω A C : Type*} (I : Information T Ω A)
    (R : Preference T Ω C) : Prop :=
  ∀ t s, s.val = t.val + 1 → ∀ ω h k, IsAct I h → IsAct I k →
    (∀ τ, τ ≤ t → ∀ ω', h τ ω' = k τ ω') →
    (∀ ω', R s ω' h k) →
    R t ω h k ∧
      ((∃ τ E, t < τ ∧ IsEvent I τ E ∧ ¬ NullEvent I R t ω E ∧
        ∀ ω' ∈ E, Strict R s ω' h k) → Strict R t ω h k)

def FS {T : ℕ} {Ω A : Type*} {C : Type*} (I : Information T Ω A)
    (R : Preference T Ω C) : Prop :=
  ∀ τ E, IsEvent I τ E → E.Nonempty → ∀ ω, ¬ NullEvent I R 0 ω E

def posterior {T : ℕ} {Ω A : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (p : A → ℝ) (t : Fin (T + 1)) (a : A) : A → ℝ :=
  fun b => if I.node t b = I.node t a then
    p b / (∑ j, if I.node t j = I.node t a then p j else 0) else 0

def posteriors {T : ℕ} {Ω A : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (P : Set (A → ℝ)) (t : Fin (T + 1)) (a : A) :
    Set (A → ℝ) :=
  (fun p => posterior I p t a) '' P

def marginal {T : ℕ} {Ω A : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (p : A → ℝ) (t s : Fin (T + 1)) (a : A) : A → ℝ :=
  fun b => ∑ j, if I.node s j = b then posterior I p t a j else 0

def marginals {T : ℕ} {Ω A : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (P : Set (A → ℝ)) (t s : Fin (T + 1)) (a : A) :
    Set (A → ℝ) :=
  (fun p => marginal I p t s a) '' P

def Rectangular {T : ℕ} {Ω A : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (P : Set (A → ℝ)) : Prop :=
  ∀ t s, s.val = t.val + 1 → ∀ a,
    posteriors I P t a =
      {r | ∃ m ∈ marginals I P t s a, ∃ selection : A → A → ℝ,
        (∀ b, selection (I.node s b) ∈ posteriors I P s b) ∧
        r = fun j => ∑ b, m b * selection b j}

def MixtureLinear {C : Type*} (u : Lottery C → ℝ) : Prop :=
  ∀ a p q, u (mixLottery a p q) = a.weights 0 * u p + a.weights 1 * u q

def expectedUtility {T : ℕ} {Ω A C : Type*} [Fintype A]
    (I : Information T Ω A) (β : ℝ) (u : Lottery C → ℝ)
    (t : Fin (T + 1)) (h : Process T Ω C) (m : A → ℝ) : ℝ :=
  ∑ a, m a * ∑ τ : Fin (T + 1),
    if t ≤ τ then β ^ (τ.val - t.val) * u (h τ (I.representative a)) else 0

def Represents {T : ℕ} {Ω A C : Type*} [Fintype A] [DecidableEq A]
    (I : Information T Ω A) (R : Preference T Ω C) (P : Set (A → ℝ))
    (β : ℝ) (u : Lottery C → ℝ) : Prop :=
  P.Nonempty ∧ IsClosed P ∧ Convex ℝ P ∧
    (∀ p ∈ P, (∑ a, p a) = 1 ∧ ∀ a, 0 < p a) ∧ Rectangular I P ∧
    0 < β ∧ MixtureLinear u ∧ (∃ p q, u p ≠ u q) ∧
    ∃ V : Fin (T + 1) → Process T Ω C → Ω → ℝ,
      (∀ t h ω, IsAct I h →
        IsLeast ((fun m => expectedUtility I β u t h m) ''
          posteriors I P t (I.terminal ω)) (V t h ω)) ∧
      (∀ t ω h k, IsAct I h → IsAct I k →
        (R t ω h k ↔ V t k ω ≤ V t h ω))

/-- **Recursive multiple-priors representation.** For a positive finite horizon and a
nonempty consumption set and state space, CP, MP, RP, DC and FS hold exactly when there
are a nonempty closed convex rectangular set of full-support priors, a discount factor
`β > 0`, and a mixture-linear nonconstant lottery utility `u` representing every conditional
preference by the attained minimum of expected discounted future utility. Among all such
representations, `β` and the prior set are unique, and utilities differ by `u' = a * u + b`
with `a > 0`.

The finite terminal partition is indexed by the nonempty finite type `A`; `terminal`
maps arbitrary states to their terminal atoms, and `representative` chooses one state
in each atom. Earlier partitions are the fibers of `node`, are nested, and are initially
trivial. Events and adapted acts are constant on their information cells. Priors are
their real-valued terminal-atom masses, with the usual finite-dimensional topology;
positive atom masses mean full support on the terminal sigma algebra. Integrals are
finite sums. One-step marginals are distributions on the next partition's cell labels,
and selections indexed by these labels are precisely measurable selections. These are
coordinates for finite information partitions, not a finiteness assumption on `Ω`.
The explicit condition `0 < T` excludes the zero horizon, where `β` is not identifiable;
rectangularity and adjacent-payment axioms range only over dates with a successor.

Source: L. G. Epstein and M. Schneider, "Recursive multiple-priors", Journal of Economic
Theory 113 (2003), 1–31, Sections 2.1 and 3, Definition 3.1 and Theorem 3.2,
https://doi.org/10.1016/S0022-0531(03)00097-8. -/
theorem_wanted recursiveMultiplePriors_iff
    (T : ℕ) (hT : 0 < T) (Ω A C : Type*) [Nonempty Ω] [Nonempty A] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : Information T Ω A) (R : Preference T Ω C) :
    ((CP I R ∧ MP I R ∧ RP R ∧ DC I R ∧ FS I R) ↔
      ∃ P β u, Represents I R P β u) ∧
      ∀ P β u P' β' u', Represents I R P β u → Represents I R P' β' u' →
        β' = β ∧ P' = P ∧ ∃ a b : ℝ, 0 < a ∧ ∀ p, u' p = a * u p + b

end WantedExt.Economics.RecursiveMultiplePriorsWanted
