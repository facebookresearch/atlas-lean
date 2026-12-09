/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.DinurGraphPoweringWanted
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KilledWalkPowerWanted

open DinurGraphPowering

/-- The simple graph on `V` in which two distinct vertices `u` and `w` are adjacent when some port
joins them, that is, `(G.graph.rot (u, j)).1 = w` or `(G.graph.rot (w, j)).1 = u` for some port
`j`; loops and parallel ports are forgotten. Its graph distance defines the radius-`t`
neighbourhoods. -/
def distanceGraph {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol) : SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun e : V × Fin d => e.1)
    (fun e => (G.graph.rot e).1)

abbrev Neighborhood {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol)
    (t : ℕ) (a : V) :=
  {w : V // (distanceGraph G).edist a w ≤ (t : ℕ∞)}

abbrev Alphabet (Symbol : Type*) (d t : ℕ) := Fin ((d + 1) ^ t) → Symbol

abbrev WalkLabel (d t : ℕ) := Fin (5 * t) → Fin d × Fin t

abbrev PowerEdge (V : Type*) (d t : ℕ) := V × WalkLabel d t

abbrev Coordinates {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol) (t : ℕ) :=
  (a : V) → Neighborhood G t a ↪ Fin ((d + 1) ^ t)

noncomputable def opinion {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (c : Coordinates G t) (a : V) (A : Alphabet Symbol d t) (w : V) : Option Symbol := by
  classical
  exact if h : (distanceGraph G).edist a w ≤ (t : ℕ∞) then
    some (A (c a ⟨w, h⟩)) else none

/-- Two partial assignments `A` and `B` pass the test at the port `j` of `u`, with
`v = (G.graph.rot (u, j)).1`, when one of `A u`, `A v`, `B u`, `B v` is `none`, or when
`A u = B u = some x`, `A v = B v = some y` and `G.constraint (u, j) x y` holds. -/
def localTest {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol)
    (A B : V → Option Symbol) (e : V × Fin d) : Prop :=
  A e.1 = none ∨ A ((G.graph.rot e).1) = none ∨
    B e.1 = none ∨ B ((G.graph.rot e).1) = none ∨
    ∃ x y : Symbol, A e.1 = some x ∧ B e.1 = some x ∧
      A ((G.graph.rot e).1) = some y ∧ B ((G.graph.rot e).1) = some y ∧
      G.constraint e x y

/-- Starting at `a`, follow the ports `j` of a list of pairs `(j, s)`, one step per entry, and stop
right after the first entry with `s = 0`. The result is `some (b, edges)`, where `b` is the vertex
reached and `edges` lists the traversed pairs (vertex, port) in order, or `none` when no entry has
`s = 0`. The value `0` of `s` marks the stop. -/
def killedRun {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol) (a : V) :
    List (Fin d × Fin t) → Option (V × List (V × Fin d))
  | [] => none
  | (j, s) :: rest =>
    let b := (G.graph.rot (a, j)).1
    if s.val = 0 then some (b, [(a, j)]) else
      match killedRun G b rest with
      | none => none
      | some (z, edges) => some (z, (a, j) :: edges)

/-- The vertex sequence of the walk from `a` along the ports `(τ i).1`, ignoring the stop symbols,
constant after step `5t`. -/
def walkVertex {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (a : V) (τ : WalkLabel d t) : ℕ → V
  | 0 => a
  | n + 1 => if h : n < 5 * t then
      (G.graph.rot (walkVertex G a τ n, (τ ⟨n, h⟩).1)).1 else walkVertex G a τ n

def FirstKill {d t : ℕ} (τ : WalkLabel d t) (k : Fin (5 * t)) : Prop :=
  (τ k).2.val = 0 ∧ ∀ i : Fin (5 * t), i.val < k.val → (τ i).2.val ≠ 0

def powerHead {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (e : PowerEdge V d t) : V :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => e.1
  | some (b, _) => b

noncomputable def powerConstraint {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (c : Coordinates G t) (e : PowerEdge V d t) (A B : Alphabet Symbol d t) : Prop :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => True
  | some (b, edges) => ∀ f ∈ edges,
      localTest G (opinion G c e.1 A) (opinion G c b B) f

/-- `#{x : P x} / #X` for a finite type `X` (`0` when `X` is empty). -/
noncomputable def uniformProb {X : Type*} [Fintype X] (P : X → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card : ℚ) / Fintype.card X

noncomputable def outgoingCount {V : Type*} [Fintype V] (d t : ℕ) (a : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : PowerEdge V d t => e.1 = a)).card

/-- **Properties of the killed-walk power of a constraint graph.** Let `G` be a constraint graph on a
finite vertex set with `d` ports per vertex, and let `t ≥ 1`. There are coordinates `c` that inject
each radius-`t` neighbourhood into `Fin ((d + 1) ^ t)` such that:
* the opinion of an alphabet symbol `A` at `a` about `w` is `some (A (c a w))` when `w` lies within
  distance `t` of `a`, and `none` otherwise, and every assignment to a neighbourhood is the opinion
  of some symbol;
* powered edges `(a, τ)`, with `τ` a string of `5t` pairs of a port and a value in `Fin t`, are
  equal exactly when their starts and strings are;
* the walk from `a` follows the ports of `τ`; the killed run is `none` exactly when no value of `τ`
  is `0`, and then the powered edge is an always-accepting loop at `a`; if step `k` is the first
  with value `0`, the powered edge ends at the walk's vertex after `k + 1` steps, and its constraint
  holds exactly when the local test passes at every traversed port up to step `k`, between the
  opinions of the two endpoints;
* every vertex has `(dt)^(5t)` outgoing powered edges, and there are `|V| (dt)^(5t)` in all;
* when `d > 0`, under a uniformly random string the ports and values of any sets `J` and `S` of
  steps take given values with probability `d^(-|J|) t^(-|S|)`, each port is uniform and each value
  is `0` with probability `1/t`, the first `0` is at step `k` with probability
  `(1 - 1/t)^k / t`, and no value is `0` with probability `(1 - 1/t)^(5t)`.

Source: J. Radhakrishnan and M. Sudan, "On Dinur's Proof of the PCP Theorem", Bulletin of the AMS
44(1), 2007. They give the construction with its opinions, test and edge counts (Section 5.6 and
Definition 5.13), the walk's steps, each along a uniformly chosen port and stopping with
probability `1/t` (Section 5.6), and the upper bound `(1 - 1/t)^(5t)` on the probability that
the walk survives `5t` steps (Section 5.8). The product formula over `J` and `S`, the law of the
first `0` and the exact survival probability follow from the uniform string by counting. They
take a finite alphabet and a self-loop as its own reverse edge, while here the alphabet is any
type and a loop may pair two ports. See also J. Radhakrishnan, "Gap Amplification in PCPs Using
Lazy Random Walks", ICALP 2006, LNCS 4051, and I. Dinur, "The PCP Theorem by Gap Amplification",
Journal of the ACM 54(3), 2007. -/
public theorem_wanted killed_walk_power_wanted
    {V Symbol : Type*} [Fintype V] (d t : ℕ) (G : ConstraintGraph V d Symbol) (ht : 1 ≤ t) :
    ∃ c : Coordinates G t,
      (∀ (a : V) (A : Alphabet Symbol d t) (w : V),
        (opinion G c a A w = none ↔ ¬ (distanceGraph G).edist a w ≤ (t : ℕ∞)) ∧
        (∀ h : (distanceGraph G).edist a w ≤ (t : ℕ∞),
          opinion G c a A w = some (A (c a ⟨w, h⟩)))) ∧
      (∀ (a : V) (p : Neighborhood G t a → Symbol),
        ∃ A : Alphabet Symbol d t, ∀ w : Neighborhood G t a,
          opinion G c a A w.val = some (p w)) ∧
      (∀ (a b : V) (τ σ : WalkLabel d t),
        ((a, τ) : PowerEdge V d t) = (b, σ) ↔ a = b ∧ τ = σ) ∧
      (∀ (a : V) (τ : WalkLabel d t),
        walkVertex G a τ 0 = a ∧
        (∀ i : Fin (5 * t), walkVertex G a τ (i.val + 1) =
          (G.graph.rot (walkVertex G a τ i.val, (τ i).1)).1) ∧
        (killedRun G a (List.ofFn τ) = none ↔
          ∀ i : Fin (5 * t), (τ i).2.val ≠ 0) ∧
        ((∀ i : Fin (5 * t), (τ i).2.val ≠ 0) →
          powerHead G (a, τ) = a ∧
            ∀ A B : Alphabet Symbol d t, powerConstraint G c (a, τ) A B) ∧
        (∀ k : Fin (5 * t), FirstKill τ k →
          powerHead G (a, τ) = walkVertex G a τ (k.val + 1) ∧
          ∀ A B : Alphabet Symbol d t,
            powerConstraint G c (a, τ) A B ↔
              ∀ i : Fin (5 * t), i.val ≤ k.val →
                localTest G (opinion G c a A)
                  (opinion G c (walkVertex G a τ (k.val + 1)) B)
                  (walkVertex G a τ i.val, (τ i).1))) ∧
      (∀ a : V, outgoingCount d t a = (d * t) ^ (5 * t)) ∧
      Fintype.card (PowerEdge V d t) = Fintype.card V * (d * t) ^ (5 * t) ∧
      (0 < d →
        (∀ (J S : Finset (Fin (5 * t))) (η : WalkLabel d t),
          uniformProb (fun τ : WalkLabel d t =>
            (∀ i ∈ J, (τ i).1 = (η i).1) ∧ (∀ i ∈ S, (τ i).2 = (η i).2)) =
              (d : ℚ)⁻¹ ^ J.card * (t : ℚ)⁻¹ ^ S.card) ∧
        (∀ i : Fin (5 * t),
          (∀ j : Fin d, uniformProb (fun τ : WalkLabel d t => (τ i).1 = j) =
            (d : ℚ)⁻¹) ∧
          uniformProb (fun τ : WalkLabel d t => (τ i).2.val = 0) = (t : ℚ)⁻¹) ∧
        (∀ k : Fin (5 * t), uniformProb (fun τ : WalkLabel d t => FirstKill τ k) =
          (1 - (t : ℚ)⁻¹) ^ k.val * (t : ℚ)⁻¹) ∧
        uniformProb (fun τ : WalkLabel d t =>
          ∀ i : Fin (5 * t), (τ i).2.val ≠ 0) = (1 - (t : ℚ)⁻¹) ^ (5 * t))

end KilledWalkPowerWanted
