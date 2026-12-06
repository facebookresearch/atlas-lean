/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KilledWalkPowerWanted

/-- An undirected constraint multigraph presented by its ordered outgoing ports.
Reversal identifies the two orientations of an edge and transposes its constraint. -/
structure ConstraintGraph (V Symbol : Type*) (d : ℕ) where
  head : V → Fin d → V
  accepts : V → Fin d → Symbol → Symbol → Prop
  reversePort : V → Fin d → Fin d
  head_reverse : ∀ v j, head (head v j) (reversePort v j) = v
  port_reverse : ∀ v j, reversePort (head v j) (reversePort v j) = j
  accepts_reverse : ∀ v j x y,
    accepts (head v j) (reversePort v j) y x ↔ accepts v j x y

/-- The simple graph is used only for distance, retaining the port graph for edges. -/
def distanceGraph {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V Symbol d) : SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun e : V × Fin d => e.1)
    (fun e => G.head e.1 e.2)

abbrev Neighborhood {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V Symbol d)
    (t : ℕ) (a : V) :=
  {w : V // (distanceGraph G).edist a w ≤ (t : ℕ∞)}

abbrev Alphabet (Symbol : Type*) (d t : ℕ) := Fin ((d + 1) ^ t) → Symbol

abbrev WalkLabel (d t : ℕ) := Fin (5 * t) → Fin d × Fin t

abbrev PowerEdge (V : Type*) (d t : ℕ) := V × WalkLabel d t

abbrev Coordinates {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V Symbol d) (t : ℕ) :=
  (a : V) → Neighborhood G t a ↪ Fin ((d + 1) ^ t)

noncomputable def opinion {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V Symbol d)
    (c : Coordinates G t) (a : V) (A : Alphabet Symbol d t) (w : V) : Option Symbol := by
  classical
  exact if h : (distanceGraph G).edist a w ≤ (t : ℕ∞) then
    some (A (c a ⟨w, h⟩)) else none

/-- The test compares both assignments at both endpoints, with the null shortcut. -/
def localTest {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V Symbol d)
    (A B : V → Option Symbol) (e : V × Fin d) : Prop :=
  A e.1 = none ∨ A (G.head e.1 e.2) = none ∨
    B e.1 = none ∨ B (G.head e.1 e.2) = none ∨
    ∃ x y : Symbol, A e.1 = some x ∧ B e.1 = some x ∧
      A (G.head e.1 e.2) = some y ∧ B (G.head e.1 e.2) = some y ∧
      G.accepts e.1 e.2 x y

/-- `none` records expiration of the supplied string without killing. The killing
symbol `0 : Fin t` represents the page's symbol `1 ∈ [t]`. -/
def killedRun {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V Symbol d) (a : V) :
    List (Fin d × Fin t) → Option (V × List (V × Fin d))
  | [] => none
  | (j, s) :: rest =>
    let b := G.head a j
    if s.val = 0 then some (b, [(a, j)]) else
      match killedRun G b rest with
      | none => none
      | some (z, edges) => some (z, (a, j) :: edges)

/-- The full, un-stopped walk, held constant beyond the cutoff. -/
def walkVertex {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V Symbol d)
    (a : V) (τ : WalkLabel d t) : ℕ → V
  | 0 => a
  | n + 1 => if h : n < 5 * t then
      G.head (walkVertex G a τ n) (τ ⟨n, h⟩).1 else walkVertex G a τ n

def FirstKill {d t : ℕ} (τ : WalkLabel d t) (k : Fin (5 * t)) : Prop :=
  (τ k).2.val = 0 ∧ ∀ i : Fin (5 * t), i.val < k.val → (τ i).2.val ≠ 0

def powerHead {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V Symbol d)
    (e : PowerEdge V d t) : V :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => e.1
  | some (b, _) => b

noncomputable def powerConstraint {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V Symbol d)
    (c : Coordinates G t) (e : PowerEdge V d t) (A B : Alphabet Symbol d t) : Prop :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => True
  | some (b, edges) => ∀ f ∈ edges,
      localTest G (opinion G c e.1 A) (opinion G c b B) f

/-- Uniform event probability by counting, used below only for nonempty sample spaces. -/
noncomputable def uniformProb {X : Type*} [Fintype X] (P : X → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card : ℚ) / Fintype.card X

noncomputable def outgoingCount {V : Type*} [Fintype V] (d t : ℕ) (a : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : PowerEdge V d t => e.1 = a)).card

/-- Powering a finite constraint graph along random walks killed after each step,
with cutoff `5t`, as in J. Radhakrishnan and M. Sudan, "On Dinur's Proof of the
PCP Theorem", Bulletin of the AMS 44(1), 2007, Sections 5.6 and 5.8 and
Definition 5.13. See also J. Radhakrishnan, "Gap Amplification in PCPs Using Lazy
Random Walks", ICALP 2006, LNCS 4051, and I. Dinur, "The PCP Theorem by Gap
Amplification", Journal of the ACM 54(3), 2007.

The finite undirected graph is represented by reversible outgoing ports, allowing
parallel edges and loops. No spectral-expansion hypothesis is needed; the imported
`MathlibExt.Combinatorics.SpectralExpander.IsSpectralExpander` is background only.
Alphabet coordinates inject the radius-`t` neighborhood, and every neighborhood
assignment is representable. Powered edges retain the entire string even when
endpoints or stopped prefixes coincide. Killing is tested after traversing an
edge; a run surviving the cutoff gives an unconditionally accepting loop at its
start. The probability refinement assumes positive degree solely so a uniform
string exists; the construction and counts also cover degree zero. -/
public theorem_wanted killed_walk_power_wanted
    {V Symbol : Type*} [Fintype V] (d t : ℕ) (G : ConstraintGraph V Symbol d) (ht : 1 ≤ t) :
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
          G.head (walkVertex G a τ i.val) (τ i).1) ∧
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
