/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation

/-!
# Reachability and irreducible state spaces of stochastic reaction networks

A stochastic reaction network with species `S` and reactions `ρ` is a continuous-time Markov
chain on `ℕ^S`: reaction `k` consumes `src k`, produces `prod k`, and moves the state `x` to
`x + ζ_k`, with `ζ_k = prod k - src k`, at rate `λ_k(x)`. This file sets up the objects of
Gupta and Khammash's identification of the closed communication classes of such a chain:

* the conservation relations `γ` (`γ ⊥ ζ_k` for every `k`), the state space `ℰ₀` of the states
  that satisfy every conservation relation of an initial state `x₀`, and the reachability relation
  (a finite sequence of reactions, each with positive propensity where it fires);
* the mass-action-type condition `λ_k(x) > 0 ↔ x ≥ src k` on `ℰ₀` (Assumption 2.1) and irreducible
  state spaces (closed communication classes);
* the bounded species, their state set `ℰ_b`, and the free and restricted species (Section 3);
* the birth-cascade tree of a network whose species split into bounded and free ones, its leaves,
  death-exhaustive leaves and singularly-degradable species (Section 4.4).

It proves positive additivity of reachability (Proposition 2.2 of the source). The remaining
results of the source are stated in
`WantedExt/Biology/Biophysics/IrreducibleStateSpacesWanted.lean`.

## Encoding

* Reachability is defined by sequences of reactions with positive propensity. The source defines
  `x → y` by `p_x(t, y) > 0` for some `t`, and notes that this amounts to such a sequence
  (Section 2.1).
* Propensities are real-valued and only their positivity enters, so a negative value acts as `0`
  (the source's propensities are nonnegative). The source's condition (1.2), that a reaction with
  positive propensity keeps the state in `ℕ^S`, is built into the transition relation: a transition
  exists only to a state of `ℕ^S`.
* The source writes `ℰ₀ = {x ∈ ℕ^d : Γᵀ x = c}` with `Γ` a basis of the conservation relations
  and `c = Γᵀ x₀` (equations (1.10)–(1.11)); `stateSpace N x₀` asks the equivalent condition
  `⟨γ, x⟩ = ⟨γ, x₀⟩` for every conservation relation `γ`.
* The source relabels the species so that bounded, free and restricted species come in blocks;
  here the blocks are sets or subtypes of species and no relabeling is needed.

## References

* A. Gupta and M. Khammash, "Computational identification of irreducible state-spaces for
  stochastic reaction networks", SIAM J. Appl. Dyn. Syst. 17 (2018) 1213–1266,
  https://doi.org/10.1137/17M1134299; numbering of arXiv:1505.06594v5.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.IrreducibleStateSpaces

open MathlibExt.Biology.Dynamics.ComplexBalanced

noncomputable section

variable {S ρ : Type*}

/-! ### Reachability -/

/-- **Stoichiometry vector.** The stoichiometry vector `ζ_k = prod k - src k` of reaction `k`,
with real entries. -/
def stoich (N : ReactionNetwork S ρ) (k : ρ) : S → ℝ :=
  fun s => (N.prod k s : ℝ) - N.src k s

/-- **Conservation relation.** `γ` is a conservation relation of the network: it is orthogonal to
every stoichiometry vector, `∑ s, γ s ζ_k s = 0` for each reaction `k` (the left null space of the
stoichiometry matrix; `γ = 0` is included). -/
def IsConservationRelation [Fintype S] (N : ReactionNetwork S ρ) (γ : S → ℝ) : Prop :=
  ∀ k, ∑ s, γ s * stoich N k s = 0

/-- **State space of an initial state.** The state space `ℰ₀` of the network started at `x₀`: the
states `x : S → ℕ` with `⟨γ, x⟩ = ⟨γ, x₀⟩` for every conservation relation `γ`, equivalently
`Γᵀ x = Γᵀ x₀` for a matrix `Γ` whose columns form a basis of the conservation relations. -/
def stateSpace [Fintype S] (N : ReactionNetwork S ρ) (x₀ : S → ℕ) : Set (S → ℕ) :=
  {x | ∀ γ, IsConservationRelation N γ → ∑ s, γ s * (x s : ℝ) = ∑ s, γ s * (x₀ s : ℝ)}

/-- **One transition.** With propensities `lam`, the chain can jump from `x` to `y`: some reaction
`k` has `lam k x > 0` and `y = x + ζ_k` (in particular `x + ζ_k` has natural entries). -/
def Step (N : ReactionNetwork S ρ) (lam : ρ → (S → ℕ) → ℝ) (x y : S → ℕ) : Prop :=
  ∃ k, 0 < lam k x ∧ ∀ s, (y s : ℤ) = x s + N.prod k s - N.src k s

/-- **Reachability.** `y` is reachable from `x`: a finite sequence of transitions, possibly empty,
leads from `x` to `y`. -/
def Reaches (N : ReactionNetwork S ρ) (lam : ρ → (S → ℕ) → ℝ) : (S → ℕ) → (S → ℕ) → Prop :=
  Relation.ReflTransGen (Step N lam)

/-- **Mass-action-type propensities** (Assumption 2.1 of the source). On the set `E`, reaction `k`
has positive propensity at `x` exactly when `x` holds at least the molecules the reaction
consumes: `0 < lam k x ↔ src k ≤ x`. -/
def IsMassActionType (N : ReactionNetwork S ρ) (lam : ρ → (S → ℕ) → ℝ) (E : Set (S → ℕ)) :
    Prop :=
  ∀ k, ∀ x ∈ E, 0 < lam k x ↔ N.src k ≤ x

/-- **Irreducible state space** (a closed communication class). A nonempty set `E ⊆ E₀` that is
closed under the dynamics within `E₀` (every state of `E₀` reachable from a state of `E` lies in
`E`) and in which any state is reachable from any other. -/
def IsIrreducibleStateSpace (N : ReactionNetwork S ρ) (lam : ρ → (S → ℕ) → ℝ)
    (E₀ E : Set (S → ℕ)) : Prop :=
  E ⊆ E₀ ∧ E.Nonempty ∧ (∀ x ∈ E, ∀ y ∈ E₀, Reaches N lam x y → y ∈ E) ∧
    ∀ x ∈ E, ∀ y ∈ E, Reaches N lam x y

/-- **The inverse network.** The network with every reaction reversed: reaction `k` consumes
`prod k` and produces `src k` (Section 2.4 of the source). -/
def inverseNetwork (N : ReactionNetwork S ρ) : ReactionNetwork S ρ :=
  ⟨N.prod, N.src⟩

/-! ### Positive additivity -/

variable [Fintype S] {N : ReactionNetwork S ρ} {lam : ρ → (S → ℕ) → ℝ} {x₀ : S → ℕ}

/-- **A transition stays in the state space.** If `x ∈ ℰ₀` and the chain can jump from `x` to
`y`, then `y ∈ ℰ₀`. -/
theorem mem_stateSpace_of_step {x y : S → ℕ} (hx : x ∈ stateSpace N x₀) (h : Step N lam x y) :
    y ∈ stateSpace N x₀ := by
  obtain ⟨k, -, hk⟩ := h
  intro γ hγ
  have hy : ∀ s, (y s : ℝ) = x s + stoich N k s := by
    intro s
    have h1 := congrArg (Int.cast : ℤ → ℝ) (hk s)
    push_cast at h1
    rw [h1, stoich]
    ring
  simp only [hy, mul_add, Finset.sum_add_distrib, hγ k, add_zero]
  exact hx γ hγ

/-- **Reachable states stay in the state space.** If `x ∈ ℰ₀` and `y` is reachable from `x`, then
`y ∈ ℰ₀`. -/
theorem mem_stateSpace_of_reaches {x y : S → ℕ} (hx : x ∈ stateSpace N x₀)
    (h : Reaches N lam x y) : y ∈ stateSpace N x₀ := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact mem_stateSpace_of_step ih hbc

/-- **Positive additivity of reachability** (Proposition 2.2 of Gupta and Khammash). Let the
propensities be of mass-action type on the state space `ℰ₀` of `x₀` (`λ_k(x) > 0` exactly when
`x ≥ src k`, for `x ∈ ℰ₀`). If `x ∈ ℰ₀`, `y` is reachable from `x` and `x + z ∈ ℰ₀` for some
`z ∈ ℕ^S`, then `y + z ∈ ℰ₀` and `y + z` is reachable from `x + z`. The source also assumes
`y ∈ ℰ₀`, which follows from `x ∈ ℰ₀`. -/
theorem reaches_add (hlam : IsMassActionType N lam (stateSpace N x₀)) {x y : S → ℕ}
    (hx : x ∈ stateSpace N x₀) (z : S → ℕ) (hxy : Reaches N lam x y)
    (hxz : x + z ∈ stateSpace N x₀) :
    y + z ∈ stateSpace N x₀ ∧ Reaches N lam (x + z) (y + z) := by
  have hz : ∀ γ, IsConservationRelation N γ → ∑ s, γ s * (z s : ℝ) = 0 := by
    intro γ hγ
    have h1 := hxz γ hγ
    have h2 := hx γ hγ
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib] at h1
    linarith
  have hadd : ∀ u ∈ stateSpace N x₀, u + z ∈ stateSpace N x₀ := by
    intro u hu γ hγ
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, hz γ hγ, add_zero]
    exact hu γ hγ
  induction hxy with
  | refl => exact ⟨hxz, Relation.ReflTransGen.refl⟩
  | @tail b c hab hbc ih =>
    have hb : b ∈ stateSpace N x₀ := mem_stateSpace_of_reaches hx hab
    have hc : c ∈ stateSpace N x₀ := mem_stateSpace_of_step hb hbc
    obtain ⟨k, hk, hck⟩ := hbc
    have hsrc : N.src k ≤ b := (hlam k b hb).1 hk
    refine ⟨hadd c hc, ih.2.tail ⟨k, ?_, fun s => ?_⟩⟩
    · exact (hlam k (b + z) (hadd b hb)).2 fun s => le_trans (hsrc s) (Nat.le_add_right _ _)
    · have := hck s
      simp only [Pi.add_apply, Nat.cast_add]
      omega

/-! ### Bounded, free and restricted species (Section 3) -/

/-- **Stoichiometry matrix.** The `S × ρ` matrix whose column `k` is `ζ_k`. -/
def stoichMatrix (N : ReactionNetwork S ρ) : Matrix S ρ ℝ :=
  fun s k => stoich N k s

/-- **Bounded species.** Species `i` is bounded: some conservation relation `γ` with nonnegative
entries has `γ i = 1`. Equivalently the linear program (3.28) of the source is feasible, so
`b_i < ∞`; such a species has a bounded copy number. -/
def IsBoundedSpecies (N : ReactionNetwork S ρ) (i : S) : Prop :=
  ∃ γ, IsConservationRelation N γ ∧ (∀ s, 0 ≤ γ s) ∧ γ i = 1

/-- **Copy-number bound of a species** (the linear program (3.28) of the source). The infimum of
`⟨γ, x₀⟩` over the conservation relations `γ` with nonnegative entries and `γ i = 1`; it is the
source's `b_i = min ⟨c, α⟩` over `Γ α ≥ 0`, `⟨e_i, Γ α⟩ = 1`, since `⟨c, α⟩ = ⟨Γ α, x₀⟩`. For a
species that is not bounded the set is empty and the value is Lean's `sInf ∅ = 0`; it is used
only for bounded species. -/
def speciesBound (N : ReactionNetwork S ρ) (x₀ : S → ℕ) (i : S) : ℝ :=
  sInf ((fun γ : S → ℝ => ∑ s, γ s * (x₀ s : ℝ)) ''
    {γ | IsConservationRelation N γ ∧ (∀ s, 0 ≤ γ s) ∧ γ i = 1})

/-- The bounded species, as a type. -/
abbrev BoundedSpecies (N : ReactionNetwork S ρ) : Type _ := {s // IsBoundedSpecies N s}

/-- The unbounded species, as a type. -/
abbrev UnboundedSpecies (N : ReactionNetwork S ρ) : Type _ := {s // ¬ IsBoundedSpecies N s}

open Classical in
/-- **State set of the bounded species** (`ℰ_b`, equations (3.30)–(3.31) of the source). The
vectors `x_b` of copy numbers of the bounded species with `x_b i ≤ b_i` for each bounded species
and `⟨γ, x_b⟩ = ⟨γ, x₀⟩` for every conservation relation `γ` that vanishes on the unbounded
species; these are the relations `(γ̂, 0)` with `γ̂` in the left null space of the bounded rows
of the stoichiometry matrix, and `⟨γ, x₀⟩` is the source's `ĉ`. -/
def boundedStateSet (N : ReactionNetwork S ρ) (x₀ : S → ℕ) : Set (BoundedSpecies N → ℕ) :=
  {xb | (∀ i, (xb i : ℝ) ≤ speciesBound N x₀ i) ∧
    ∀ γ, IsConservationRelation N γ → (∀ s, ¬ IsBoundedSpecies N s → γ s = 0) →
      ∑ i : BoundedSpecies N, γ i * (xb i : ℝ) = ∑ s, γ s * (x₀ s : ℝ)}

/-- **No conservation relation couples bounded with unbounded species** (Assumption 3.1 of the
source): the rank of the stoichiometry matrix is the sum of the ranks of its bounded rows and of
its unbounded rows. -/
def NoMixedConservation [Fintype ρ] (N : ReactionNetwork S ρ) : Prop :=
  (stoichMatrix N).rank =
    ((stoichMatrix N).submatrix (Subtype.val : BoundedSpecies N → S) id).rank +
      ((stoichMatrix N).submatrix (Subtype.val : UnboundedSpecies N → S) id).rank

/-- **Admissible set of free species** (the set `ℐ_f` of (3.34) in the source). `Df` is a set of
unbounded species with as many elements as the rank `d_f` of the unbounded rows of the
stoichiometry matrix, such that no nonzero conservation relation vanishing on the bounded species
vanishes on all the unbounded species outside `Df`. This is the source's condition that the matrix
`A_I` of (3.33), formed by the unit vectors of `Df` and a basis of the conservation relations among
the unbounded species, has full rank. The unbounded species outside `Df` are the restricted
species. -/
def IsFreeSpeciesSet [Fintype ρ] (N : ReactionNetwork S ρ) (Df : Finset S) : Prop :=
  (∀ s ∈ Df, ¬ IsBoundedSpecies N s) ∧
    Df.card = ((stoichMatrix N).submatrix (Subtype.val : UnboundedSpecies N → S) id).rank ∧
    ∀ δ, IsConservationRelation N δ → (∀ s, IsBoundedSpecies N s → δ s = 0) →
      (∀ s, ¬ IsBoundedSpecies N s → s ∉ Df → δ s = 0) → δ = 0

/-- The free species `Df`, as a type. -/
abbrev FreeSpecies (Df : Finset S) : Type _ := {s // s ∈ Df}

/-- The restricted species: the unbounded species outside `Df`, as a type. -/
abbrev RestrictedSpecies (N : ReactionNetwork S ρ) (Df : Finset S) : Type _ :=
  {s // ¬ IsBoundedSpecies N s ∧ s ∉ Df}

open Classical in
/-- **The affine map of the restricted species** (equation (3.38) of the source). `φ` sends the
copy numbers `x_f` of the free species to those of the restricted species: for all real vectors
`x_f` and `x_r`, `x_r = φ x_f` exactly when `⟨δ, (x_f, x_r)⟩ = ⟨δ, x₀⟩` for every conservation
relation `δ` that vanishes on the bounded species. This is the source's relation
`Δ₁ᵀ x_f + Δ₂ᵀ x_r = ĉ`, written for all such relations rather than for a basis. -/
def IsRestrictedSpeciesMap (N : ReactionNetwork S ρ) (x₀ : S → ℕ) (Df : Finset S)
    (φ : (FreeSpecies Df → ℝ) → (RestrictedSpecies N Df → ℝ)) : Prop :=
  ∀ xf xr, xr = φ xf ↔ ∀ δ, IsConservationRelation N δ → (∀ s, IsBoundedSpecies N s → δ s = 0) →
    ∑ f : FreeSpecies Df, δ f * xf f + ∑ r : RestrictedSpecies N Df, δ r * xr r =
      ∑ s, δ s * (x₀ s : ℝ)

/-! ### The reduced network (Section 4.1) -/

/-- The species of the reduced network: the bounded species, then the free species `Df`. -/
abbrev ReducedSpecies (N : ReactionNetwork S ρ) (Df : Finset S) : Type _ :=
  BoundedSpecies N ⊕ FreeSpecies Df

/-- The species of the original network that a species of the reduced network stands for. -/
def ReducedSpecies.val {N : ReactionNetwork S ρ} {Df : Finset S} : ReducedSpecies N Df → S :=
  Sum.elim Subtype.val Subtype.val

/-- **The reduced network** (Section 4.1 of the source): the restricted species are removed and
each reaction keeps its stoichiometry on the bounded and free species. -/
def reducedNetwork (N : ReactionNetwork S ρ) (Df : Finset S) :
    ReactionNetwork (ReducedSpecies N Df) ρ :=
  ⟨fun k s => N.src k s.val, fun k s => N.prod k s.val⟩

/-- **Initial state of the reduced network**: the copy numbers of the bounded and free species in
`x₀`. -/
def reducedInit {N : ReactionNetwork S ρ} {Df : Finset S} (x₀ : S → ℕ) : ReducedSpecies N Df → ℕ :=
  fun s => x₀ s.val

/-- **The restricted copy numbers from the free ones**, for an affine map `x ↦ F₀ + F₁ x` with
natural coefficients: the restricted species `r` gets `F₀ r + ∑_f F₁ r f · x f`. -/
def restrictedCount {N : ReactionNetwork S ρ} {Df : Finset S} (F₀ : RestrictedSpecies N Df → ℕ)
    (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ) (xf : FreeSpecies Df → ℕ)
    (r : RestrictedSpecies N Df) : ℕ :=
  F₀ r + ∑ f, F₁ r f * xf f

open Classical in
/-- **The full state of a reduced state**: the copy numbers of the bounded and free species, and
`F₀ + F₁ x_f` for the restricted species. -/
def liftState {N : ReactionNetwork S ρ} {Df : Finset S} (F₀ : RestrictedSpecies N Df → ℕ)
    (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ) (x : ReducedSpecies N Df → ℕ) : S → ℕ :=
  fun s => if hb : IsBoundedSpecies N s then x (.inl ⟨s, hb⟩) else
    if hf : s ∈ Df then x (.inr ⟨s, hf⟩) else
      restrictedCount F₀ F₁ (fun f => x (.inr f)) ⟨s, hb, hf⟩

/-- **Propensities of the reduced network** (equation (4.40) of the source):
`λ̃_k(x_b, x_f) = λ_k(x_b, x_f, F₀ + F₁ x_f)`. The source's `λ̃_k(x_b, x_f) = λ_k(x_b, x_f, φ(x_f))`
is defined on all of `ℕ^{d_b} × ℕ^{d_f}` exactly when the affine map `φ` sends `ℕ^{d_f}` into
`ℕ^{d_r}`, that is, when `φ(x) = F₀ + F₁ x` with natural `F₀` and `F₁`. -/
def reducedPropensity {N : ReactionNetwork S ρ} {Df : Finset S} (lam : ρ → (S → ℕ) → ℝ)
    (F₀ : RestrictedSpecies N Df → ℕ) (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ) :
    ρ → (ReducedSpecies N Df → ℕ) → ℝ :=
  fun k x => lam k (liftState F₀ F₁ x)

/-- **Compatibility of the affine map with the network** (Assumption 4.1, condition (4.41) of the
source, for `φ(x) = F₀ + F₁ x` with natural coefficients): for every reaction `k` and restricted
species `r`, `src k r ≤ F₀ r + ∑_f F₁ r f · src k f`. -/
def IsCompatible {Df : Finset S} (N : ReactionNetwork S ρ) (F₀ : RestrictedSpecies N Df → ℕ)
    (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ) : Prop :=
  ∀ k (r : RestrictedSpecies N Df), N.src k r ≤ F₀ r + ∑ f, F₁ r f * N.src k f

/-! ### The birth-cascade tree (Section 4.4)

Here the species are `B ⊕ F`: bounded species `B` and free species `F`. A reaction set `ks`
and a set `Eb` of states of the bounded species are parameters, so that the same definitions give
the death-cascade tree, which is the birth-cascade tree of an inverse network restricted to a class
of bounded states and to some reactions. -/

section Cascade

variable {B F ι : Type*} [Fintype F]

/-- **Reactions available at a bounded state** (`K_r(y, A)` of the source, within the reaction
set `ks`): reaction `k ∈ ks` can fire as far as the bounded species are concerned at the bounded
state `y` (`y ≥ src_b k`), and it consumes only free species in `A`. -/
def IsAvailable (N : ReactionNetwork (B ⊕ F) ι) (ks : Set ι) (A : Finset F) (y : B → ℕ)
    (k : ι) : Prop :=
  k ∈ ks ∧ (∀ b, N.src k (.inl b) ≤ y b) ∧ ∀ i, 0 < N.src k (.inr i) → i ∈ A

/-- **One step of the bounded species** (the zero-pattern matrix `Z(A)` of (4.43) in the source):
`y, y' ∈ Eb` and `y' = y + ζ_k` on the bounded species for a reaction `k` available at `y`. -/
def BoundedStep (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι)
    (A : Finset F) (y y' : B → ℕ) : Prop :=
  y ∈ Eb ∧ y' ∈ Eb ∧ ∃ k, IsAvailable N ks A y k ∧
    ∀ b, (y' b : ℤ) = y b + N.prod k (.inl b) - N.src k (.inl b)

/-- **Reachability of bounded states** (the reachability matrix `Ω` of (4.44)): a finite
sequence of bounded steps, possibly empty, leads from `y` to `y'`. -/
def BoundedReaches (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι)
    (A : Finset F) : (B → ℕ) → (B → ℕ) → Prop :=
  Relation.ReflTransGen (BoundedStep N Eb ks A)

/-- **Closed communication class of bounded states** (a closed class of the relation `Θ(A)` of
(4.45); the set `𝒞(A)` of the source): a nonempty set `C ⊆ Eb`, closed under bounded
reachability, in which any two states reach each other. -/
def IsClosedClass (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι)
    (A : Finset F) (C : Set (B → ℕ)) : Prop :=
  C ⊆ Eb ∧ C.Nonempty ∧ (∀ y ∈ C, ∀ y', BoundedReaches N Eb ks A y y' → y' ∈ C) ∧
    ∀ y ∈ C, ∀ y' ∈ C, BoundedReaches N Eb ks A y y'

open Classical in
/-- **New free species of a node** (the set `𝔹(C, A)` of (4.56)): the free species outside `A`
produced by a reaction available at some state of `C`. -/
def newSpecies (N : ReactionNetwork (B ⊕ F) ι) (ks : Set ι) (C : Set (B → ℕ))
    (A : Finset F) : Finset F :=
  Finset.univ.filter fun i => i ∉ A ∧ ∃ y ∈ C, ∃ k, IsAvailable N ks A y k ∧ 0 < N.prod k (.inr i)

open Classical in
/-- **The generations of the birth-cascade tree** (Section 4.4 of the source). Generation `0`
consists of the nodes `(C, ∅)` with `C` a closed class for `A = ∅`. A node `(C', A')` is in
generation `l + 1` when some node `(C, A)` of generation `l` has new species, `A' = A ∪ 𝔹(C, A)`,
`C'` is a closed class for `A'`, and `C` reaches `C'`: some state of `C'` is reachable from some
state of `C` for `A'` (equivalently `C ⊆ C'`, or `C` lies in an open class for `A'` from which
`C'` is reachable, the source's definition of the map `Ψ`). -/
def cascadeGeneration (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι) :
    ℕ → Set (Set (B → ℕ) × Finset F)
  | 0 => {p | p.2 = ∅ ∧ IsClosedClass N Eb ks ∅ p.1}
  | l + 1 => {p | ∃ q ∈ cascadeGeneration N Eb ks l, (newSpecies N ks q.1 q.2).Nonempty ∧
      p.2 = q.2 ∪ newSpecies N ks q.1 q.2 ∧ IsClosedClass N Eb ks p.2 p.1 ∧
      ∃ y ∈ q.1, ∃ y' ∈ p.1, BoundedReaches N Eb ks p.2 y y'}

/-- **Leaf of the birth-cascade tree**: a node of the tree with no new species, so no outgoing
edge (relation (4.57)). -/
def IsCascadeLeaf (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι)
    (p : Set (B → ℕ) × Finset F) : Prop :=
  (∃ l, p ∈ cascadeGeneration N Eb ks l) ∧ newSpecies N ks p.1 p.2 = ∅

/-- **Minimal leaf**: a leaf `(C, A)` such that every leaf `(C', A')` with `C' ⊆ C` and
`A' ⊆ A` equals `(C, A)`. -/
def IsMinimalCascadeLeaf (N : ReactionNetwork (B ⊕ F) ι) (Eb : Set (B → ℕ)) (ks : Set ι)
    (p : Set (B → ℕ) × Finset F) : Prop :=
  IsCascadeLeaf N Eb ks p ∧
    ∀ q, IsCascadeLeaf N Eb ks q → q.1 ⊆ p.1 → q.2 ⊆ p.2 → q = p

/-- **Reactions available on a class** (`K_r(C, A)` of the source, over all reactions): the
reactions available at some state of `C` that consume only free species in `A`. -/
def availableReactions (N : ReactionNetwork (B ⊕ F) ι) (C : Set (B → ℕ)) (A : Finset F) :
    Set ι :=
  {k | ∃ y ∈ C, IsAvailable N Set.univ A y k}

/-- **Death-exhaustive leaf** (Section 4.4 of the source). The death-cascade tree of `(C, A)` is
the birth-cascade tree of the inverse network, with the bounded states restricted to `C` and the
reactions restricted to `K_r(C, A)`; the leaf `(C, A)` is death-exhaustive if that tree has a leaf
of the form `(C', A)`. (The source also removes the free species outside `A`; the reactions of
`K_r(C, A)` neither consume nor, at a leaf, produce them, so the tree is the same.) -/
def IsDeathExhaustive (N : ReactionNetwork (B ⊕ F) ι) (p : Set (B → ℕ) × Finset F) : Prop :=
  ∃ C', IsCascadeLeaf (inverseNetwork N) p.1 (availableReactions N p.1 p.2) (C', p.2)

/-- **Reactions without bounded species that stay in `A`** (the set `K̃_p(A)` of (4.59)): the
reactions that neither consume nor produce bounded species and produce no free species outside
`A`. -/
def degradationReactions (N : ReactionNetwork (B ⊕ F) ι) (A : Finset F) : Set ι :=
  {k | (∀ b, N.src k (.inl b) = 0) ∧ (∀ b, N.prod k (.inl b) = 0) ∧
    ∀ i, 0 < N.prod k (.inr i) → i ∈ A}

/-- **Singularly-degradable free species with respect to `A`** (condition (4.53) of the source
with the reactions `K̃_p(A)`): `-e_i` is a combination with natural coefficients of the free parts
of the stoichiometry vectors of reactions in `K̃_p(A)`. -/
def IsSingularlyDegradable [Fintype ι] (N : ReactionNetwork (B ⊕ F) ι) (A : Finset F) (i : F) :
    Prop :=
  ∃ a : ι → ℕ, (∀ k, a k ≠ 0 → k ∈ degradationReactions N A) ∧
    ∑ k, (a k : ℤ) * ((N.prod k (.inr i) : ℤ) - N.src k (.inr i)) = -1 ∧
    ∀ j ≠ i, ∑ k, (a k : ℤ) * ((N.prod k (.inr j) : ℤ) - N.src k (.inr j)) = 0

/-- **The states of a leaf** (`C × ℕ^{|A|} × {0}` of the source, without relabeling the species):
the bounded part is in `C` and the free species outside `A` are absent. -/
def leafStates (C : Set (B → ℕ)) (A : Finset F) : Set (B ⊕ F → ℕ) :=
  {x | (fun b => x (.inl b)) ∈ C ∧ ∀ i ∉ A, x (.inr i) = 0}

/-- **Product state space** `Eb × ℕ^{F}`: the bounded part is in `Eb`, the free part is
arbitrary. -/
def productStates (Eb : Set (B → ℕ)) : Set (B ⊕ F → ℕ) :=
  {x | (fun b => x (.inl b)) ∈ Eb}

end Cascade

end

end Domains.Biology.Biophysics.IrreducibleStateSpaces
