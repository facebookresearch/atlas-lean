/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Single-molecule dynamics in the classical scaling limit

In a reaction network at large volume, one tagged molecule sees the rest of the population as a
deterministic environment: the mean-field trajectory of the classical scaling limit. This module
gives the data that tracks one molecule through the reactions, the generator of the pair
(status of the tagged molecule, copy numbers) at a fixed volume, the rate function of the
time-inhomogeneous Markov chain the tagged molecule follows in the limit, and, as a wanted
statement, the convergence of the tagged molecule's law to that chain's law, uniformly on a
compact time interval.

The source states its convergence for one explicit coupling of the finite-volume system with the
limit chain, and also in the Skorokhod space of paths. This module states the consequence for
the one-time laws. The coupling, the path-space statement and the reconstruction of the
aggregate count process from independent copies of the limit chain are not stated here.

## References

* D. Cappelletti and G. A. Rempala, "Individual Molecules Dynamics in Reaction Network Models",
  *SIAM Journal on Applied Dynamical Systems* 22 (2023), 1344–1382,
  <https://doi.org/10.1137/21m1459563>; numbering as in arXiv:2111.08559v2.
-/

@[expose] public section

open Filter MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped Topology

namespace WantedExt.Biology.SingleMoleculeTrackingWanted

variable {S ρ : Type*}

/-- **The data that tracks one molecule through a reaction network.** The tagged molecule carries
a *status* in `T`, which records the species it belongs to and any extra history, such as having
been phosphorylated. `species` gives the species of a status, `cemetery` is the status of a
molecule that has left the system, and `transfer r a b` is the probability that the tagged
molecule passes from status `a` to status `b` when reaction `r` fires and consumes it, the
consumed molecule being chosen uniformly among the molecules of its species.

The cemetery is absorbing: a molecule that has left the system keeps that status whatever fires,
which is the source's condition that its transfer probabilities vanish. -/
structure TrackingData (G : ReactionNetwork S ρ) (T : Type*) [Fintype T] [DecidableEq T] where
  /-- The species a status belongs to. -/
  species : T → S
  /-- The status of a molecule that has left the system. -/
  cemetery : T
  /-- The probability of passing from one status to another when a reaction consumes the tagged
  molecule. -/
  transfer : ρ → T → T → ℝ
  /-- Transfer probabilities are nonnegative. -/
  transfer_nonneg : ∀ r a b, 0 ≤ transfer r a b
  /-- For each reaction and each status, the transfer probabilities sum to one. -/
  transfer_sum : ∀ r a, ∑ b, transfer r a b = 1
  /-- The cemetery is absorbing. -/
  transfer_cemetery : ∀ r b, transfer r cemetery b = if b = cemetery then 1 else 0

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- **The generator of the tracking stochastic reaction system.** For a stochastic reaction
network `C`, the pair (status, counts) moves as follows when reaction `r` fires: the tagged
molecule is among the `src r (species a)` consumed molecules of its species with probability
`src r (species a) / x (species a)`, and then passes to status `b` with probability
`transfer r a b`; otherwise it keeps its status. The counts move to `C.jump r x` either way.
This is the action of the generator on a function `f` of the pair.

The quotient is Lean's division: it is `0` where the count of the tagged molecule's species is
`0`, and the propensity of `C` vanishes unless the reaction's source complex fits inside the
counts, so the weight `src r (species a) / x (species a)` is used only where it lies in
`[0, 1]`. -/
noncomputable def trackingGenerator [Fintype ρ] (C : StochasticCRN S ρ)
    (D : TrackingData C.network T) (f : T → (S → ℕ) → ℝ) (a : T) (x : S → ℕ) : ℝ :=
  ∑ r, C.propensity r x *
    (((C.network.src r (D.species a) : ℝ) / (x (D.species a) : ℝ)) *
        (∑ b, D.transfer r a b * f b (C.jump r x)) +
      (1 - (C.network.src r (D.species a) : ℝ) / (x (D.species a) : ℝ)) * f a (C.jump r x) -
      f a x)

/-- `μ` is the law of the tracking system over `C` on `[0, T₀]`, started at `μ₀`: at each time
of that interval it is a nonnegative summable mass of at most one on pairs, and for every
finitely supported function `f` of the pair the expectation of `f` moves at the rate the
generator gives.

The weak form avoids indexing the forward equation by the predecessors of a state. The mass is
asked to be at most one rather than exactly one because a stochastic reaction network can
explode in finite time, and then the law of the non-exploded system is substochastic: the
minimal solution of the forward equation has mass the probability of no explosion by that time.
Every nonnegative solution dominates the minimal one, so the defect is at most that
probability. -/
def IsTrackingLaw [Fintype ρ] (C : StochasticCRN S ρ) (D : TrackingData C.network T) (T₀ : ℝ)
    (μ₀ : T → (S → ℕ) → ℝ) (μ : ℝ → T → (S → ℕ) → ℝ) : Prop :=
  (∀ a x, μ 0 a x = μ₀ a x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T₀, (∀ a x, 0 ≤ μ t a x) ∧
      Summable (fun p : T × (S → ℕ) => μ t p.1 p.2) ∧
      ∑' p : T × (S → ℕ), μ t p.1 p.2 ≤ 1) ∧
    ∀ f : T → (S → ℕ) → ℝ, (Set.Finite {p : T × (S → ℕ) | f p.1 p.2 ≠ 0}) →
      ∀ t ∈ Set.Icc (0 : ℝ) T₀,
        HasDerivAt (fun u => ∑' p : T × (S → ℕ), μ u p.1 p.2 * f p.1 p.2)
          (∑' p : T × (S → ℕ), μ t p.1 p.2 * trackingGenerator C D f p.1 p.2) t

/-- The law of the tagged molecule's status alone, the marginal of the law of the pair. -/
noncomputable def statusLaw (μ : ℝ → T → (S → ℕ) → ℝ) (t : ℝ) (a : T) : ℝ :=
  ∑' x : S → ℕ, μ t a x

/-- **The rate at which the tagged molecule changes status in the limit.** With the environment
following the mean-field trajectory `z`, the tagged molecule moves from status `a` to status `b`
through reaction `r` at rate `transfer r a b * src r (species a) * β r (z t) / z t (species a)`:
the reaction fires at rate about `V * β r (z t)` and consumes `src r (species a)` of the about
`V * z t (species a)` molecules of the tagged molecule's species, so the tagged molecule is one
of them at that rate. -/
noncomputable def limitRate [Fintype ρ] {G : ReactionNetwork S ρ} (D : TrackingData G T)
    (β : ρ → (S → ℝ) → ℝ) (z : ℝ → S → ℝ) (t : ℝ) (a b : T) : ℝ :=
  ∑ r, D.transfer r a b * (G.src r (D.species a) : ℝ) * β r (z t) / z t (D.species a)

/-- `q` is the law of the tagged molecule in the limit: it starts at `q₀` and solves the forward
equation of the time-inhomogeneous Markov chain with rates `limitRate` on `[0, T₀]`, probability
flowing into each status from the others and out of it into the others. The interval is the one
on which the mean-field trajectory that drives the rates is given. -/
def IsLimitLaw [Fintype ρ] {G : ReactionNetwork S ρ} (D : TrackingData G T)
    (β : ρ → (S → ℝ) → ℝ) (z : ℝ → S → ℝ) (T₀ : ℝ) (q₀ : T → ℝ) (q : ℝ → T → ℝ) : Prop :=
  (∀ a, q 0 a = q₀ a) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T₀, ∀ b : T,
      HasDerivAt (fun u => q u b)
        (∑ a, q t a * limitRate D β z t a b - q t b * ∑ a, limitRate D β z t b a) t

/-- The total variation distance between two laws on the finite status set: half the sum of the
absolute differences. -/
noncomputable def tvDist (p q : T → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

/-- **The source's balance condition on the transfer probabilities**, under which the aggregate
count process can be reconstructed from independent tagged molecules: for every reaction and
every status `b` other than the cemetery, the expected number of molecules that end the reaction
in status `b`, counted over the statuses the reaction consumes, is the number of molecules of
`b`'s species the reaction produces. -/
def IsBalanced {G : ReactionNetwork S ρ} (D : TrackingData G T) : Prop :=
  ∀ r : ρ, ∀ b : T, b ≠ D.cemetery →
    ∑ a ∈ Finset.univ.filter (fun a : T => a ≠ D.cemetery),
      (G.src r (D.species a) : ℝ) * D.transfer r a b = (G.prod r (D.species b) : ℝ)

/-- **Single-molecule dynamics in the classical scaling limit.** Fix a reaction network `G` on
finitely many species with finitely many reactions, tracking data `D` with finitely many
statuses, nonnegative limit propensities `β` that are Lipschitz on compact sets, and a horizon
`T₀ > 0`. Let `z` solve the mean-field equation `z' = ∑_r β r (z) (prod r - src r)` on `[0, T₀]`
with every coordinate bounded below by a positive constant there, and let `q` be the law of the
limit chain started at `q₀`. For each volume `V` let `C V` be a stochastic reaction network on
`G` whose propensities satisfy the classical scaling, `(C V).propensity r ⌊V • w⌋ / V → β r w`
uniformly on bounded sets of nonnegative densities, and let `μ V` be the law of the tracking
system over `C V` on `[0, T₀]`, started from the tagged molecule's law `q₀` and counts
`x₀ V` with `x₀ V / V → z 0`. Then the law of the tagged molecule's status converges to the
limit chain's, uniformly on `[0, T₀]`:

`lim_{V → ∞} sup_{t ∈ [0, T₀]} tvDist (statusLaw (μ V) t) (q t) = 0`.

The source proves more, and this statement does not: it couples the finite-volume system with
the limit chain on one probability space and bounds `P(Y^V t ≠ Y t)` uniformly in `t ≤ T₀`, with
explicit non-asymptotic error bounds (its Theorem 5.2), from which the convergence of the laws
stated here follows; it also gives convergence in the Skorokhod space of paths (its Theorem 5.3)
and the reconstruction of the aggregate count process from independent copies of the limit chain
under `IsBalanced` (its Theorem 5.5, with the uniform-in-time reading its Theorem A.2 proves).
None of those three is stated here.

Source: D. Cappelletti and G. A. Rempala, "Individual Molecules Dynamics in Reaction Network
Models", *SIAM Journal on Applied Dynamical Systems* 22 (2023), 1344–1382,
https://doi.org/10.1137/21m1459563; numbering as in arXiv:2111.08559v2: Section 2 for the
stochastic kinetics, Assumption 3.1 and Theorem 3.1 for the classical scaling limit of the
counts, Definition 4.1 for the tracking system, Lemma 5.1 for the rate of the limit chain, and
Theorem 5.2, whose conclusion about the laws is stated here. -/
theorem_wanted single_molecule_classical_scaling_limit
    [Fintype S] [Fintype ρ] (G : ReactionNetwork S ρ) (D : TrackingData G T)
    (β : ρ → (S → ℝ) → ℝ) (z : ℝ → S → ℝ) (q₀ : T → ℝ) (q : ℝ → T → ℝ)
    (C : ℕ → StochasticCRN S ρ) (hC : ∀ V, (C V).network = G)
    (μ : ℕ → ℝ → T → (S → ℕ) → ℝ) (x₀ : ℕ → S → ℕ)
    (T₀ : ℝ) (hT₀ : 0 < T₀) (hβ : ∀ r w, 0 ≤ β r w)
    (hβlip : ∀ r, ∀ K : Set (S → ℝ), IsCompact K → ∃ L : ℝ, ∀ u ∈ K, ∀ v ∈ K,
      |β r u - β r v| ≤ L * ∑ i, |u i - v i|)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T₀, ∀ i : S,
      HasDerivAt (fun s => z s i) (∑ r, β r (z t) * ((G.prod r i : ℝ) - G.src r i)) t)
    (hzpos : ∃ c > 0, ∀ t ∈ Set.Icc (0 : ℝ) T₀, ∀ i : S, c ≤ z t i)
    (hq : IsLimitLaw D β z T₀ q₀ q)
    (hscaling : ∀ r : ρ, ∀ C' > 0, Tendsto
      (fun V : ℕ => ⨆ w ∈ {w : S → ℝ | (∀ i, 0 ≤ w i) ∧ ∀ i, w i ≤ C'},
        |(C V).propensity r (fun i => ⌊(V : ℝ) * w i⌋₊) / V - β r w|) atTop (𝓝 0))
    (hμ : ∀ V : ℕ, IsTrackingLaw (C V) ((hC V).symm ▸ D) T₀
      (fun a x => if x = x₀ V then q₀ a else 0) (μ V))
    (hx₀ : ∀ i : S, Tendsto (fun V : ℕ => (x₀ V i : ℝ) / V) atTop (𝓝 (z 0 i))) :
    Tendsto (fun V : ℕ => ⨆ t ∈ Set.Icc (0 : ℝ) T₀, tvDist (statusLaw (μ V) t) (q t))
      atTop (𝓝 0)

end WantedExt.Biology.SingleMoleculeTrackingWanted
