/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.DegeneratePeriodicVolterra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.Support

/-!
# Subharmonic coexistence states and symbolic dynamics

The bifurcation statements concern disjoint seasons. The horseshoe statement is a
separate result: the two weights overlap in the first part of the period. Its threshold
for the second part is uniform over extensions of the first part's predator weight.
-/

@[expose] public section

open DegeneratePeriodicVolterra Set MeasureTheory

namespace DegeneratePeriodicVolterra

/-- A degenerate weight pair of period `T > 0` consists of two continuous, nonnegative,
`T`-periodic real weights with positive integrals over `[0,T]` whose closed supports have
intersection of Lebesgue measure zero.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 2, (2.1). -/
def DegenerateWeights (T : ℝ) (α β : ℝ → ℝ) : Prop :=
  0 < T ∧ Continuous α ∧ Continuous β ∧ Function.Periodic α T ∧ Function.Periodic β T ∧
    (∀ t, 0 ≤ α t ∧ 0 ≤ β t) ∧ (0 < ∫ t in 0..T, α t) ∧ (0 < ∫ t in 0..T, β t) ∧
    volume (tsupport α ∩ tsupport β) = 0

/-- For real `r` and period parameter `P`, the nontrivial periodic data consist of initial
pairs other than `(1,1)` of strictly positive solutions of the `r,α,β` Volterra equations
which repeat after `P` at every time. `P` is not asserted to be a least period.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Section 2, before (2.5). -/
def periodicData (r : ℝ) (α β : ℝ → ℝ) (P : ℝ) : Set (ℝ × ℝ) :=
  {p | p ≠ (1, 1) ∧ ∃ z, IsPositiveSolution r α β z ∧ Function.Periodic z P ∧ z 0 = p}

/-- For degenerate weights of period `T > 0`, one prey season of mass `A > 0` followed by
one predator season of mass `B > 0`, and `r > 0` strictly above `2 / √(A B)`, exactly two
non-equilibrium positive initial pairs give `2T`-periodic trajectories. The two points are
counted as initial data, not as two time-translation classes.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem_wanted exactly_two_double_period {T A B r : ℝ} {α β : ℝ → ℝ}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T [(true, A), (false, B)])
    (hr : 0 < r) (hcrit : 2 / Real.sqrt (A * B) < r) :
    Nonempty (Fin 2 ≃ ↥(periodicData r α β (2 * T)))

/-- With degenerate `T`-periodic weights, one prey season then one predator season of the
same positive mass `A`, `r > 0`, `r > 2/A`, and integer `n ≥ 2`, there are at least `n`
(even `n`) or `n-1` (odd `n`) distinct non-equilibrium positive `nT`-periodic initial data
on the diagonal `u(0) = v(0)`. These need not all have least period `nT`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem_wanted diagonal_periodic_multiplicity {T A r : ℝ} {α β : ℝ → ℝ} {n : ℕ}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T [(true, A), (false, A)])
    (hr : 0 < r) (hcrit : 2 / A < r) (hn : 2 ≤ n) :
    Nonempty (Fin (if Even n then n else n - 1) ↪
      {p : ℝ × ℝ // p ∈ periodicData r α β (n * T) ∧ p.1 = p.2})

/-- Suppose the degenerate weights have least common positive period `T`, with `m ≥ 1`
alternating pairs of seasons starting with either type and all masses equal to `A > 0`.
For `r > 0`, `r > 2/A`, and `n m > 2`, at least `φ(n m)` positive off-equilibrium
solutions with diagonal initial data have **least positive real period** `nT`. If `m = 1`
and `n m` is odd, these solutions can be chosen in distinct classes modulo shifts by an
integer multiple of `T`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.22)–(2.24),
Theorem 2.4 and Proposition 2.3; the period convention is in Section 1 following (1.7). -/
theorem_wanted totient_minimal_period {T A r : ℝ} {α β : ℝ → ℝ} {n m : ℕ} (prey : Bool)
    (hw : DegenerateWeights T α β)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic α p ∧ Function.Periodic β p} T)
    (hm : 1 ≤ m) (hnm : 2 < n * m)
    (hs : HasSeasons α β 0 T (List.replicate m [(prey, A), (!prey, A)]).flatten)
    (hr : 0 < r) (hcrit : 2 / A < r) :
    ∃ z : Fin (n * m).totient → ℝ → ℝ × ℝ, Function.Injective (fun i => z i 0) ∧
      (∀ i, IsPositiveSolution r α β (z i) ∧ z i 0 ≠ (1, 1) ∧ (z i 0).1 = (z i 0).2 ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (z i) p} (n * T)) ∧
      (m = 1 → Odd (n * m) → ∀ i j, i ≠ j → ∀ k : ℤ, z i (k * T) ≠ z j 0)

/-- For a period `T > 0` of continuous degenerate weights with positive integrals and an
alternating season list `w` on `[0,T]`, for all sufficiently large positive `r` a
non-equilibrium positive `T`-periodic solution exists if and only if `w` has at least
four seasons, counting both types on this closed period before identifying its ends.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.6. -/
theorem_wanted harmonic_iff_four_seasons {T : ℝ} {α β : ℝ → ℝ} {w : List (Bool × ℝ)}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T w)
    (ha : w.IsChain (fun s t => s.1 ≠ t.1)) :
    ∃ R ≥ (0 : ℝ), ∀ r > R, (periodicData r α β T).Nonempty ↔ 4 ≤ w.length

/-- Equal mass on the periodic cycle means that every interior season has mass `A` and
the first and last seasons each have mass `A` if of different types, or have combined
mass `A` if of the same type. For an empty list there is no mass constraint; for a
single season its mass must be `A`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.24), (2.38), (2.39). -/
def HasCyclicMass (w : List (Bool × ℝ)) (A : ℝ) : Prop :=
  w = [] ∨ (∃ s : Bool, w = [(s, A)]) ∨
    ∃ (first : Bool × ℝ) (middle : List (Bool × ℝ)) (last : Bool × ℝ),
      w = first :: (middle ++ [last]) ∧ (∀ s ∈ middle, s.2 = A) ∧
        (if first.1 = last.1 then first.2 + last.2 = A else first.2 = A ∧ last.2 = A)

/-- Suppose the degenerate weights of period `T > 0` have an alternating season list `w`
with common positive mass `A` after joining end seasons of the same type. For `r > 0`
and `r > 2/A`, solutions of every subharmonic order `n ≥ 2` exist exactly when there are
at least two seasons. An order-`n` solution repeats after `nT` and not after any `jT`
with `1 ≤ j < n`; no assertion about nonintegral multiples of `T` is made here.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.6. -/
theorem_wanted all_orders_iff_two_seasons {T A r : ℝ} {α β : ℝ → ℝ}
    {w : List (Bool × ℝ)} (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T w)
    (ha : w.IsChain (fun s t => s.1 ≠ t.1)) (hm : HasCyclicMass w A)
    (hr : 0 < r) (hcrit : 2 / A < r) :
    (∀ n : ℕ, 2 ≤ n → ∃ z, IsPositiveSolution r α β z ∧ z 0 ≠ (1, 1) ∧
      Function.Periodic z (n * T) ∧ ∀ j : ℕ, 0 < j → j < n → ¬ Function.Periodic z (j * T)) ↔
      2 ≤ w.length

/-- For degenerate `T`-periodic weights with two alternating seasons of each type,
let `A₁,A₂ > 0` be the prey season masses and `B₁,B₂ > 0` the predator season masses,
in chronological order within each type. Either type may occur first. For `r > 0`
strictly above `√((A₁+A₂)(B₁+B₂)/(A₁A₂B₁B₂))`, at least two distinct non-equilibrium
positive initial states give `T`-periodic solutions.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.7, (2.42). -/
theorem_wanted two_pair_harmonics {T A₁ A₂ B₁ B₂ r : ℝ} {α β : ℝ → ℝ}
    (hw : DegenerateWeights T α β)
    (hs : HasSeasons α β 0 T [(true, A₁), (false, B₁), (true, A₂), (false, B₂)] ∨
      HasSeasons α β 0 T [(false, B₁), (true, A₁), (false, B₂), (true, A₂)])
    (hr : 0 < r) (hcrit : Real.sqrt (((A₁ + A₂) * (B₁ + B₂)) / (A₁ * A₂ * B₁ * B₂)) < r) :
    Nonempty (Fin 2 ↪ ↥(periodicData r α β T))

/-- For the time-`T` dynamics of the planar equations `x' = -r α f(y)`, `y' = r β g(x)`,
a horseshoe on `L` symbols in `Q` means `L ≥ 2` nonempty pairwise disjoint compact subsets
of `Q` realize every bi-infinite symbol sequence at times `kT`, `k ∈ ℤ`. For each positive
integer `n`, an `n`-periodic code has a realizing `nT`-periodic trajectory.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Definition 1.1 and (3.3). -/
def HasSymbolicDynamics (r T : ℝ) (α β f g : ℝ → ℝ) (L : ℕ) (Q : Set (ℝ × ℝ)) : Prop :=
  2 ≤ L ∧ ∃ H : Fin L → Set (ℝ × ℝ), (∀ i, (H i).Nonempty ∧ IsCompact (H i) ∧ H i ⊆ Q) ∧
    (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧ ∀ s : ℤ → Fin L,
    let realizes := fun z : ℝ → ℝ × ℝ => IsPlanarSolution r α β f g z ∧
      ∀ k : ℤ, z (k * T) ∈ H (s k)
    (∃ z, realizes z) ∧ ∀ n : ℕ, 0 < n → Function.Periodic s (n : ℤ) →
      ∃ z, realizes z ∧ Function.Periodic z (n * T)

/-- Let `0 < T₀ < T`, `L ≥ 2`; let `f,g` be `C¹`, vanish at zero, have positive derivatives
there and satisfy `s f(s), s g(s) > 0` for `s ≠ 0`, with `f` bounded on `(-∞,0]`.
The continuous nonnegative `T`-periodic prey weight `α` vanishes on `[T₀,T]`. On `[0,T₀]`
the continuous nonnegative predator profile `b` overlaps `α` at a point of strict product
positivity. There is a threshold `R` such that for `r > R` there is a bound `K` uniform
over continuous nonnegative `T`-periodic extensions `β` of that first profile. If
`∫_[T₀,T] β > K`, the time-`T` dynamics has a horseshoe on `L` symbols on a compact subset
of the closed first quadrant in the planar coordinates.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 3.1,
conditions (c1), (c2), and the choice of the threshold in (3.19). -/
theorem_wanted chaotic_time_map {T T₀ : ℝ} {f g α b : ℝ → ℝ} {L : ℕ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hL : 2 ≤ L)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hdf : 0 < deriv f 0) (hdg : 0 < deriv g 0)
    (hsgn : ∀ s : ℝ, s ≠ 0 → 0 < s * f s ∧ 0 < s * g s)
    (hbdd : ∃ M : ℝ, ∀ s ≤ 0, |f s| ≤ M)
    (hα : Continuous α) (hper : Function.Periodic α T) (hα₀ : ∀ t, 0 ≤ α t)
    (hstop : EqOn α 0 (Icc T₀ T)) (hb : ContinuousOn b (Icc 0 T₀))
    (hb₀ : ∀ t ∈ Icc 0 T₀, 0 ≤ b t) (hov : ∃ t ∈ Icc 0 T₀, 0 < α t * b t) :
    ∃ R ≥ (0 : ℝ), ∀ r > R, ∃ K ≥ (0 : ℝ), ∀ β : ℝ → ℝ,
      Continuous β → Function.Periodic β T → (∀ t, 0 ≤ β t) → EqOn β b (Icc 0 T₀) →
      K < (∫ t in T₀..T, β t) → ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧
        Q ⊆ Ici 0 ×ˢ Ici 0 ∧ HasSymbolicDynamics r T α β f g L Q

end DegeneratePeriodicVolterra
