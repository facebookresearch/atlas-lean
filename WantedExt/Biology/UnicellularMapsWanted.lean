/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.List.FinRange

/-!
# Generating function of unicellular maps of genus `g`

The rooted count `ε_g(n)`, the trisection coefficients `a^(g)_t` and `κ^(g)_t`,
and the closed form of `C_g(z) = ∑_n ε_g(n) z^n`.
-/

@[expose] public section

namespace WantedExt.Biology.UnicellularMapsWanted

/-- The facial cycle on the `2 * n` half-edges, read in order from the root:
`0 → 1 → ⋯ → 2n-1 → 0`. A rooted unicellular map with `n` edges is determined
by the pairing of these half-edges into edges. -/
def facialCycle (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  (List.finRange (2 * n)).formPerm

/-- The vertex permutation: the facial cycle composed with the edge pairing.
Its cycles are the vertices of the map. -/
def vertexPerm (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) :=
  facialCycle n * τ

/-- A pairing of half-edges into edges: a fixed-point-free involution. -/
def isPairing (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) : Prop :=
  τ ^ 2 = 1 ∧ ∀ i, τ i ≠ i

instance decidableIsPairing (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) :
    Decidable (isPairing n τ) := by
  unfold isPairing
  infer_instance

/-- The number of vertices: the cycles of `vertexPerm n τ`, counted by their
least half-edge. Every orbit of a permutation of `Fin (2 * n)` meets
`{φ^k i : k < 2 * n}`, so `i` is counted exactly when it is the least element
of its orbit, and each vertex is counted once. -/
def vertexCount (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter (fun i : Fin (2 * n) =>
    ∀ j : Fin (2 * n),
      (∃ k : Fin (2 * n), ((vertexPerm n τ) ^ k.val) i = j) → i.val ≤ j.val)).card

/-- `ε_g(n)`: the number of rooted unicellular maps of genus `g` with `n` edges.
A pairing `τ` of the facially ordered half-edges counts when its vertex number
is `n + 1 - 2 * g` (Euler characteristic `V - n + 1 = 2 - 2 * g` with one face).
There are no maps with `0` edges, since a rooted map needs a root half-edge. -/
def rootedUnicellularCount (g n : ℕ) : ℕ :=
  if n = 0 then 0
  else (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * n)) =>
    isPairing n τ ∧ vertexCount n τ = n + 1 - 2 * g)).card

/-- Validity of glue-path data for `a^(g)_t`: `r ≥ 1`, a strictly increasing
genus sequence `0 = g_0 < ⋯ < g_r = g`, and `1 = t_1 ≤ ⋯ ≤ t_r = r - t` with
consecutive increments at most `1` (hence in `{0, 1}`). Index `j : Fin r` is
the source's `t_{j+1}`; the unconstrained `t_0` of the corrected convention
needs no representation. Bounds are harmless: a valid genus sequence lands in
`0..g` and valid `t` values land in `1..r - t ⊆ 0..g`. -/
def glueDataValid (g t r : ℕ) (gseq : Fin (r + 1) → Fin (g + 1))
    (tseq : Fin r → Fin (g + 1)) : Prop :=
  1 ≤ r ∧
  (gseq 0).val = 0 ∧
  (gseq (Fin.last r)).val = g ∧
  (∀ i j : Fin (r + 1), i.val < j.val → (gseq i).val < (gseq j).val) ∧
  (∀ j : Fin r, j.val = 0 → (tseq j).val = 1) ∧
  (∀ j : Fin r, j.val + 1 = r → (tseq j).val = r - t) ∧
  (∀ j k : Fin r, j.val + 1 = k.val → (tseq j).val ≤ (tseq k).val) ∧
  (∀ j k : Fin r, j.val + 1 = k.val → (tseq k).val ≤ (tseq j).val + 1)

instance decidableGlueDataValid (g t r : ℕ) (gseq : Fin (r + 1) → Fin (g + 1))
    (tseq : Fin r → Fin (g + 1)) : Decidable (glueDataValid g t r gseq tseq) := by
  unfold glueDataValid
  infer_instance

/-- One gluing factor of `a^(g)_t`, at source index `i = j + 1`:
`(2 * g_i)⁻¹ * C(2g + t - (2 * g_{i-1} + (i - 1)) + t_i, 2 * (g_i - g_{i-1}) + 1)`.
The binomial top is evaluated in `ℤ` (it is nonnegative on valid data) and
truncated with `Int.toNat`; the bottom uses exact `ℕ` subtraction since
`g_i > g_{i-1}` on valid data. -/
def glueFactor (g t r : ℕ) (gseq : Fin (r + 1) → Fin (g + 1))
    (tseq : Fin r → Fin (g + 1)) (j : Fin r) : ℚ :=
  let gPrev := (gseq (Fin.castSucc j)).val
  let gCurr := (gseq j.succ).val
  let tj := (tseq j).val
  let top := Int.toNat (((2 * g + t + tj : ℕ) : ℤ) - ((2 * gPrev + j.val : ℕ) : ℤ))
  (2 * (gCurr : ℚ))⁻¹ * (Nat.choose top (2 * (gCurr - gPrev) + 1) : ℚ)

/-- `a^(g)_t`: the rational trisection coefficient, summed over all `r ≥ 1`,
genus sequences and `t` sequences as in `glueDataValid`. The outer range
`0..g` covers every valid `r`, since a strictly increasing sequence from `0`
to `g` has at most `g` steps. -/
def coeffA (g t : ℕ) : ℚ :=
  Finset.sum (Finset.range (g + 1)) (fun r =>
    Finset.sum Finset.univ (fun gseq : Fin (r + 1) → Fin (g + 1) =>
      Finset.sum Finset.univ (fun tseq : Fin r → Fin (g + 1) =>
        if glueDataValid g t r gseq tseq then
          Finset.prod Finset.univ (fun j : Fin r => glueFactor g t r gseq tseq j)
        else 0)))

/-- `κ^(g)_t = a^(g)_t * Cat(2g + t)`. -/
def kappa (g t : ℕ) : ℚ :=
  coeffA g t * (catalan (2 * g + t) : ℚ)

/-- `(1 - 4z)⁻¹` as a formal power series, with coefficients `4 ^ n`. -/
def oneSubFourXInv : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (4 : ℚ) ^ n)

/-- `(1 - 4z)⁻¹ᐟ²` as a formal power series, with coefficients `C(2n, n)`. -/
def oneSubFourXSqrtInv : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((Nat.choose (2 * n) n : ℕ) : ℚ))

/-- `C_g(z) = ∑_n ε_g(n) z^n`: the generating function of rooted unicellular
maps of genus `g` by edge number. -/
def genusGF (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((rootedUnicellularCount g n : ℕ) : ℚ))

/-- **Generating function of unicellular maps of genus `g` (Huang–Reidys,
after Chapuy).** For `g ≥ 1`, with `κ^(g)_t = a^(g)_t * Cat(2g + t)`,
`C_g(z) = ∑_{t=0}^{g-1} κ^(g)_t z^{2g+t} (1-4z)^{-(2g+t)-1/2}`, where the
half-integer power is `oneSubFourXInv ^ (2 * g + t) * oneSubFourXSqrtInv`.
The `t` sequences use the corrected convention `1 = t_1 ≤ ⋯ ≤ t_r = r - t`
(with increments in `{0, 1}`), which reproduces every entry of the source's
Table 2 for `g ≤ 5` (e.g. `κ^(1)_0 = 1`, `κ^(2)_0 = 21`, `κ^(2)_1 = 105`);
the printed `0 = t_0 = t_1` would give `a^(1)_0 = 0`.

Source: F. W. D. Huang and C. M. Reidys, "Shapes of topological RNA
structures", arXiv:1403.2908 (2014), Section "Unicellular maps of genus `g`":
Theorem 2 with equations (3.5)–(3.6) and Table 2 of `κ^(g)_t`,
https://doi.org/10.48550/arXiv.1403.2908. -/
public theorem_wanted unicellular_genus_gf (g : ℕ) (hg : 1 ≤ g) :
  genusGF g = Finset.sum (Finset.range g) (fun t =>
    PowerSeries.C (kappa g t) * ((PowerSeries.X : PowerSeries ℚ) ^ (2 * g + t) *
      (oneSubFourXInv ^ (2 * g + t) * oneSubFourXSqrtInv)))

end WantedExt.Biology.UnicellularMapsWanted
