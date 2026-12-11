/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.NonlocalAdhesionBifurcation
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bifurcating branches for nonlocal cell adhesion

We use weighted real cosine coefficients as coordinates. This specifies the Sobolev topology,
not pointwise convergence of profiles. In the full reflection space two distinct admissible
frequencies can have the same threshold. The local uniqueness target makes the simple-mode
condition explicit. The global target uses the smaller dihedral fixed space.
-/

@[expose] public section

noncomputable section

namespace NonlocalAdhesion

open MeasureTheory Real Set

/-- Weighted cosine coordinates for real even periodic `H²` profiles: sequences `a` with
`∑ aⱼ² < ∞`, with the `ℓ²` norm; the unweighted coefficient at frequency `qⱼ` is
`aⱼ/(1+qⱼ²)`. Constant and positive-frequency modes are both included.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.7), §4.3 and §5.1; Fourier coordinates. -/
abbrev EvenCoordinates := lp (fun _ : ℕ => ℝ) 2

/-- For period `L > 0` and positive tile frequency `d`, reconstruct an even `L/d`-periodic
profile by the cosine series `∑ aⱼ cos(qⱼ x)/(1+qⱼ²)`, `qⱼ = 2πdj/L`. The formula is totalized
outside this parameter range. In these coordinates the sequence norm gives the `H²` topology.
Sources: Buttenschön and Hillen, arXiv:2001.00286, §4.3 and §5.1; Fourier coordinates. -/
def cosineProfile (L : ℝ) (d : ℕ) (a : EvenCoordinates) (x : ℝ) : ℝ :=
  ∑' j : ℕ, let q := 2 * π * d * j / L; a j / (1 + q ^ 2) * cos (q * x)

/-- In period `L` and symmetry class `d`, a coefficient pair `(α,a)` solves the steady problem
at mean `b`, response `h` and weight `ω` when its reconstructed profile is `C²` and the
fixed-mean steady residual vanishes.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1)–(4.2) and (5.2). -/
def IsSolution (L b : ℝ) (h ω : ℝ → ℝ) (d : ℕ) (z : ℝ × EvenCoordinates) : Prop :=
  let u := cosineProfile L d z.2
  ContDiff ℝ 2 u ∧ steadyResidual L b h ω z.1 u = 0

/-- For period `L`, mean `b`, response `h` and weight `ω` in cosine class `d`, a local curve
through strength `a` and constant density `b` is continuous for `|s| < δ`, `δ > 0`, consists of
solutions nontrivial for `s ≠ 0`, and contains every nearby nontrivial solution. Its profile
derivative at zero has physical amplitude `a` in the cosine mode of frequency `2πdj/L`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Theorem 4.13 and (4.16)–(4.17). -/
def LocalCurve (L b : ℝ) (h ω : ℝ → ℝ) (d j : ℕ) (a δ : ℝ)
    (γ : ℝ → ℝ × EvenCoordinates) : Prop :=
  let base : EvenCoordinates := lp.single 2 0 b
  let q := 2 * π * d * j / L
  0 < δ ∧ ContinuousOn γ (Ioo (-δ) δ) ∧ γ 0 = (a, base) ∧
    HasDerivAt (fun s => (γ s).2) (lp.single 2 j (a * (1 + q ^ 2))) 0 ∧
    (∀ s ∈ Ioo (-δ) δ, IsSolution L b h ω d (γ s) ∧ (s ≠ 0 → (γ s).2 ≠ base)) ∧
    ∃ ε > 0, ∀ z ∈ Metric.ball (a, base) ε, IsSolution L b h ω d z →
      z.2 ≠ base → z ∈ γ '' Ioo (-δ) δ

/-- For `L > 2`, `b > 0`, `n > 0`, let the response be `C²`, nonnegative on nonnegative inputs,
bounded there by `C(1+u)` for some `C ≥ 0`, with `h′(b) ≠ 0`. The one-sided kernel is nonnegative
on `(0,1)`, integrable and essentially bounded there, of integral `1/2`; infinitely many of its
periodic sine moments are positive, including `Mₙ`. Suppose no other positive index with nonzero
moment has the same critical strength. In the even `L`-periodic space a continuous local curve
through `(αₙ,b)` solves the classical steady equation with that mean, is nonconstant away from its
center, has profile tangent `αₙ cos(2πnx/L)` in `H²`, and exhausts the nearby nontrivial solutions.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7 and Theorem 4.13. The separation
hypothesis makes explicit the one-dimensional kernel needed for the simple-eigenvalue theorem. -/
theorem_wanted local_simple_mode_branch {L b : ℝ} {n : ℕ} (h ω : ℝ → ℝ)
    (hL : 2 < L) (hb : 0 < b) (hn : 0 < n) (hh : ContDiff ℝ 2 h)
    (hhpos : ∀ y, 0 ≤ y → 0 ≤ h y) (hg : ∃ C ≥ 0, ∀ y ≥ 0, h y ≤ C * (1 + y))
    (hd : deriv h b ≠ 0) (hω : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ ω r)
    (hi : IntegrableOn ω (Ioo 0 1)) (he : MemLp ω ⊤ (volume.restrict (Ioo 0 1)))
    (hm : (∫ r in (0 : ℝ)..1, ω r) = 1 / 2)
    (hinf : {j : ℕ | 0 < sineMoment ω (2 * π * j / L)}.Infinite)
    (hnM : 0 < sineMoment ω (2 * π * n / L))
    (hsep : ∀ j : ℕ, 0 < j → j ≠ n → sineMoment ω (2 * π * j / L) ≠ 0 →
      criticalStrength h ω L b j ≠ criticalStrength h ω L b n) :
    ∃ δ γ, LocalCurve L b h ω 1 n (criticalStrength h ω L b n) δ γ

/-- With `2n` equal tiles in `[0,L]`, the derivative of `u` vanishes simply at their left
boundaries and `sign · (−1)ʲ · u′ > 0` on the interior of tile `j`. The two spiky classes use
`sign = ±1`, for positive `L` and `n`; for `n = 0` the tile condition is empty.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Definitions 5.4 and 5.6. -/
def Spiky (L : ℝ) (n : ℕ) (sign : ℝ) (u : ℝ → ℝ) : Prop :=
  let z (j : ℕ) : ℝ := j * L / (2 * n)
  ∀ j < 2 * n, deriv u (z j) = 0 ∧ deriv (deriv u) (z j) ≠ 0 ∧
    ∀ x ∈ Ioo (z j) (z (j+1)), 0 < sign * (-1) ^ j * deriv u x

/-- Let `L > 2`, `b > 0`, `n > 0`, and let `Mₙ > 0` for the uniform weight `1/2`. For the
identity adhesion response, in the even `L/n`-periodic `H²` space, a closed connected set of
positive-strength, positive-density steady states of mean `b` contains the local branch through
`(αₙ,b)` tangent to `αₙ cos(2πnx/L)`. It splits into two closed connected sets meeting only at
that point. Off the point each has exactly the `2n` simple critical points at `jL/(2n)`, with
opposite alternating derivative signs on the two branches. Both project onto every strength at
least `αₙ`; above `αₙ` they therefore give distinct profiles with maxima half a tile period apart.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.16)–(4.17), Definition 5.6 and Theorem 5.20;
the uniform-kernel restriction is discussed in §5.5. -/
theorem_wanted global_spiky_branches {L b : ℝ} {n : ℕ} (hL : 2 < L) (hb : 0 < b) (hn : 0 < n)
    (hM : 0 < sineMoment (fun _ => 1 / 2) (2 * π * n / L)) :
    let ω : ℝ → ℝ := fun _ => 1 / 2
    let a := criticalStrength id ω L b n
    let origin : ℝ × EvenCoordinates := (a, lp.single 2 0 b)
    ∃ (δ : ℝ) (γ : ℝ → ℝ × EvenCoordinates) (P N : Set (ℝ × EvenCoordinates)),
      LocalCurve L b id ω n 1 a δ γ ∧ γ '' Ioo (-δ) δ ⊆ P ∪ N ∧
      IsClosed (P ∪ N) ∧ IsConnected (P ∪ N) ∧ IsClosed P ∧ IsConnected P ∧
      IsClosed N ∧ IsConnected N ∧ P ∩ N = {origin} ∧
      (∀ z ∈ P ∪ N, IsSolution L b id ω n z ∧ 0 < z.1 ∧ ∀ x, 0 < cosineProfile L n z.2 x) ∧
      (∀ z ∈ P \ {origin}, Spiky L n (-1) (cosineProfile L n z.2)) ∧
      (∀ z ∈ N \ {origin}, Spiky L n 1 (cosineProfile L n z.2)) ∧
      (∀ α ≥ a, (∃ u, (α, u) ∈ P) ∧ ∃ v, (α, v) ∈ N)

end NonlocalAdhesion
