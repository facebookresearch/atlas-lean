/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import MathlibExt.Combinatorics.RotationMap

/-!
# Spectral and edge expansion of a regular multigraph

A rotation map specifies the endpoint and reverse label of every dart. The normalized walk
averages neighboring values over labels. It is self-adjoint for the uniform vertex measure
and preserves the mean in positive degree. Its least mean-square contraction bound on
mean-zero functions is `walkLambda`; it bounds the signed parameter `lambdaTwo` on both sides.

The edge expansion `cheegerConstant` is the minimum number of outgoing darts per vertex over
nonempty cuts of size at most half the vertex set. Parallel darts count separately; loops
never cross a cut. No inequality between the cut and spectral parameters is asserted here.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1 and Sections 2.4 and 5.2.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RotationMap

open Matrix
open scoped BigOperators

variable {V L : Type*}

/-- The normalized walk sends `f` at `v` to the average of `f` at the endpoints of all darts from
`v`, counting one dart per label.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
noncomputable def normalizedWalk [Fintype L] (G : RotationMap V L)
    (f : V → ℝ) (v : V) : ℝ :=
  (Fintype.card L : ℝ)⁻¹ * ∑ i : L, f (G.rot (v, i)).1

/-- The normalized walk is adjacency-matrix multiplication scaled by the inverse degree.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem normalizedWalk_eq_mulVec [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) (f : V → ℝ) (v : V) :
    G.normalizedWalk f v = (Fintype.card L : ℝ)⁻¹ * (G.adjMatrix *ᵥ f) v := by
  rw [G.adjMatrix_mulVec_apply]
  rfl

/-- In positive degree the normalized walk fixes every constant function.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem normalizedWalk_const [Fintype L] [Nonempty L] (G : RotationMap V L)
    (a : ℝ) : G.normalizedWalk (fun _ => a) = fun _ => a := by
  funext v
  have h : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [normalizedWalk, Finset.sum_const, nsmul_eq_mul, h]

/-- The uniform expectation of `(W f) g` equals that of `f (W g)`: the normalized walk is
self-adjoint for the uniform vertex measure.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem normalizedWalk_selfAdjoint [Fintype V] [Fintype L] (G : RotationMap V L)
    (f g : V → ℝ) : (𝔼 v, G.normalizedWalk f v * g v) =
      (𝔼 v, f v * G.normalizedWalk g v) := by
  classical
  have hs (v w : V) : G.adjMatrix v w = G.adjMatrix w v :=
    congrArg (fun M : Matrix V V ℝ => M w v) G.adjMatrix_transpose
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  apply congrArg (fun t : ℝ => (Fintype.card V : ℝ)⁻¹ * t)
  calc
    _ = ∑ v : V, ∑ w : V, (Fintype.card L : ℝ)⁻¹ *
          (G.adjMatrix v w * f w * g v) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [G.normalizedWalk_eq_mulVec]
      change ((Fintype.card L : ℝ)⁻¹ * (∑ w : V, G.adjMatrix v w * f w)) * g v = _
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ w : V, ∑ v : V, (Fintype.card L : ℝ)⁻¹ *
          (G.adjMatrix v w * f w * g v) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [G.normalizedWalk_eq_mulVec]
      change _ = f w * ((Fintype.card L : ℝ)⁻¹ * ∑ v : V, G.adjMatrix w v * g v)
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hs v w]
      ring

/-- In positive degree one step of the normalized walk preserves the uniform vertex mean.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem expect_normalizedWalk [Fintype V] [Fintype L] [Nonempty L]
    (G : RotationMap V L) (f : V → ℝ) : (𝔼 v, G.normalizedWalk f v) =
      (𝔼 v, f v) := by
  have h := G.normalizedWalk_selfAdjoint f (fun _ => 1)
  rw [G.normalizedWalk_const] at h
  simpa only [mul_one] using h

/-- A nonnegative `c` bounds the walk if the mean square of `W f` is at most `c²` times the mean
square of `f` for every function of uniform mean zero.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
def IsWalkBound [Fintype V] [Fintype L] (G : RotationMap V L) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : V → ℝ, (𝔼 v, f v) = 0 →
    (𝔼 v, (G.normalizedWalk f v) ^ 2) ≤ c ^ 2 * (𝔼 v, f v ^ 2)

/-- The absolute spectral expansion is the infimum of the nonnegative `c` such that `𝔼 v, (W f v)² ≤
c² · 𝔼 v, (f v)²` for every mean-zero `f`. In positive degree this is the least such `c`.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 2.4. -/
noncomputable def walkLambda [Fintype V] [Fintype L] (G : RotationMap V L) : ℝ :=
  sInf {c : ℝ | G.IsWalkBound c}

/-- The signed Rayleigh quotient of `f` is the expectation of `f · W f` divided by the expectation
of `f²`. The quotient is zero at the zero function.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 5.2.3. -/
noncomputable def walkRayleigh [Fintype V] [Fintype L] (G : RotationMap V L)
    (f : V → ℝ) : ℝ := (𝔼 v, f v * G.normalizedWalk f v) / (𝔼 v, f v ^ 2)

/-- The signed second spectral parameter is the supremum of the Rayleigh quotients of nonzero
mean-zero functions. Its value here is zero on at most one vertex.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 5.2.3. -/
noncomputable def lambdaTwo [Fintype V] [Fintype L] (G : RotationMap V L) : ℝ :=
  if Fintype.card V ≤ 1 then 0 else
    sSup {r : ℝ | ∃ f : V → ℝ, (𝔼 v, f v) = 0 ∧ f ≠ 0 ∧ r = G.walkRayleigh f}

/-- The signed second spectral parameter is zero by convention on at most one vertex.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 5.2.3. -/
theorem lambdaTwo_of_card_le_one [Fintype V] [Fintype L] (G : RotationMap V L)
    (h : Fintype.card V ≤ 1) : G.lambdaTwo = 0 := by
  simp [lambdaTwo, h]

/-- Every nonnegative mean-square contraction bound on the mean-zero functions is at least the
absolute spectral expansion.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 2.4. -/
theorem walkLambda_le_of_bound [Fintype V] [Fintype L] (G : RotationMap V L)
    {c : ℝ} (hc : G.IsWalkBound c) : G.walkLambda ≤ c := by
  exact csInf_le ⟨0, fun _ hx => hx.1⟩ hc

/-- The number of darts starting in `S` and ending outside `S`. Parallel darts are counted with
multiplicity and loops contribute nothing.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
def crossingDarts [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L)
    (S : Finset V) : ℕ :=
  (Finset.univ.filter fun p : V × L => p.1 ∈ S ∧ (G.rot p).1 ∉ S).card

/-- The edge expansion of `S` is its number of outgoing darts divided by its number of vertices.
Division gives zero for the empty set.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
noncomputable def cutExpansion [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L)
    (S : Finset V) : ℝ := (G.crossingDarts S : ℝ) / (S.card : ℝ)

/-- The admissible cuts are exactly the nonempty vertex sets containing at most half the vertices.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
def smallCuts (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V => S.Nonempty ∧ 2 * S.card ≤ Fintype.card V

/-- A set belongs to the admissible cuts precisely when it is nonempty and twice its size is at most
the number of vertices.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
theorem mem_smallCuts [Fintype V] [DecidableEq V] (S : Finset V) :
    S ∈ smallCuts V ↔ S.Nonempty ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  simp [smallCuts]

/-- The edge expansion `h(G)` is the minimum of `cutExpansion` over nonempty sets containing at most
half the vertices, with value zero when no such set exists.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
noncomputable def cheegerConstant [Fintype V] [DecidableEq V] [Fintype L]
    (G : RotationMap V L) : ℝ :=
  if h : (smallCuts V).Nonempty then (smallCuts V).inf' h G.cutExpansion else 0

/-- An admissible cut exists if and only if there are at least two vertices.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
theorem smallCuts_nonempty_iff [Fintype V] [DecidableEq V] :
    (smallCuts V).Nonempty ↔ 1 < Fintype.card V := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hn, hc⟩ := (mem_smallCuts S).mp hS
    have hp := Finset.card_pos.mpr hn
    omega
  · intro hc
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    refine ⟨{v}, (mem_smallCuts _).mpr ⟨by simp, ?_⟩⟩
    simpa using (show 2 ≤ Fintype.card V by omega)

/-- The edge expansion is zero by convention when there is at most one vertex.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
theorem cheegerConstant_of_card_le_one [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L)
    (h : Fintype.card V ≤ 1) : G.cheegerConstant = 0 := by
  have hn : ¬ (smallCuts V).Nonempty := fun hs => (not_lt_of_ge h) (smallCuts_nonempty_iff.mp hs)
  simp [cheegerConstant, hn]

/-- If there is an admissible cut, the edge expansion is the minimum of the expansion ratios of all
admissible cuts.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Definition 2.1. -/
theorem cheegerConstant_eq_min [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L)
    (h : (smallCuts V).Nonempty) : G.cheegerConstant = (smallCuts V).inf' h G.cutExpansion := by
  classical
  simp [cheegerConstant, h]

open MathlibExt.Combinatorics.SpectralExpander

private theorem normalized_bound_iff {n d c a b : ℝ} (hn : 0 < n) (hd : 0 < d) :
    n⁻¹ * (d⁻¹ ^ 2 * a) ≤ c ^ 2 * (n⁻¹ * b) ↔ a ≤ (d * c) ^ 2 * b := by
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ n * d ^ 2 by positivity)
    convert h' using 1 <;> field_simp [hn.ne', hd.ne']
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ n⁻¹ * d⁻¹ ^ 2 by positivity)
    convert h' using 1 <;> field_simp [hn.ne', hd.ne']

/-- In positive degree the normalized mean-square contraction bound is equivalent to the
adjacency-matrix spectral bound with the same normalized parameter.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem isWalkBound_iff_isNDLambdaGraph [Fintype V] [Fintype L] [Nonempty L]
    [DecidableEq V] (G : RotationMap V L) (c : ℝ) :
    G.IsWalkBound c ↔ G.IsNDLambdaGraph c := by
  classical
  rcases isEmpty_or_nonempty V with h | h
  · let : IsEmpty V := h
    simp [IsWalkBound, IsNDLambdaGraph, IsSpectralBound, dotProduct]
  · let : Nonempty V := h
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
    have hm (f : V → ℝ) : (𝔼 v, f v) = 0 ↔ ∑ v, f v = 0 := by
      simp [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, hn.ne']
    have hw (f : V → ℝ) : (𝔼 v, (G.normalizedWalk f v) ^ 2) =
        (Fintype.card V : ℝ)⁻¹ * ((Fintype.card L : ℝ)⁻¹ ^ 2 *
          ((G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f))) := by
      simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, dotProduct]
      apply congrArg (fun t : ℝ => (Fintype.card V : ℝ)⁻¹ * t)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [G.normalizedWalk_eq_mulVec]
      ring
    have hb (f : V → ℝ) : (𝔼 v, (G.normalizedWalk f v) ^ 2) ≤
        c ^ 2 * (𝔼 v, f v ^ 2) ↔ ((G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f)) ≤
        ((Fintype.card L : ℝ) * c) ^ 2 * (f ⬝ᵥ f) := by
      rw [hw]
      simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, pow_two, dotProduct] using
        (normalized_bound_iff (c := c) (a := (G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f))
          (b := f ⬝ᵥ f) hn hd)
    constructor
    · rintro ⟨hc, hf⟩
      exact ⟨hc, fun f hzero => (hb f).mp (hf f ((hm f).mpr hzero))⟩
    · rintro ⟨hc, hf⟩
      exact ⟨hc, fun f hzero => (hb f).mpr (hf f ((hm f).mp hzero))⟩

/-- In positive degree the normalized walk does not increase the mean square of a mean-zero
function.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, Ann. of Math. 155 (2002), Sections 2.2–2.3. -/
theorem isWalkBound_one [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    G.IsWalkBound 1 := by
  classical
  exact (G.isWalkBound_iff_isNDLambdaGraph 1).mpr G.isNDLambdaGraph_one

/-- In positive degree the absolute spectral expansion belongs to the closed unit interval.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 2.4. -/
theorem walkLambda_mem_unitInterval [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    G.walkLambda ∈ Set.Icc 0 1 := by
  exact ⟨le_csInf ⟨1, G.isWalkBound_one⟩ (fun _ h => h.1),
    G.walkLambda_le_of_bound G.isWalkBound_one⟩

/-- In positive degree the infimum defining `walkLambda` is attained: it is the least valid
contraction bound, not just a lower bound.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 2.4. -/
theorem walkLambda_isLeast [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    IsLeast {c : ℝ | G.IsWalkBound c} G.walkLambda := by
  have he : {c : ℝ | G.IsWalkBound c} = Set.Ici 0 ∩
      ⋂ (f : V → ℝ) (_ : (𝔼 v, f v) = 0), {c : ℝ |
        (𝔼 v, (G.normalizedWalk f v) ^ 2) ≤ c ^ 2 * (𝔼 v, f v ^ 2)} := by
    ext c
    simp [IsWalkBound]
  have hclosed : IsClosed {c : ℝ | G.IsWalkBound c} := by
    rw [he]
    apply isClosed_Ici.inter
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hne : ({c : ℝ | G.IsWalkBound c} : Set ℝ).Nonempty := ⟨1, G.isWalkBound_one⟩
  have hbd : BddBelow {c : ℝ | G.IsWalkBound c} := ⟨0, fun _ hx => hx.1⟩
  constructor
  · unfold walkLambda
    apply hclosed.csInf_mem <;> assumption
  · exact fun _ hc => G.walkLambda_le_of_bound hc

end MathlibExt.Combinatorics.RotationMap

namespace MathlibExt.Combinatorics.RotationMap
open scoped BigOperators
variable {V L : Type*}

private theorem expect_sq_nonneg [Fintype V] (f : V → ℝ) :
    0 ≤ (𝔼 v, f v ^ 2) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => sq_nonneg (f v))

private theorem expect_sub_mul_sq [Fintype V] (f g : V → ℝ) (t : ℝ) :
    (𝔼 v, (g v - t * f v) ^ 2) =
      (𝔼 v, g v ^ 2) - (2 * t) * (𝔼 v, f v * g v) + t ^ 2 * (𝔼 v, f v ^ 2) := by
  have he : (∑ v : V, (g v - t * f v) * (g v - t * f v)) =
      (∑ v : V, g v * g v) - (2 * t) * (∑ v : V, f v * g v) + t ^ 2 * (∑ v : V, f v * f v) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, pow_two, he]
  ring

/-- Every normalized Rayleigh quotient of a mean-zero function lies between `-c` and `c` for any
valid contraction bound `c`.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 5.2.3. -/
theorem walkRayleigh_bounds_of_isWalkBound [Fintype V] [Fintype L] (G : RotationMap V L)
    {c : ℝ} (hc : G.IsWalkBound c) (f : V → ℝ) (hm : (𝔼 v, f v) = 0) :
    -c ≤ G.walkRayleigh f ∧ G.walkRayleigh f ≤ c := by
  let r := G.walkRayleigh f
  let g := G.normalizedWalk f
  have hb : (𝔼 v, g v ^ 2) ≤ c ^ 2 * (𝔼 v, f v ^ 2) := hc.2 f hm
  by_cases h0 : (𝔼 v, f v ^ 2) = 0
  · simpa [walkRayleigh, h0] using (show -c ≤ (0 : ℝ) ∧ 0 ≤ c from ⟨neg_nonpos.mpr hc.1, hc.1⟩)
  have ha : 0 < (𝔼 v, f v ^ 2) := lt_of_le_of_ne (expect_sq_nonneg f) (Ne.symm h0)
  have he : (𝔼 v, f v * g v) = r * (𝔼 v, f v ^ 2) := (div_mul_cancel₀ _ h0).symm
  have hq := expect_sq_nonneg (fun v => g v - r * f v)
  rw [expect_sub_mul_sq f g r, he] at hq
  have hrsq : r ^ 2 ≤ c ^ 2 := by
    by_contra! hh
    have h' := mul_lt_mul_of_pos_right hh ha
    nlinarith only [hq, hb, h']
  have hrabs : |r| ≤ |c| := (sq_le_sq).mp hrsq
  rw [abs_of_nonneg hc.1] at hrabs
  exact abs_le.mp hrabs

/-- In positive degree the signed second spectral parameter lies between `-walkLambda` and
`walkLambda`.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull.
Amer. Math. Soc. 43 (2006), Section 5.2.3. -/
theorem lambdaTwo_bounds [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    -G.walkLambda ≤ G.lambdaTwo ∧ G.lambdaTwo ≤ G.walkLambda := by
  have hc : G.IsWalkBound G.walkLambda := G.walkLambda_isLeast.1
  unfold lambdaTwo
  split_ifs
  · exact ⟨neg_nonpos.mpr hc.1, hc.1⟩
  · let A := {r : ℝ | ∃ f : V → ℝ, (𝔼 v, f v) = 0 ∧ f ≠ 0 ∧ r = G.walkRayleigh f}
    change -G.walkLambda ≤ sSup A ∧ sSup A ≤ G.walkLambda
    have hbounds (r : ℝ) (hr : r ∈ A) : -G.walkLambda ≤ r ∧ r ≤ G.walkLambda := by
      obtain ⟨f, hm, _, rfl⟩ := hr
      exact G.walkRayleigh_bounds_of_isWalkBound hc f hm
    by_cases hA : A.Nonempty
    · obtain ⟨r, hr⟩ := hA
      have hb : BddAbove A := ⟨_, fun x hx => (hbounds x hx).2⟩
      exact ⟨(hbounds r hr).1.trans (le_csSup hb hr),
        csSup_le ⟨r, hr⟩ (fun x hx => (hbounds x hx).2)⟩
    · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      rw [he, Real.sSup_empty]
      exact ⟨neg_nonpos.mpr hc.1, hc.1⟩

end MathlibExt.Combinatorics.RotationMap
