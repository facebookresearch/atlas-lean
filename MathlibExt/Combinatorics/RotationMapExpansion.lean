/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap

/-!
# Spectral and edge expansion of a regular multigraph

The rotation map counts darts with multiplicity, including loops and parallel edges.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RotationMap

open Matrix
open scoped BigOperators

variable {V L : Type*}

/-- One step of the normalized walk, counting a dart for each label. -/
noncomputable def normalizedWalk [Fintype L] (G : RotationMap V L)
    (f : V → ℝ) (v : V) : ℝ :=
  (Fintype.card L : ℝ)⁻¹ * ∑ i : L, f (G.rot (v, i)).1

/-- Inner product for the uniform measure on vertices. -/
noncomputable def uniformInner [Fintype V] (f g : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v : V, f v * g v

/-- Mean with respect to the uniform measure on vertices. -/
noncomputable def uniformMean [Fintype V] (f : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v : V, f v

theorem normalizedWalk_eq_mulVec [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) (f : V → ℝ) (v : V) :
    G.normalizedWalk f v = (Fintype.card L : ℝ)⁻¹ * (G.adjMatrix *ᵥ f) v := by
  rw [G.adjMatrix_mulVec_apply]
  rfl

theorem normalizedWalk_const [Fintype L] [Nonempty L] (G : RotationMap V L)
    (a : ℝ) : G.normalizedWalk (fun _ => a) = fun _ => a := by
  funext v
  have h : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [normalizedWalk, Finset.sum_const, nsmul_eq_mul, h]

theorem normalizedWalk_selfAdjoint [Fintype V] [Fintype L] (G : RotationMap V L)
    (f g : V → ℝ) : uniformInner (G.normalizedWalk f) g =
      uniformInner f (G.normalizedWalk g) := by
  classical
  have hs (v w : V) : G.adjMatrix v w = G.adjMatrix w v :=
    congrArg (fun M : Matrix V V ℝ => M w v) G.adjMatrix_transpose
  unfold uniformInner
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

theorem uniformMean_normalizedWalk [Fintype V] [Fintype L] [Nonempty L]
    (G : RotationMap V L) (f : V → ℝ) : uniformMean (G.normalizedWalk f) =
      uniformMean f := by
  have h := G.normalizedWalk_selfAdjoint f (fun _ => 1)
  rw [G.normalizedWalk_const] at h
  simpa [uniformMean, uniformInner] using h

/-- The nonnegative mean-square contraction bounds on the mean-zero subspace. -/
def IsWalkBound [Fintype V] [Fintype L] (G : RotationMap V L) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : V → ℝ, uniformMean f = 0 →
    uniformInner (G.normalizedWalk f) (G.normalizedWalk f) ≤ c ^ 2 * uniformInner f f

/-- Absolute spectral expansion parameter of the normalized walk. -/
noncomputable def walkLambda [Fintype V] [Fintype L] (G : RotationMap V L) : ℝ :=
  sInf {c : ℝ | G.IsWalkBound c}

/-- The signed Rayleigh quotient. Only nonzero vectors enter its variational use. -/
noncomputable def walkRayleigh [Fintype V] [Fintype L] (G : RotationMap V L)
    (f : V → ℝ) : ℝ := uniformInner f (G.normalizedWalk f) / uniformInner f f

/-- The top signed Rayleigh quotient on the mean-zero subspace, or zero when
there is at most one vertex. -/
noncomputable def lambdaTwo [Fintype V] [Fintype L] (G : RotationMap V L) : ℝ :=
  if Fintype.card V ≤ 1 then 0 else
    sSup {r : ℝ | ∃ f : V → ℝ, uniformMean f = 0 ∧ f ≠ 0 ∧ r = G.walkRayleigh f}

theorem lambdaTwo_of_card_le_one [Fintype V] [Fintype L] (G : RotationMap V L)
    (h : Fintype.card V ≤ 1) : G.lambdaTwo = 0 := by
  simp [lambdaTwo, h]

theorem walkLambda_le_of_bound [Fintype V] [Fintype L] (G : RotationMap V L)
    {c : ℝ} (hc : G.IsWalkBound c) : G.walkLambda ≤ c := by
  exact csInf_le ⟨0, fun _ hx => hx.1⟩ hc

/-- Number of darts whose initial vertex lies in `S` and whose endpoint does not. -/
noncomputable def crossingDarts [Fintype V] [Fintype L] (G : RotationMap V L)
    (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × L => p.1 ∈ S ∧ (G.rot p).1 ∉ S).card

/-- Ratio of outgoing darts to vertices of the cut. -/
noncomputable def cutExpansion [Fintype V] [Fintype L] (G : RotationMap V L)
    (S : Finset V) : ℝ := (G.crossingDarts S : ℝ) / (S.card : ℝ)

/-- Nonempty cuts with at most half of the vertices. -/
noncomputable def smallCuts (V : Type*) [Fintype V] : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V => S.Nonempty ∧ 2 * S.card ≤ Fintype.card V

theorem mem_smallCuts [Fintype V] (S : Finset V) :
    S ∈ smallCuts V ↔ S.Nonempty ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  simp [smallCuts]

/-- Minimum cut expansion; zero when there is no admissible cut. -/
noncomputable def cheegerConstant [Fintype V] [Fintype L] (G : RotationMap V L) : ℝ := by
  classical
  exact if h : (smallCuts V).Nonempty then (smallCuts V).inf' h G.cutExpansion else 0

theorem smallCuts_nonempty_iff [Fintype V] : (smallCuts V).Nonempty ↔ 1 < Fintype.card V := by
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

theorem cheegerConstant_of_card_le_one [Fintype V] [Fintype L] (G : RotationMap V L)
    (h : Fintype.card V ≤ 1) : G.cheegerConstant = 0 := by
  have hn : ¬ (smallCuts V).Nonempty := fun hs => (not_lt_of_ge h) (smallCuts_nonempty_iff.mp hs)
  simp [cheegerConstant, hn]

theorem cheegerConstant_eq_min [Fintype V] [Fintype L] (G : RotationMap V L)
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

theorem isWalkBound_iff_isNDLambdaGraph [Fintype V] [Fintype L] [Nonempty L]
    [DecidableEq V] (G : RotationMap V L) (c : ℝ) :
    G.IsWalkBound c ↔ G.IsNDLambdaGraph c := by
  classical
  rcases isEmpty_or_nonempty V with h | h
  · let : IsEmpty V := h
    simp [IsWalkBound, IsNDLambdaGraph, IsSpectralBound, uniformMean, uniformInner, dotProduct]
  · let : Nonempty V := h
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
    have hm (f : V → ℝ) : uniformMean f = 0 ↔ ∑ v, f v = 0 := by
      simp [uniformMean, hn.ne']
    have hw (f : V → ℝ) : uniformInner (G.normalizedWalk f) (G.normalizedWalk f) =
        (Fintype.card V : ℝ)⁻¹ * ((Fintype.card L : ℝ)⁻¹ ^ 2 *
          ((G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f))) := by
      unfold uniformInner dotProduct
      apply congrArg (fun t : ℝ => (Fintype.card V : ℝ)⁻¹ * t)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [G.normalizedWalk_eq_mulVec]
      ring
    have hb (f : V → ℝ) : uniformInner (G.normalizedWalk f) (G.normalizedWalk f) ≤
        c ^ 2 * uniformInner f f ↔ ((G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f)) ≤
        ((Fintype.card L : ℝ) * c) ^ 2 * (f ⬝ᵥ f) := by
      rw [hw]
      exact normalized_bound_iff hn hd
    constructor
    · rintro ⟨hc, hf⟩
      exact ⟨hc, fun f hzero => (hb f).mp (hf f ((hm f).mpr hzero))⟩
    · rintro ⟨hc, hf⟩
      exact ⟨hc, fun f hzero => (hb f).mpr (hf f ((hm f).mp hzero))⟩

theorem isWalkBound_one [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    G.IsWalkBound 1 := by
  classical
  exact (G.isWalkBound_iff_isNDLambdaGraph 1).mpr G.isNDLambdaGraph_one

theorem walkLambda_mem_unitInterval [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    0 ≤ G.walkLambda ∧ G.walkLambda ≤ 1 := by
  exact ⟨le_csInf ⟨1, G.isWalkBound_one⟩ (fun _ h => h.1),
    G.walkLambda_le_of_bound G.isWalkBound_one⟩

theorem walkLambda_isLeast [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    IsLeast {c : ℝ | G.IsWalkBound c} G.walkLambda := by
  have he : {c : ℝ | G.IsWalkBound c} = Set.Ici 0 ∩
      ⋂ (f : V → ℝ) (_ : uniformMean f = 0), {c : ℝ |
        uniformInner (G.normalizedWalk f) (G.normalizedWalk f) ≤ c ^ 2 * uniformInner f f} := by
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

private theorem uniformInner_self_nonneg [Fintype V] (f : V → ℝ) :
    0 ≤ uniformInner f f := by
  unfold uniformInner
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => mul_self_nonneg (f v))

private theorem uniformInner_sub_mul_sq [Fintype V] (f g : V → ℝ) (t : ℝ) :
    uniformInner (fun v => g v - t * f v) (fun v => g v - t * f v) =
      uniformInner g g - (2 * t) * uniformInner f g + t ^ 2 * uniformInner f f := by
  have he : (∑ v : V, (g v - t * f v) * (g v - t * f v)) =
      (∑ v : V, g v * g v) - (2 * t) * (∑ v : V, f v * g v) + t ^ 2 * (∑ v : V, f v * f v) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp only [uniformInner, he]
  ring

theorem walkRayleigh_bounds_of_isWalkBound [Fintype V] [Fintype L] (G : RotationMap V L)
    {c : ℝ} (hc : G.IsWalkBound c) (f : V → ℝ) (hm : uniformMean f = 0) :
    -c ≤ G.walkRayleigh f ∧ G.walkRayleigh f ≤ c := by
  let r := G.walkRayleigh f
  let g := G.normalizedWalk f
  have hb : uniformInner g g ≤ c ^ 2 * uniformInner f f := hc.2 f hm
  by_cases h0 : uniformInner f f = 0
  · simpa [walkRayleigh, h0] using (show -c ≤ (0 : ℝ) ∧ 0 ≤ c from ⟨neg_nonpos.mpr hc.1, hc.1⟩)
  have ha : 0 < uniformInner f f := lt_of_le_of_ne (uniformInner_self_nonneg f) (Ne.symm h0)
  have he : uniformInner f g = r * uniformInner f f := (div_mul_cancel₀ _ h0).symm
  have hq := uniformInner_self_nonneg (fun v => g v - r * f v)
  rw [uniformInner_sub_mul_sq f g r, he] at hq
  have hrsq : r ^ 2 ≤ c ^ 2 := by
    by_contra! hh
    have h' := mul_lt_mul_of_pos_right hh ha
    nlinarith only [hq, hb, h']
  have hrabs : |r| ≤ |c| := (sq_le_sq).mp hrsq
  rw [abs_of_nonneg hc.1] at hrabs
  exact abs_le.mp hrabs

theorem lambdaTwo_bounds [Fintype V] [Fintype L] [Nonempty L] (G : RotationMap V L) :
    -G.walkLambda ≤ G.lambdaTwo ∧ G.lambdaTwo ≤ G.walkLambda := by
  have hc : G.IsWalkBound G.walkLambda := G.walkLambda_isLeast.1
  unfold lambdaTwo
  split_ifs
  · exact ⟨neg_nonpos.mpr hc.1, hc.1⟩
  · let A := {r : ℝ | ∃ f : V → ℝ, uniformMean f = 0 ∧ f ≠ 0 ∧ r = G.walkRayleigh f}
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
