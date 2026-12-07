/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Discrete Pompeiu property of parallelograms

This proof is copied from this repository's formalization of Gergely Kiss, Miklós Laczkovich and
Csaba Vincze's paper *The discrete Pompeiu problem on the plane* (arXiv:1612.00284v1, Theorem 5.1,
p. 11), in `FormalizedPapers/Geometry/KissLaczkovichVincze2016/DiscretePompeiu/Parallelogram.lean`.
The producer of the legacy formalization is unverified.
-/

namespace Complex

private noncomputable def planeEvaluation (f : ℂ → ℂ) : AddMonoidAlgebra ℂ ℂ →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) (fun z => f z.toAdd)

private lemma planeEvaluation_single (f : ℂ → ℂ) (z c : ℂ) :
    planeEvaluation f (AddMonoidAlgebra.single z c) = c * f z := by
  simp [planeEvaluation]

private def planeAnnihilator (f : ℂ → ℂ) : Ideal (AddMonoidAlgebra ℂ ℂ) where
  carrier := {p | ∀ q, planeEvaluation f (q * p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq r
    simp only [mul_add, map_add, hp r, hq r, add_zero]
  smul_mem' := by
    intro r p hp q
    change planeEvaluation f (q * (r * p)) = 0
    rw [← mul_assoc]
    exact hp (q * r)

private lemma planeAnnihilator_ne_top (f : ℂ → ℂ) (z : ℂ) (hz : f z ≠ 0) :
    planeAnnihilator f ≠ ⊤ := by
  intro h
  have hmem : (1 : AddMonoidAlgebra ℂ ℂ) ∈ planeAnnihilator f := by
    rw [h]
    exact Submodule.mem_top
  have hz' := hmem (AddMonoidAlgebra.single z 1)
  exact hz (by simpa [planeEvaluation_single] using hz')

private lemma parallelogram_mem_annihilator (a b : ℂ) (f : ℂ → ℂ)
    (hf : ∀ x u : ℂ, ‖u‖ = 1 →
      f x + f (x + a * u) + f (x + b * u) + f (x + (a + b) * u) = 0)
    (u : ℂ) (hu : ‖u‖ = 1) :
    (1 + AddMonoidAlgebra.single (a * u) 1) *
      (1 + AddMonoidAlgebra.single (b * u) 1) ∈ planeAnnihilator f := by
  intro q
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add q r hq hr => rw [add_mul, map_add, hq, hr, add_zero]
  | single z c =>
    have heq : AddMonoidAlgebra.single z c *
        ((1 + AddMonoidAlgebra.single (a * u) 1) *
          (1 + AddMonoidAlgebra.single (b * u) 1)) =
        AddMonoidAlgebra.single z c + AddMonoidAlgebra.single (z + a * u) c +
          AddMonoidAlgebra.single (z + b * u) c +
          AddMonoidAlgebra.single (z + (a + b) * u) c := by
      calc
        _ = AddMonoidAlgebra.single z c +
            AddMonoidAlgebra.single z c * AddMonoidAlgebra.single (a * u) 1 +
            AddMonoidAlgebra.single z c * AddMonoidAlgebra.single (b * u) 1 +
            AddMonoidAlgebra.single z c * AddMonoidAlgebra.single (a * u) 1 *
              AddMonoidAlgebra.single (b * u) 1 := by ring
        _ = _ := by
          simp only [AddMonoidAlgebra.single_mul_single, mul_one]
          rw [show z + a * u + b * u = z + (a + b) * u by ring]
    rw [heq]
    simp only [map_add, planeEvaluation_single]
    rw [← mul_add, ← mul_add, ← mul_add, hf z u hu, mul_zero]

private lemma sequence_no_adjacent_neg {K : Type*} [CommRing K]
    (hneg : (-1 : K) ≠ 1) (s t : ℕ → K)
    (hs : ∀ n, s (n + 1) = (s n * s (n + 2)) ^ 2)
    (ht : ∀ n, t (n + 1) = (t n * t (n + 2)) ^ 2)
    (hc : ∀ n, s n = -1 ∨ t n = -1) (n : ℕ)
    (h0 : s n = -1) (h1 : s (n + 1) = -1) : False := by
  have h2 : s (n + 2) ^ 2 = -1 := by
    have h := hs n
    simpa [h0, h1] using h.symm
  have h3step : s (n + 2) = s (n + 3) ^ 2 := by
    simpa [Nat.add_assoc, h1] using hs (n + 1)
  have h3 : s (n + 3) ^ 4 = -1 := by
    rw [h3step] at h2
    simpa only [← pow_mul] using h2
  have h4step : s (n + 3) = -(s (n + 4) ^ 2) := by
    have h := hs (n + 2)
    simpa [Nat.add_assoc, mul_pow, h2] using h
  have h4 : s (n + 4) ^ 8 = -1 := by
    rw [h4step] at h3
    convert h3 using 1
    ring
  have hn2 : s (n + 2) ≠ -1 := by
    intro h
    rw [h] at h2
    exact hneg (by simpa using h2.symm)
  have hn3 : s (n + 3) ≠ -1 := by
    intro h
    rw [h] at h3
    exact hneg (by simpa only [show (-1 : K) ^ 4 = 1 by ring] using h3.symm)
  have hn4 : s (n + 4) ≠ -1 := by
    intro h
    rw [h] at h4
    exact hneg (by simpa only [show (-1 : K) ^ 8 = 1 by ring] using h4.symm)
  have ht2 := (hc (n + 2)).resolve_left hn2
  have ht3 := (hc (n + 3)).resolve_left hn3
  have ht4 := (hc (n + 4)).resolve_left hn4
  apply hneg
  simpa [Nat.add_assoc, ht2, ht3, ht4] using ht (n + 2)

private lemma sequence_initial_neg_impossible {K : Type*} [CommRing K]
    (hneg : (-1 : K) ≠ 1) (s t : ℕ → K)
    (hs : ∀ n, s (n + 1) = (s n * s (n + 2)) ^ 2)
    (ht : ∀ n, t (n + 1) = (t n * t (n + 2)) ^ 2)
    (hc : ∀ n, s n = -1 ∨ t n = -1) (h0 : s 0 = -1) : False := by
  have hn_s := sequence_no_adjacent_neg hneg s t hs ht hc
  have hn_t := sequence_no_adjacent_neg hneg t s ht hs (fun n => (hc n).symm)
  have ht1 : t 1 = -1 := (hc 1).resolve_left (hn_s 0 h0)
  have hs2 : s 2 = -1 := (hc 2).resolve_right (hn_t 1 ht1)
  have ht3 : t 3 = -1 := (hc 3).resolve_left (hn_s 2 hs2)
  have hs4 : s 4 = -1 := (hc 4).resolve_right (hn_t 3 ht3)
  have hs1 : s 1 = 1 := by simpa [h0, hs2] using hs 0
  have hs3 : s 3 = 1 := by simpa [hs2, hs4] using hs 2
  apply hneg
  simpa [hs1, hs2, hs3] using hs 1

private lemma sequence_cover_impossible {K : Type*} [CommRing K]
    (hneg : (-1 : K) ≠ 1) (s t : ℕ → K)
    (hs : ∀ n, s (n + 1) = (s n * s (n + 2)) ^ 2)
    (ht : ∀ n, t (n + 1) = (t n * t (n + 2)) ^ 2)
    (hc : ∀ n, s n = -1 ∨ t n = -1) : False := by
  rcases hc 0 with h | h
  · exact sequence_initial_neg_impossible hneg s t hs ht hc h
  · exact sequence_initial_neg_impossible hneg t s ht hs (fun n => (hc n).symm) h

private lemma exists_special_rotation : ∃ r : ℂ, ‖r‖ = 1 ∧ r = 2 * (1 + r ^ 2) := by
  let r : ℂ := ⟨1 / 4, Real.sqrt 15 / 4⟩
  have hsqrt : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hnorm : Complex.normSq r = 1 := by
    simp only [Complex.normSq_apply]
    dsimp [r]
    nlinarith [hsqrt]
  refine ⟨r, ?_, ?_⟩
  · rw [Complex.norm_def, hnorm, Real.sqrt_one]
  · apply Complex.ext
    · simp [r, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith [hsqrt]
    · simp [r, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith [hsqrt]

private lemma character_cover_impossible {K : Type*} [CommRing K]
    (hneg : (-1 : K) ≠ 1) (g : ℂ → K)
    (hg : ∀ x y, g (x + y) = g x * g y) (a b : ℂ)
    (hc : ∀ u : ℂ, ‖u‖ = 1 → g (a * u) = -1 ∨ g (b * u) = -1) : False := by
  obtain ⟨r, hr, hrel⟩ := exists_special_rotation
  have hstep (c : ℂ) (n : ℕ) : c * r ^ (n + 1) =
      (c * r ^ n + c * r ^ (n + 2)) + (c * r ^ n + c * r ^ (n + 2)) := by
    calc
      _ = c * r ^ n * r := by rw [pow_succ, mul_assoc]
      _ = c * r ^ n * (2 * (1 + r ^ 2)) := congrArg (fun z => c * r ^ n * z) hrel
      _ = _ := by rw [pow_add]; ring
  have hseq (c : ℂ) (n : ℕ) : g (c * r ^ (n + 1)) =
      (g (c * r ^ n) * g (c * r ^ (n + 2))) ^ 2 := by
    rw [hstep, hg, hg, pow_two]
  exact sequence_cover_impossible hneg (fun n => g (a * r ^ n))
    (fun n => g (b * r ^ n)) (hseq a) (hseq b)
    (fun n => hc (r ^ n) (by simp [Complex.norm_pow, hr]))

private lemma normalized_parallelogram_pompeiu (a b : ℂ) (f : ℂ → ℂ)
    (hf : ∀ x u : ℂ, ‖u‖ = 1 →
      f x + f (x + a * u) + f (x + b * u) + f (x + (a + b) * u) = 0) :
    ∀ z, f z = 0 := by
  intro z
  by_contra hz
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (planeAnnihilator f)
    (planeAnnihilator_ne_top f z hz)
  have : M.IsMaximal := hM
  let K := AddMonoidAlgebra ℂ ℂ ⧸ M
  let π : AddMonoidAlgebra ℂ ℂ →+* K := Ideal.Quotient.mk M
  let g : ℂ → K := fun x => π (AddMonoidAlgebra.single x 1)
  let ι : ℂ →+* K := π.comp AddMonoidAlgebra.singleZeroRingHom
  have hneg : (-1 : K) ≠ 1 := by
    intro h
    have hh : ι (-1) = ι 1 := by simpa using h
    have := ι.injective hh
    norm_num at this
  have hg (x y : ℂ) : g (x + y) = g x * g y := by
    simp [g, ← map_mul, AddMonoidAlgebra.single_mul_single]
  have hc (u : ℂ) (hu : ‖u‖ = 1) : g (a * u) = -1 ∨ g (b * u) = -1 := by
    have hmem := hle (parallelogram_mem_annihilator a b f hf u hu)
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hprod : (1 + g (a * u)) * (1 + g (b * u)) = 0 := by
      simpa only [map_mul, map_add, map_one] using hzero
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (eq_neg_of_add_eq_zero_right h)
    · exact Or.inr (eq_neg_of_add_eq_zero_right h)
  exact character_cover_impossible hneg g hg a b hc

/-- The vertices of any nondegenerate parallelogram have the discrete Pompeiu property
for orientation-preserving rigid motions (Theorem 5.1, arXiv:1612.00284v1, p. 11).

The plane is identified with `ℂ`; its rigid motions are `z ↦ x + u * z` with `‖u‖ = 1`.
The determinant hypothesis makes the four vertices distinct, so the displayed sum is
an unweighted set sum. It is retained for this geometric interpretation, even though
the internal indexed four-term argument also covers degenerate configurations.
No regularity assumption on `f` is needed. -/
public theorem parallelogram_discrete_pompeiu
    (p a b : ℂ) (_hpar : a.re * b.im - a.im * b.re ≠ 0)
    (f : ℂ → ℂ)
    (hf : ∀ x u : ℂ, ‖u‖ = 1 →
      f (x + u * p) + f (x + u * (p + a)) +
        f (x + u * (p + b)) + f (x + u * (p + a + b)) = 0) :
    ∀ z : ℂ, f z = 0 := by
  apply normalized_parallelogram_pompeiu a b f
  intro x u hu
  simpa only [show x - u * p + u * p = x by ring,
    show x - u * p + u * (p + a) = x + a * u by ring,
    show x - u * p + u * (p + b) = x + b * u by ring,
    show x - u * p + u * (p + a + b) = x + (a + b) * u by ring]
    using hf (x - u * p) u hu

end Complex
