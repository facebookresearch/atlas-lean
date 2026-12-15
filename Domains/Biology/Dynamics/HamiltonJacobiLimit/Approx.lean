/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Interp2
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.TailSum
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Stability

/-!
# The approximate test-function inequalities

Draft. At a maximum (minimum) of `interpolate A - ψ(t, ·)` in space, the vertex values of `A`
across an offset compare with the increments of `ψ`; combined with the left time derivative of
the compensators and the window/tail bounds on the mutation sums, this gives the approximate
sub- and supersolution inequalities at limits of maximizers (minimizers).
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Interpolation

namespace Approx

variable {m : ℕ+}

theorem cell_formula (A : Fin (m : ℕ) → ℝ) (y : ℝ) :
    interpolate m A (y : Trait) =
      (1 - (y * m - ⌊y * m⌋)) * A (idx m ⌊y * m⌋) +
        (y * m - ⌊y * m⌋) * A (idx m ⌊y * m⌋ + 1) := by
  rw [interpolate_coe, lift, affine, Interp2.idx_add_one]

theorem coe_vertex_add (l : ℤ) (ℓ : Fin (m : ℕ)) :
    (((l : ℝ) * spacing m + Grid.rep (trait m ℓ) : ℝ) : Trait) = trait m (idx m l + ℓ) := by
  rw [Grid.trait_add, Interp2.trait_idx, AddCircle.coe_add, Grid.coe_rep]

/-- **Vertex comparison at a spatial maximum.** -/
theorem vertex_le {A : Fin (m : ℕ) → ℝ} {φ : ℝ → ℝ} {y₀ ρ q ε Dg c : ℝ} (hc : 0 < c)
    (hmax : ∀ y, |y - y₀| ≤ ρ → interpolate m A (y : Trait) - φ y ≤
      interpolate m A (y₀ : Trait) - φ y₀)
    (htay : ∀ y, |y - y₀| ≤ ρ → φ y - φ y₀ ≤ q * (y - y₀) + ε * |y - y₀|) (hε : 0 ≤ ε)
    (hgrad : ∀ i, |A (i + 1) - A i| ≤ spacing m * Dg) (ℓ : Fin (m : ℕ))
    (hℓ : |Grid.rep (trait m ℓ)| + spacing m ≤ ρ) :
    c * (A (idx m ⌊y₀ * m⌋ + ℓ) - A (idx m ⌊y₀ * m⌋)) ≤
      q * (Grid.rep (trait m ℓ) * c) + |q| * (spacing m * c) +
        ε * (|Grid.rep (trait m ℓ) * c| + spacing m * c) + spacing m * c * Dg ∧
    c * (A (idx m ⌊y₀ * m⌋ + 1 + ℓ) - A (idx m ⌊y₀ * m⌋ + 1)) ≤
      q * (Grid.rep (trait m ℓ) * c) + |q| * (spacing m * c) +
        ε * (|Grid.rep (trait m ℓ) * c| + spacing m * c) + spacing m * c * Dg := by
  set l := ⌊y₀ * m⌋
  set v := idx m l
  set rp := Grid.rep (trait m ℓ)
  set δ := spacing m with hδdef
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hδ : 0 < δ := by rw [hδdef]; unfold spacing; positivity
  have hmδ : (m : ℝ) * δ = 1 := by rw [hδdef]; unfold spacing; field_simp
  set s := y₀ * m - l with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 (Int.floor_le _)
  have hs1 : s < 1 := by have := Int.lt_floor_add_one (y₀ * m); simp only [hs]; linarith
  have hy₀ : y₀ = l * δ + s * δ := by
    have : y₀ = y₀ * m * δ := by rw [mul_assoc, hmδ, mul_one]
    rw [this, show y₀ * m = l + s by simp only [hs]; ring]; ring
  have hU := cell_formula A y₀
  rw [← hs] at hU
  have hg0 := abs_le.1 (hgrad v)
  -- First vertex.
  have hv : c * (A (v + ℓ) - A v) ≤ q * (rp * c) + |q| * (δ * c) +
      ε * (|rp * c| + δ * c) + δ * c * Dg := by
    set y' := l * δ + rp
    have hd : y' - y₀ = rp - s * δ := by simp only [y']; rw [hy₀]; ring
    have hdist : |y' - y₀| ≤ |rp| + δ := by
      rw [hd]; refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have hρ : |y' - y₀| ≤ ρ := hdist.trans hℓ
    have hmx := hmax y' hρ
    have hty := htay y' hρ
    have hUy' : interpolate m A (y' : Trait) = A (v + ℓ) := by
      simp only [y']; rw [coe_vertex_add, Interp2.interpolate_trait]
    rw [hUy', hU] at hmx
    have h1 : q * (y' - y₀) ≤ q * rp + |q| * δ := by
      rw [hd, mul_sub]
      have e1 := mul_le_mul_of_nonneg_right (neg_abs_le q) (mul_nonneg hs0 hδ.le)
      have e2 : |q| * (s * δ) ≤ |q| * δ :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg q)
      linarith
    have h2 : ε * |y' - y₀| ≤ ε * (|rp| + δ) := mul_le_mul_of_nonneg_left hdist hε
    have h3 : (1 - s) * A v + s * A (v + 1) - A v ≤ δ * Dg := by
      have : (1 - s) * A v + s * A (v + 1) - A v = s * (A (v + 1) - A v) := by ring
      rw [this]
      have hDg : 0 ≤ δ * Dg := (abs_nonneg _).trans (hgrad v)
      have e1 : s * (A (v + 1) - A v) ≤ s * (δ * Dg) :=
        mul_le_mul_of_nonneg_left (abs_le.1 (hgrad v)).2 hs0
      have e2 : s * (δ * Dg) ≤ δ * Dg := mul_le_of_le_one_left hDg hs1.le
      linarith
    have key : A (v + ℓ) - A v ≤ q * rp + |q| * δ + ε * (|rp| + δ) + δ * Dg := by linarith
    rw [abs_mul, abs_of_pos hc]
    calc c * (A (v + ℓ) - A v) ≤ c * (q * rp + |q| * δ + ε * (|rp| + δ) + δ * Dg) :=
          mul_le_mul_of_nonneg_left key hc.le
      _ = _ := by ring
  -- Second vertex.
  have hv' : c * (A (v + 1 + ℓ) - A (v + 1)) ≤ q * (rp * c) + |q| * (δ * c) +
      ε * (|rp * c| + δ * c) + δ * c * Dg := by
    set y' := ((l + 1 : ℤ) : ℝ) * δ + rp
    have hd : y' - y₀ = rp + (1 - s) * δ := by simp only [y']; rw [hy₀]; push_cast; ring
    have hdist : |y' - y₀| ≤ |rp| + δ := by
      rw [hd]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have hρ : |y' - y₀| ≤ ρ := hdist.trans hℓ
    have hmx := hmax y' hρ
    have hty := htay y' hρ
    have hUy' : interpolate m A (y' : Trait) = A (v + 1 + ℓ) := by
      simp only [y']; rw [coe_vertex_add, Interp2.interpolate_trait, Interp2.idx_add_one]
    rw [hUy', hU] at hmx
    have h1 : q * (y' - y₀) ≤ q * rp + |q| * δ := by
      rw [hd, mul_add]
      have h1s : 0 ≤ (1 - s) * δ := mul_nonneg (by linarith) hδ.le
      have e1 := mul_le_mul_of_nonneg_right (le_abs_self q) h1s
      have e2 : |q| * ((1 - s) * δ) ≤ |q| * δ :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg q)
      linarith
    have h2 : ε * |y' - y₀| ≤ ε * (|rp| + δ) := mul_le_mul_of_nonneg_left hdist hε
    have h3 : (1 - s) * A v + s * A (v + 1) - A (v + 1) ≤ δ * Dg := by
      have : (1 - s) * A v + s * A (v + 1) - A (v + 1) = (1 - s) * (A v - A (v + 1)) := by ring
      rw [this]
      have hDg : 0 ≤ δ * Dg := (abs_nonneg _).trans (hgrad v)
      have h4 : A v - A (v + 1) ≤ δ * Dg := by linarith [hg0.1]
      have e1 : (1 - s) * (A v - A (v + 1)) ≤ (1 - s) * (δ * Dg) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have e2 : (1 - s) * (δ * Dg) ≤ δ * Dg := mul_le_of_le_one_left hDg (by linarith)
      linarith
    have key : A (v + 1 + ℓ) - A (v + 1) ≤ q * rp + |q| * δ + ε * (|rp| + δ) + δ * Dg := by
      linarith
    rw [abs_mul, abs_of_pos hc]
    calc c * (A (v + 1 + ℓ) - A (v + 1)) ≤ c * (q * rp + |q| * δ + ε * (|rp| + δ) + δ * Dg) :=
          mul_le_mul_of_nonneg_left key hc.le
      _ = _ := by ring
  exact ⟨hv, hv'⟩

theorem interpolate_neg (A : Fin (m : ℕ) → ℝ) (x : Trait) :
    interpolate m (fun i => -A i) x = -interpolate m A x := by
  unfold interpolate; ring

/-- **Vertex comparison at a spatial minimum.** -/
theorem vertex_ge {A : Fin (m : ℕ) → ℝ} {φ : ℝ → ℝ} {y₀ ρ q ε Dg c : ℝ} (hc : 0 < c)
    (hmin : ∀ y, |y - y₀| ≤ ρ → interpolate m A (y₀ : Trait) - φ y₀ ≤
      interpolate m A (y : Trait) - φ y)
    (htay : ∀ y, |y - y₀| ≤ ρ → q * (y - y₀) - ε * |y - y₀| ≤ φ y - φ y₀) (hε : 0 ≤ ε)
    (hgrad : ∀ i, |A (i + 1) - A i| ≤ spacing m * Dg) (ℓ : Fin (m : ℕ))
    (hℓ : |Grid.rep (trait m ℓ)| + spacing m ≤ ρ) :
    q * (Grid.rep (trait m ℓ) * c) - |q| * (spacing m * c) -
        ε * (|Grid.rep (trait m ℓ) * c| + spacing m * c) - spacing m * c * Dg ≤
      c * (A (idx m ⌊y₀ * m⌋ + ℓ) - A (idx m ⌊y₀ * m⌋)) ∧
    q * (Grid.rep (trait m ℓ) * c) - |q| * (spacing m * c) -
        ε * (|Grid.rep (trait m ℓ) * c| + spacing m * c) - spacing m * c * Dg ≤
      c * (A (idx m ⌊y₀ * m⌋ + 1 + ℓ) - A (idx m ⌊y₀ * m⌋ + 1)) := by
  have h := vertex_le (A := fun i => -A i) (φ := fun y => -φ y) (q := -q) hc
    (fun y hy => by rw [interpolate_neg, interpolate_neg]; linarith [hmin y hy])
    (fun y hy => by linarith [htay y hy]) hε
    (fun i => by rw [show -A (i + 1) - -A i = -(A (i + 1) - A i) by ring, abs_neg]; exact hgrad i)
    ℓ hℓ
  rw [abs_neg] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

end Approx

end WantedExt.Biology.HamiltonJacobiLimitWanted
