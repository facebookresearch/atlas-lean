/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Domains.Biology.Epidemiology.SIS
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Replicator dynamics with density-dependent recruitment

Interaction-rate rescaling, frequency and size equations, and fixed-frequency density attraction.
The count derivatives give the normalized equations; the scalar attraction follows from the
existing SIS convergence theorems after identifying total fertility and net mortality.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness
and replicator dynamics: how to embed evolutionary game structure into realistic
population dynamics", Theory in Biosciences 137 (2018), 33–50, The general model,
Eqs. (1)–(8), https://doi.org/10.1007/s12064-017-0257-y.
-/

@[expose] public section

namespace WantedExt.Biology.InteractionRatesReplicatorWanted

open Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)

/-- Expected focal-game offspring, weighted by survival against each pure opponent.
Here `W i j` denotes `W_i(e_j)` and `Pi.single j 1` is the pure strategy `e_j`. -/
def focalFertility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ) (q : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, q j * s (Pi.single j 1) i * W i j

/-- **Replicator dynamics from interaction rates with density-dependent recruitment.**
For a finite nonempty strategy set, independent Poisson events with rate `τ`, expected
newborn production `W`, and death probability `d` contribute per-capita rates `τ * W`
and `τ * d` to the deterministic mean-field count equation. The hypothesis `hcounts`
is that equation for a focal game and an aggregated background class with rate `τB`,
mean fertility `WB`, and mean death probability `dB`. Focal offspring `V` already
include participant survival; all newborns have recruitment factor `1 - n / K`.

Time is rescaled from the original count trajectory `N` by evaluating it at `t / τF`.
With `θ = τB / τF`, `Φ = θ * WB`, and `Ψ = θ * dB`, wherever total size is nonzero,
frequencies lie in the simplex and satisfy the displayed frequency equation through
the existing `replicatorField`; total size satisfies the density equation `G`.
The matrix `A q n` repeats the effective focal fitness in every column, allowing
frequency-dependent survival without an additional linearity assumption.

For each fixed frequency vector with positive total fertility, the density nullcline
is a zero of `G`, and `G` is logistic. Every global forward scalar solution with
positive initial size converges to the nullcline if it is positive, and to zero if it
is nonpositive, including the zero case. This sign refinement is required on the
positive half-line; the source's Figure 6 describes a negative rest size as extinction.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness
and replicator dynamics: how to embed evolutionary game structure into realistic
population dynamics", Theory in Biosciences 137 (2018), 33–50, The general model,
Eqs. (1)–(8), https://doi.org/10.1007/s12064-017-0257-y. -/
public theorem interaction_rates_replicator_and_density_attraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s : (ι → ℝ) → ι → ℝ) (W : Matrix ι ι ℝ)
    (hs : ∀ q ∈ simplex ι, ∀ i, 0 ≤ s q i ∧ s q i ≤ 1)
    (hW : ∀ i j, 0 ≤ W i j)
    (τF τB WB dB K : ℝ) (hτF : 0 < τF) (hτB : 0 ≤ τB)
    (hWB : 0 ≤ WB) (hdB : 0 ≤ dB ∧ dB ≤ 1) (hK : 0 < K) :
    let θ := τB / τF
    let Φ := θ * WB
    let Ψ := θ * dB
    let V := focalFertility s W
    let A := fun (q : ι → ℝ) (n : ℝ) =>
      Matrix.replicateCol ι (fun i => V q i * (1 - n / K) + s q i)
    let G := fun (q : ι → ℝ) (n : ℝ) =>
      n * ((Φ + ∑ i, q i * V q i) * (1 - n / K) + ∑ i, q i * s q i - 1 - Ψ)
    (∀ (N : ℝ → ι → ℝ),
      let m := fun t => ∑ i, N t i
      let p := fun t i => N t i / m t
      ∀ (hnonneg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ N t i)
        (hcounts : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun u => N u i)
          (N t i * ((τF * V (p t) i + τB * WB) * (1 - m t / K) +
            τF * (s (p t) i - 1) - τB * dB)) t),
      let n := fun t => m (t / τF)
      let q := fun t => p (t / τF)
      ∀ t, 0 ≤ t → n t ≠ 0 →
        q t ∈ simplex ι ∧
        (∀ i, HasDerivAt (fun u => q u i) (replicatorField (A (q t) (n t)) (q t) i) t ∧
          replicatorField (A (q t) (n t)) (q t) i =
            q t i * ((V (q t) i - ∑ j, q t j * V (q t) j) * (1 - n t / K) +
              s (q t) i - ∑ j, q t j * s (q t) j)) ∧
        HasDerivAt n (G (q t) (n t)) t) ∧
    (∀ (q : ι → ℝ) (hq : q ∈ simplex ι)
      (hfertility : 0 < Φ + ∑ i, q i * V q i),
      let ntilde := (1 - (Ψ + 1 - ∑ i, q i * s q i) / (Φ + ∑ i, q i * V q i)) * K
      (G q ntilde = 0 ∧
        ∀ z, G q z = z * (Φ + ∑ i, q i * V q i) * (ntilde - z) / K) ∧
      ∀ (x : ℝ → ℝ) (hx0 : 0 < x 0)
        (hsolution : ∀ t, 0 ≤ t → HasDerivAt x (G q (x t)) t),
        (0 < ntilde → Tendsto x atTop (𝓝 ntilde)) ∧
        (ntilde ≤ 0 → Tendsto x atTop (𝓝 0)))
    := by
  have _ := hW
  have _ := hWB
  dsimp only
  constructor
  · intro N hnonneg hcounts t ht hn
    let a := t / τF
    let n := ∑ i, N a i
    let q := fun i => N a i / n
    let V := focalFertility s W
    let c := 1 - n / K
    let f := fun i => V q i * c + s q i
    let b := (τB / τF * WB) * c - 1 - τB / τF * dB
    have ha : 0 ≤ a := div_nonneg ht hτF.le
    have hn0 : n ≠ 0 := hn
    have hnpos : 0 < n := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => hnonneg a ha i) (Ne.symm hn0)
    have hqsum : ∑ i, q i = 1 := by
      simp only [q]
      rw [← Finset.sum_div]
      exact div_self hn0
    have hq : q ∈ simplex ι :=
      ⟨fun i => div_nonneg (hnonneg a ha i) hnpos.le, hqsum⟩
    have hNi (i : ι) : N a i = n * q i := by
      dsimp [q]
      field_simp
    have hi (i : ι) : HasDerivAt (fun u => N (u / τF) i)
        (N a i * (f i + b)) t := by
      refine ((hcounts a ha i).comp t
        ((hasDerivAt_id t).div_const τF)).congr_deriv ?_
      dsimp [a, f, b, c, V, q, n]
      field_simp
      ring
    have hm : HasDerivAt (fun u => ∑ i, N (u / τF) i)
        (n * ((∑ i, q i * f i) + b)) t := by
      refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).congr_deriv ?_
      simp only [hNi, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hqsum, mul_assoc, ← Finset.mul_sum, one_mul]
    have hmul : Matrix.mulVec (Matrix.replicateCol ι f) q = f := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply,
        ← Finset.mul_sum, hqsum, mul_one]
    have hfield (i : ι) :
        replicatorField (Matrix.replicateCol ι f) q i =
          q i * (f i - ∑ j, q j * f j) := by
      simp only [replicatorField, hmul, dotProduct]
    have hfavg : ∑ i, q i * f i =
        (∑ i, q i * V q i) * c + ∑ i, q i * s q i := by
      simp only [f, mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
    refine ⟨hq, ?_, ?_⟩
    · intro i
      constructor
      · convert (hi i).div hm hn0 using 1
        change replicatorField (Matrix.replicateCol ι f) q i =
          (N a i * (f i + b) * n - N a i *
            (n * ((∑ j, q j * f j) + b))) / n ^ 2
        rw [hfield, hNi]
        field_simp
        ring
      · change replicatorField (Matrix.replicateCol ι f) q i = _
        rw [hfield, hfavg]
        dsimp only [f, c, V, q, n, a]
        ring
    · convert hm using 1
      change n * (((τB / τF * WB) + ∑ i, q i * V q i) * c +
        ∑ i, q i * s q i - 1 - τB / τF * dB) =
          n * ((∑ i, q i * f i) + b)
      rw [hfavg]
      dsimp only [b]
      ring
  · intro q hq hfertility
    let F := τB / τF * WB + ∑ i, q i * focalFertility s W q i
    let D := τB / τF * dB + 1 - ∑ i, q i * s q i
    let e := (1 - D / F) * K
    have hF : 0 < F := hfertility
    have hD : 0 ≤ D := by
      have hsurv : ∑ i, q i * s q i ≤ 1 := by
        calc
          ∑ i, q i * s q i ≤ ∑ i, q i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs q hq i).2 (hq.1 i)
          _ = 1 := by simpa using hq.2
      have hΨ : 0 ≤ τB / τF * dB := mul_nonneg (div_nonneg hτB hτF.le) hdB.1
      dsimp only [D]
      linarith
    have hlogistic (z : ℝ) :
        z * (((τB / τF * WB) + ∑ i, q i * focalFertility s W q i) * (1 - z / K) +
          ∑ i, q i * s q i - 1 - τB / τF * dB) = z * F * (e - z) / K := by
      calc
        _ = z * (F * (1 - z / K) - D) := by dsimp only [F, D]; ring
        _ = z * F * (e - z) / K := by
          dsimp only [e]
          field_simp [hF.ne', hK.ne']
          ring
    refine ⟨⟨?_, hlogistic⟩, ?_⟩
    · rw [hlogistic]
      change e * F * (e - e) / K = 0
      simp
    · intro x hx0 hsolution
      have hSIS : MathlibExt.Biology.Epidemiology.SIS.IsSolution F D K
          (fun t => K - x t) x := by
        constructor
        · intro t ht
          convert (hsolution t ht).const_sub K using 1
          dsimp only [F, D]
          field_simp
          ring
        · intro t ht
          convert hsolution t ht using 1
          dsimp only [F, D]
          field_simp
          ring
      constructor
      · intro he
        have hDF : D < F := by
          change 0 < (1 - D / F) * K at he
          have h := (mul_pos_iff_of_pos_right hK).mp he
          exact (div_lt_one hF).mp (by linarith)
        change Tendsto x atTop (𝓝 ((1 - D / F) * K))
        rw [mul_comm]
        exact hSIS.tendsto_infected_endemic hD hDF hK (by ring) hx0
      · intro he
        have hFD : F ≤ D := by
          change (1 - D / F) * K ≤ 0 at he
          have h : 1 - D / F ≤ 0 := by nlinarith
          have hratio : 1 ≤ D / F := by linarith
          simpa only [one_mul] using (le_div_iff₀ hF).mp hratio
        exact hSIS.tendsto_infected_zero hF.le (lt_of_lt_of_le hF hFD) hFD hK
          (by ring) hx0.le

end WantedExt.Biology.InteractionRatesReplicatorWanted
