/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The second-order divided difference of a holomorphic function

If `ψ` is holomorphic on an open set `Ω ∋ c`, then
`k(s) = (ψ(s) - ψ(c) - ψ'(c)(s - c)) / (s - c)²` for `s ≠ c`, with `k(c) = ψ''(c)/2`, is holomorphic
on `Ω`. In Mathlib's terms `k = dslope (dslope ψ c) c`, and holomorphy is
`Complex.differentiableOn_dslope` applied twice.

## Proof

Write `g = dslope ψ c`, so that `ψ(s) = ψ(c) + (s - c) g(s)` everywhere. Then `g` and
`k = dslope g c`
are holomorphic on `Ω` (`Complex.differentiableOn_dslope`), the value of `k` off `c` unfolds the two
slopes, and differentiating `ψ = ψ(c) + (s - c) g` twice at `c`
gives `ψ''(c) = 2 g'(c) = 2 k(c)`.
-/

@[expose] public section

namespace MetaMathlibExt

open Filter Set Topology

/-- **The second-order divided difference of a holomorphic function is holomorphic.** Let `ψ` be
holomorphic on an open set `Ω` of `ℂ` containing `c`, and put
$$k(s) = \frac{\psi(s) - \psi(c) - \psi'(c)(s - c)}{(s - c)^2} \quad (s \ne c), \qquad
  k(c) = \frac{\psi''(c)}{2}.$$
Then `k` is holomorphic on `Ω`.

Here `k` is `dslope (dslope ψ c) c`; the conjuncts are its holomorphy on `Ω`, its value at `s ≠ c`,
and its value `deriv (deriv ψ) c / 2` at `c`. Holomorphy is Mathlib's
`Complex.differentiableOn_dslope` (from the removable-singularity theorem) applied twice; the values
are recomputed.

Source: Mathlib, `Complex.differentiableOn_dslope` in
`Mathlib/Analysis/Complex/RemovableSingularity.lean`, applied twice; used for the residue
evaluation in J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.2. -/
theorem differentiableOn_dslope_dslope {Ω : Set ℂ} (hΩ : IsOpen Ω) {c : ℂ} (hc : c ∈ Ω)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Ω) :
    DifferentiableOn ℂ (dslope (dslope ψ c) c) Ω ∧
      (∀ s, s ≠ c →
        dslope (dslope ψ c) c s = (ψ s - ψ c - deriv ψ c * (s - c)) / (s - c) ^ 2) ∧
      dslope (dslope ψ c) c c = deriv (deriv ψ) c / 2 := by
  have hn : Ω ∈ 𝓝 c := hΩ.mem_nhds hc
  set g := dslope ψ c with hg
  have hgd : DifferentiableOn ℂ g Ω := (Complex.differentiableOn_dslope hn).2 hψ
  refine ⟨(Complex.differentiableOn_dslope hn).2 hgd, fun s hs => ?_, ?_⟩
  · have hsc : s - c ≠ 0 := sub_ne_zero.2 hs
    rw [dslope_of_ne _ hs, slope_def_field, hg, dslope_of_ne _ hs, slope_def_field, dslope_same]
    field_simp
  · -- `ψ = ψ c + (s - c) * g s` everywhere.
    have hψeq : ψ = fun s => ψ c + (s - c) * g s := by
      funext s
      have := sub_smul_dslope ψ c s
      rw [smul_eq_mul] at this
      rw [hg, this]
      ring
    -- Near `c`, `ψ' = g + (s - c) g'`.
    have hderiv : deriv ψ =ᶠ[𝓝 c] fun s => g s + (s - c) * deriv g s := by
      filter_upwards [hn] with s hs
      have hgs : DifferentiableAt ℂ g s := hgd.differentiableAt (hΩ.mem_nhds hs)
      rw [hψeq]
      have h : HasDerivAt (fun y => ψ c + (y - c) * g y) (1 * g s + (s - c) * deriv g s) s :=
        (((hasDerivAt_id' s).sub_const c).mul hgs.hasDerivAt).const_add (ψ c)
      rw [h.deriv, one_mul]
    have hg'd : DifferentiableAt ℂ (deriv g) c :=
      (hgd.deriv hΩ).differentiableAt hn
    have hgc : DifferentiableAt ℂ g c := hgd.differentiableAt hn
    rw [dslope_same, hderiv.deriv_eq]
    have h : HasDerivAt (fun y => g y + (y - c) * deriv g y)
        (deriv g c + (1 * deriv g c + (c - c) * deriv (deriv g) c)) c :=
      hgc.hasDerivAt.add (((hasDerivAt_id' c).sub_const c).mul hg'd.hasDerivAt)
    rw [h.deriv]
    ring

end MetaMathlibExt
