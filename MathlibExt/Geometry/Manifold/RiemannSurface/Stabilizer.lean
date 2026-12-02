/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RiemannSurface.MapIdentity

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Finite stabilizers of holomorphic actions are cyclic

## Main results

* `AnalyticAt.eventuallyEq_id_of_iterate_eventuallyEq_id`: let `f : ℂ → ℂ` be analytic at `a`,
  with `f a = a` and `deriv f a = 1`. If some iterate `f^[n]`, `n ≠ 0`, is the identity near `a`,
  then `f` itself is the identity near `a`.
* `RiemannSurface.stabilizerMultiplier`: for a group `G` acting on a one-dimensional complex
  manifold `X` by holomorphic maps and a point `p : X`, the derivative at `p`, read in the chart at
  `p`, of the elements of the stabilizer of `p` is a monoid homomorphism to `ℂ`.
* `RiemannSurface.stabilizerMultiplier_injective`: if moreover `X` is preconnected and Hausdorff,
  the action is faithful and the stabilizer of `p` is finite, this homomorphism is injective.
* `RiemannSurface.isCyclic_stabilizer`: in that situation the stabilizer of `p` is cyclic.

An element `g` of a finite stabilizer with multiplier `1` has a chart representative that fixes the
image of `p`, has derivative `1` there and has finite order, so it is the identity near the image of
`p`. Then `g` fixes every point near `p`, and the identity theorem for holomorphic maps shows that
`g` acts as the identity, so `g = 1` by faithfulness. A finite group with an injective
homomorphism to the multiplicative monoid of `ℂ` is cyclic.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter III, Proposition 3.1.
* The finite-order argument for the chart representative and the injectivity of the multiplier are
  adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

/-! ### Germs of finite order with derivative one -/

namespace AnalyticAt

variable {f : ℂ → ℂ} {a : ℂ}

/-- The iterates of a map fixing `a` that agrees with `z ↦ z + (z - a) ^ k * g z` near `a`, for
`2 ≤ k`, agree near `a` with `z ↦ z + (z - a) ^ k * G z` with `G a = m * g a`. -/
private theorem exists_iterate_eventuallyEq (hf : AnalyticAt ℂ f a) (hfa : f a = a) {k : ℕ}
    (hk : 2 ≤ k) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hfg : ∀ᶠ z in 𝓝 a, f z - z = (z - a) ^ k * g z) (m : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ G a = m * g a ∧ AnalyticAt ℂ f^[m] a ∧ f^[m] a = a ∧
      ∀ᶠ z in 𝓝 a, f^[m] z - z = (z - a) ^ k * G z := by
  induction m with
  | zero =>
    exact ⟨fun _ ↦ 0, analyticAt_const, by simp, analyticAt_id, rfl,
      Eventually.of_forall fun z ↦ by simp⟩
  | succ m ih =>
    obtain ⟨G, hG, hGa, hFm, hFma, hFG⟩ := ih
    -- Near `a`, `f^[m] z - a = (z - a) * H z` with `H a = 1`.
    set H : ℂ → ℂ := fun z ↦ 1 + (z - a) ^ (k - 1) * G z
    have hH : AnalyticAt ℂ H a := by fun_prop
    have hHa : H a = 1 := by simp [H, show k - 1 ≠ 0 by omega]
    have hFH : ∀ᶠ z in 𝓝 a, f^[m] z - a = (z - a) * H z := by
      filter_upwards [hFG] with z hz
      have hpow : (z - a) ^ k = (z - a) * (z - a) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      simp only [H]
      linear_combination hz + hpow * G z
    have hT : Tendsto f^[m] (𝓝 a) (𝓝 a) := by
      simpa [hFma] using hFm.continuousAt.tendsto
    have hgF : AnalyticAt ℂ (fun z ↦ g (f^[m] z)) a := hg.comp_of_eq hFm hFma
    refine ⟨fun z ↦ H z ^ k * g (f^[m] z) + G z, (hH.pow k).mul hgF |>.add hG, ?_, ?_, ?_, ?_⟩
    · simp only [hHa, hFma, hGa, one_pow, one_mul]
      push_cast
      ring
    · rw [Function.iterate_succ']
      exact (hFma ▸ hf).comp hFm
    · rw [Function.iterate_succ_apply', hFma, hfa]
    · filter_upwards [hFG, hFH, hT.eventually hfg] with z h₁ h₂ h₃
      rw [Function.iterate_succ_apply']
      have e : f (f^[m] z) - z = (f (f^[m] z) - f^[m] z) + (f^[m] z - z) := by ring
      rw [e, h₃, h₁, show f^[m] z - a = (z - a) * H z from h₂, mul_pow]
      ring

/-- **A germ of finite order with derivative one is the identity.** Let `f : ℂ → ℂ` be analytic at
`a`, with `f a = a` and `deriv f a = 1`. If an iterate `f^[n]` with `n ≠ 0` agrees with the
identity near `a`, then `f` agrees with the identity near `a`. -/
theorem eventuallyEq_id_of_iterate_eventuallyEq_id (hf : AnalyticAt ℂ f a) (hfa : f a = a)
    (hf' : deriv f a = 1) {n : ℕ} (hn : n ≠ 0) (h : f^[n] =ᶠ[𝓝 a] id) : f =ᶠ[𝓝 a] id := by
  by_contra hne
  set u : ℂ → ℂ := fun z ↦ f z - z
  have hu : AnalyticAt ℂ u a := hf.sub analyticAt_id
  have hutop : analyticOrderAt u a ≠ ⊤ := fun ht ↦ hne <| by
    filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
    exact sub_eq_zero.mp hz
  -- The order of vanishing of `u` at `a` is at least `2`.
  set k := analyticOrderNatAt u a
  have hk : analyticOrderAt u a = k := (Nat.cast_analyticOrderNatAt hutop).symm
  have hk2 : 2 ≤ k := by
    have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt u a := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hu]
      intro i hi
      interval_cases i
      · simp [u, hfa]
      · have hd : HasDerivAt u (deriv f a - 1) a :=
          hf.differentiableAt.hasDerivAt.sub (hasDerivAt_id' a)
        rw [iteratedDeriv_one, hd.deriv, hf', sub_self]
    rw [hk] at h2
    exact_mod_cast h2
  obtain ⟨g, hg, hga, hug⟩ := hu.analyticOrderAt_eq_natCast.mp hk
  obtain ⟨G, hG, hGa, -, -, hFG⟩ := exists_iterate_eventuallyEq hf hfa hk2 hg
    (by simpa [u, smul_eq_mul] using hug) n
  -- Since `f^[n]` is the identity near `a`, `G` vanishes near `a`, so `n * g a = 0`.
  have hG0 : ∀ᶠ z in 𝓝[≠] a, G z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hFG, nhdsWithin_le_nhds h, self_mem_nhdsWithin]
      with z h₁ h₂ h₃
    rw [show f^[n] z = z from h₂, sub_self] at h₁
    exact (mul_eq_zero.mp h₁.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h₃))
  have hlim : G a = 0 :=
    tendsto_nhds_unique (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm hG0))
  rw [hGa] at hlim
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hga hlim

end AnalyticAt

/-! ### Stabilizers of holomorphic actions -/

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {G : Type*} [Group G] [MulAction G X]

/-- The map `g • ·` read in the chart at `p`. -/
private noncomputable def rep (g : G) (p : X) : ℂ → ℂ :=
  chartAt ℂ p ∘ (fun x : X ↦ g • x) ∘ (chartAt ℂ p).symm

variable {p : X}

private theorem rep_analyticAt (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x)
    {g : G} (hg : g • p = p) : AnalyticAt ℂ (rep g p) (chartAt ℂ p p) :=
  analyticAt_comp_comp_symm (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p)
    (by simp [hg]) (Eventually.of_forall fun x ↦ hG g x)

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem rep_apply {g : G} (hg : g • p = p) : rep g p (chartAt ℂ p p) = chartAt ℂ p p := by
  simp [rep, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hg]

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem rep_one : rep (1 : G) p =ᶠ[𝓝 (chartAt ℂ p p)] id := by
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  simp [rep, (chartAt ℂ p).right_inv hz]

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem rep_mul (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x)
    (g : G) {h : G} (hh : h • p = p) :
    rep (g * h) p =ᶠ[𝓝 (chartAt ℂ p p)] rep g p ∘ rep h p := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have htgt : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hp
  have hcont : ContinuousAt (fun z ↦ h • (chartAt ℂ p).symm z) (chartAt ℂ p p) :=
    (MDifferentiable.continuous (hG h)).continuousAt.comp ((chartAt ℂ p).continuousAt_symm htgt)
  have hsrc : ∀ᶠ z in 𝓝 (chartAt ℂ p p), h • (chartAt ℂ p).symm z ∈ (chartAt ℂ p).source := by
    refine hcont.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds ?_)
    simp [(chartAt ℂ p).left_inv hp, hh]
  filter_upwards [hsrc] with z hz
  simp [rep, (chartAt ℂ p).left_inv hz, mul_smul]

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem rep_pow (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x)
    {g : G} (hg : g • p = p) (n : ℕ) :
    (rep g p)^[n] =ᶠ[𝓝 (chartAt ℂ p p)] rep (g ^ n) p := by
  have hgn : ∀ n : ℕ, g ^ n • p = p := fun n ↦
    pow_mem (show g ∈ MulAction.stabilizer G p from hg) n
  induction n with
  | zero => simpa using rep_one.symm
  | succ n ih =>
    rw [Function.iterate_succ', pow_succ']
    exact (ih.fun_comp (rep g p)).trans (rep_mul hG g (hgn n)).symm

private theorem deriv_rep_mul (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x)
    {g h : G} (hg : g • p = p) (hh : h • p = p) :
    deriv (rep (g * h) p) (chartAt ℂ p p) =
      deriv (rep g p) (chartAt ℂ p p) * deriv (rep h p) (chartAt ℂ p p) := by
  rw [(rep_mul hG g hh).deriv_eq]
  have hgd := (rep_analyticAt hG hg).differentiableAt
  rw [← rep_apply hh] at hgd
  rw [deriv_comp _ hgd (rep_analyticAt hG hh).differentiableAt, rep_apply hh]

/-- The **multiplier** of the stabilizer of `p` for an action of `G` on a one-dimensional complex
manifold `X` by holomorphic maps `g • ·`: it sends `g` to the derivative at `chartAt ℂ p p` of
`g • ·` read in the chart at `p`, and is a monoid homomorphism to `ℂ` by the chain rule. -/
@[no_expose] noncomputable def stabilizerMultiplier
    (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x) (p : X) :
    MulAction.stabilizer G p →* ℂ where
  toFun g := deriv (chartAt ℂ p ∘ (fun x : X ↦ (g : G) • x) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
  map_one' := by
    change deriv (rep (1 : G) p) (chartAt ℂ p p) = 1
    rw [rep_one.deriv_eq, deriv_id]
  map_mul' g h := deriv_rep_mul hG g.2 h.2

/-- The multiplier of `g` is the derivative at `chartAt ℂ p p` of `g • ·` read in the chart at
`p`. -/
@[simp]
theorem stabilizerMultiplier_apply
    (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x) (g : MulAction.stabilizer G p) :
    stabilizerMultiplier hG p g =
      deriv (chartAt ℂ p ∘ (fun x : X ↦ (g : G) • x) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  unfold stabilizerMultiplier
  rfl

/-- **The multiplier of a finite stabilizer is injective.** Let `G` act faithfully on a preconnected
Hausdorff one-dimensional complex manifold `X` by holomorphic maps `g • ·`, and let `p : X` have a
finite stabilizer. Then `stabilizerMultiplier hG p` is injective. -/
theorem stabilizerMultiplier_injective [PreconnectedSpace X] [T2Space X] [FaithfulSMul G X]
    (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x) (p : X)
    [Finite (MulAction.stabilizer G p)] : Function.Injective (stabilizerMultiplier hG p) := by
  have key : ∀ g : MulAction.stabilizer G p, stabilizerMultiplier hG p g = 1 → g = 1 := by
    intro g hg1
    have hgp : (g : G) • p = p := g.2
    -- The chart representative has finite order, so it is the identity near `chartAt ℂ p p`.
    have hn : Nat.card (MulAction.stabilizer G p) ≠ 0 := Nat.card_pos.ne'
    have hpow : (g : G) ^ Nat.card (MulAction.stabilizer G p) = 1 := by
      have h := congrArg Subtype.val (pow_card_eq_one' (x := g))
      simpa using h
    have hiter : (rep (g : G) p)^[Nat.card (MulAction.stabilizer G p)] =ᶠ[𝓝 (chartAt ℂ p p)] id :=
      (rep_pow hG hgp _).trans (by rw [hpow]; exact rep_one)
    have hid := AnalyticAt.eventuallyEq_id_of_iterate_eventuallyEq_id (rep_analyticAt hG hgp)
      (rep_apply hgp) hg1 hn hiter
    -- Hence `g` fixes every point near `p`.
    have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    have hnear : ∀ᶠ x in 𝓝 p, (g : G) • x = x := by
      have hsrc : ∀ᶠ x in 𝓝 p, (g : G) • x ∈ (chartAt ℂ p).source :=
        (MDifferentiable.continuous (hG g)).continuousAt.preimage_mem_nhds
          ((chartAt ℂ p).open_source.mem_nhds (by rwa [hgp]))
      filter_upwards [(chartAt ℂ p).continuousAt hp |>.eventually hid, hsrc,
        (chartAt ℂ p).open_source.mem_nhds hp] with x hx hgx hxs
      simp only [rep, Function.comp_apply, (chartAt ℂ p).left_inv hxs, id] at hx
      exact (chartAt ℂ p).injOn hgx hxs hx
    -- By the identity theorem, `g` acts as the identity, so `g = 1`.
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp hnear
    have hEq : (fun x : X ↦ (g : G) • x) = id :=
      eq_of_eqOn_of_isOpen (hG g) mdifferentiable_id hUo ⟨p, hpU⟩ fun x hx ↦ hU x hx
    have h1 : (g : G) = 1 := eq_of_smul_eq_smul fun x ↦ by rw [one_smul]; exact congrFun hEq x
    exact Subtype.ext h1
  intro a b hab
  have h1 : stabilizerMultiplier hG p (b⁻¹ * a) = 1 := by
    rw [map_mul, hab, ← map_mul, inv_mul_cancel, map_one]
  calc a = b * (b⁻¹ * a) := by group
    _ = b := by rw [key _ h1, mul_one]

/-- **Finite stabilizers of holomorphic actions are cyclic.** Let `G` act faithfully on a
preconnected Hausdorff one-dimensional complex manifold `X` by holomorphic maps `g • ·`. If the
stabilizer of `p : X` is finite, it is cyclic. -/
theorem isCyclic_stabilizer [PreconnectedSpace X] [T2Space X] [FaithfulSMul G X]
    (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x) (p : X)
    [Finite (MulAction.stabilizer G p)] : IsCyclic (MulAction.stabilizer G p) :=
  isCyclic_of_injective_ringHom (stabilizerMultiplier hG p) (stabilizerMultiplier_injective hG p)

end RiemannSurface
