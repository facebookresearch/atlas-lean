/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.IGQuotient
public import MathlibExt.RingTheory.RamificationInertia.HerbrandPhiIG
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Herbrand's theorem

In the setting of `MathlibExt.RingTheory.RamificationInertia.IGQuotient` (a tower `A → C → B` of
discrete valuation rings, `G` acting on `B`, `π : G →* Q` onto, compatible with an action of `Q` on
`C`, with kernel `H = π.ker` a Galois group of `B` over `C`, and generators `x` of `B` and `y` of
`C` over `A`), assume moreover that `G` is finite, that `Q` fixes the image of `A` in `C`, and that
`B` is a finite flat `C`-module with separable residue field extension, so that
`e' = (𝔪_B).ramificationIdx C` is the order `|H_0|` of the inertia group of `H`. This file proves
Herbrand's theorem in the lower numbering,

`π(G_u) = Q_v`, `v = φ_{L/K'}(u)`,

where `G_u = Ideal.ramificationGroup G 𝔪_B ⌈u⌉`, `Q_v = Ideal.ramificationGroup Q 𝔪_C ⌈v⌉` and
`φ_{L/K'} = Ideal.herbrandFunction π.ker 𝔪_B` is the Herbrand function of `H` acting on `B`
(`IsDiscreteValuationRing.map_ramificationGroup_eq_ramificationGroup_herbrandFunction`), for every
real `u`. This is Fontaine–Ouyang, Theorem 1.71, `G_u(L/K) H / H = G_v(K'/K)`, with `G / H`
identified with `Q` through `π`; the source states it for `u ≥ -1`, and for `u < -1` both sides
are the whole group.

## Main results

* `IsDiscreteValuationRing.iG_mul_eq_min`: if `i_G(s t) ≤ i_G(s)`, then
  `i_G(s t) = min (i_G(t)) (i_G(s))`.
* `IsDiscreteValuationRing.iG_map_sub_one_eq_herbrandFunction` ((1.42)): for `s : G` with
  `i_G(s) = n` finite and maximal among the `i_G(s t)`, `t ∈ H`, `i_Q(π s)` is a natural number
  `m` with `m - 1 = φ_{L/K'}(n - 1)`.
* `IsDiscreteValuationRing.map_ramificationGroup_eq_ramificationGroup_herbrandFunction`:
  Herbrand's theorem.

The proof is the source's. For `δ : Q` choose a preimage `s` with `i_G(s)` maximal. If
`i_G(s) = ∞` (for instance `δ = 1`), then `i_Q(δ) = ∞` by Proposition 1.68 and `δ` lies in both
groups. Otherwise `i_G(s t) = min {i_G(t), i_G(s)}` for `t ∈ H`, and Proposition 1.68, with
`i_H = i_G` on `H`, `e' = |H_0|` and Proposition 1.70 for `H`, gives (1.42); then
`δ ∈ π(G_u) ⟺ i_G(s) - 1 ≥ u ⟺ i_Q(δ) - 1 ≥ φ_{L/K'}(u) ⟺ δ ∈ Q_v`, as `φ_{L/K'}` is
increasing.

## Scope

The page's setting (a finite Galois extension `L / K` of complete discretely valued fields with
perfect residue fields of characteristic `p`, `K' / K` a Galois subextension, `H = Gal(L / K')`) is
one instance, with `B = 𝒪_L`, `C = 𝒪_{K'}`, `A = 𝒪_K`, `Q = Gal(K' / K)` and `π` the restriction.
The hypotheses of `IGQuotient.lean` (generators, the Galois group `H` of `𝒪_L` over `𝒪_{K'}`,
torsion-freeness and the local structure map) and here the finiteness and flatness of `𝒪_L` over
`𝒪_{K'}` and the separability of the residue field extension are assumed, not proved. The upper
numbering form `π(G^v) = Q^v` (Fontaine–Ouyang, Proposition 1.73) is not covered here.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.3,
  p. 27, Theorem 1.71 (Herbrand) and its proof, with formula (1.42); p. 25, Proposition 1.67
  (`i_H = i_G` on `H`) and Proposition 1.68; p. 27, Proposition 1.70.
-/

@[expose] public section

open IsLocalRing
open scoped ENNReal

namespace IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B]

/-- **`i_G` along a coset** (Fontaine–Ouyang, proof of Theorem 1.71). For a group `G` acting on a
discrete valuation ring `B` by ring automorphisms, `x : B` and `s t : G` with
`i_G(s t) ≤ i_G(s)`, `i_G(s t) = min (i_G(t)) (i_G(s))`, where `i_G = iG x`. -/
theorem iG_mul_eq_min (x : B) {s t : G} (h : iG x (s * t) ≤ iG x s) :
    iG x (s * t) = min (iG x t) (iG x s) := by
  have h1 : min (iG x s) (iG x t) ≤ iG x (s * t) := min_iG_le_iG_mul x s t
  rcases lt_or_ge (iG x t) (iG x s) with hlt | hge
  · rw [min_eq_left hlt.le]
    have h2 : min (iG x s⁻¹) (iG x (s * t)) ≤ iG x (s⁻¹ * (s * t)) := min_iG_le_iG_mul x _ _
    rw [inv_mul_cancel_left, iG_inv] at h2
    refine le_antisymm ?_ (by rwa [min_eq_right hlt.le] at h1)
    rcases le_total (iG x s) (iG x (s * t)) with h3 | h3
    · rw [min_eq_left h3] at h2
      exact absurd h2 (not_le.mpr hlt)
    · rwa [min_eq_right h3] at h2
  · rw [min_eq_right hge]
    exact le_antisymm h (by rwa [min_eq_left hge] at h1)

/-- For `a : ℕ∞` and a natural number `n`, `min {a, (n - 1) + 1}` in `ℝ≥0∞`, read as a real
number, is the natural number `min a n`. -/
private theorem toReal_min_natCast (a : ℕ∞) (n : ℕ) :
    (min (a : ℝ≥0∞) (ENNReal.ofReal ((n : ℝ) - 1 + 1))).toReal = ((min a n).toNat : ℝ) := by
  rw [sub_add_cancel, ENNReal.ofReal_natCast]
  induction a using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [ENat.toENNReal_coe]
    rcases le_total k n with h | h
    · rw [min_eq_left (by exact_mod_cast h : (k : ℝ≥0∞) ≤ n),
        min_eq_left (by exact_mod_cast h : (k : ℕ∞) ≤ n), ENNReal.toReal_natCast,
        ENat.toNat_natCast]
    · rw [min_eq_right (by exact_mod_cast h : (n : ℝ≥0∞) ≤ k),
        min_eq_right (by exact_mod_cast h : (n : ℕ∞) ≤ k), ENNReal.toReal_natCast,
        ENat.toNat_natCast]

section Herbrand

variable {A C : Type*} [CommRing A] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B] [Module.IsTorsionFree C B]
  [IsLocalHom (algebraMap C B)] [Module.Finite C B] [Module.Flat C B]
  [Algebra.HasSeparableResidueFieldsAt C B (maximalIdeal C)]
  {Q : Type*} [Group Q] [MulSemiringAction Q C] [SMulCommClass G A B] [Finite G]

omit [Module.IsTorsionFree C B] in
/-- `e' = |H_0|`: the ramification index of `𝔪_B` over `C` is the order of the inertia group of a
Galois group `H` of `B` over `C`, by Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`. -/
private theorem ramificationIdx_eq_card (H : Subgroup G) [IsGaloisGroup H C B] :
    (maximalIdeal B).ramificationIdx C =
      Nat.card (Ideal.ramificationGroup H (maximalIdeal B) 0) := by
  rw [Ideal.ramificationGroup_zero,
    Ideal.card_inertia_eq_ramificationIdxIn (maximalIdeal C) (maximalIdeal B),
    Ideal.ramificationIdxIn_eq_ramificationIdx (maximalIdeal C) (maximalIdeal B) H]

/-- **Herbrand's formula (1.42)** (Fontaine–Ouyang, proof of Theorem 1.71). In the setting of
`ramificationIdx_mul_iG_map`, assume moreover that `G` is finite and that `B` is a finite flat
`C`-module with separable residue field extension. Let `s : G` with `i_G(s) = n` a natural number
and `i_G(s t) ≤ i_G(s)` for every `t ∈ π.ker`. Then `i_Q(π s)` is a natural number `m` with
`m - 1 = φ_{L/K'}(n - 1)`, where `φ_{L/K'} = Ideal.herbrandFunction π.ker 𝔪_B`, `i_G = iG x` and
`i_Q = iG y`. -/
theorem iG_map_sub_one_eq_herbrandFunction (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (s : G)
    (hmax : ∀ t ∈ π.ker, iG x (s * t) ≤ iG x s) {n : ℕ} (hn : iG x s = n) :
    ∃ m : ℕ, iG y (π s) = m ∧
      (m : ℝ) - 1 = Ideal.herbrandFunction π.ker (maximalIdeal B) ((n : ℝ) - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : SMulCommClass π.ker C B := IsGaloisGroup.commutes
  have hxC : Algebra.adjoin C {x} = ⊤ := Algebra.adjoin_eq_top_of_isScalarTower hx
  set e := (maximalIdeal B).ramificationIdx C with he
  have he' : e = Nat.card (Ideal.ramificationGroup π.ker (maximalIdeal B) 0) :=
    ramificationIdx_eq_card π.ker
  have he0 : e ≠ 0 := by rw [he']; exact Nat.card_pos.ne'
  set S : ℕ := ∑ t : π.ker, (min (iG x (t : G)) (n : ℕ∞)).toNat with hS
  -- Proposition 1.68 with `i_G(s t) = min {i_G(t), n}`
  have hsum : (e : ℕ∞) * iG y (π s) = S := by
    rw [ramificationIdx_mul_iG_map π hπ hx hy s, hS, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [iG_mul_eq_min x (hmax t t.2), hn, ENat.natCast_toNat]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _)
  have hne : iG y (π s) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.mul_top (by exact_mod_cast he0)] at hsum
    exact ENat.natCast_ne_top S hsum.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hSm : e * m = S := by
    rw [← hm] at hsum
    exact_mod_cast hsum
  -- Proposition 1.70 for `H = π.ker`
  have hphi := herbrandFunction_eq_sum_min_iG (G := π.ker) hxC (u := (n : ℝ) - 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hreal : ∑ t : π.ker, (min (iG x t : ℝ≥0∞) (ENNReal.ofReal ((n : ℝ) - 1 + 1))).toReal =
      (S : ℝ) := by
    rw [hS, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ => toReal_min_natCast _ n
  refine ⟨m, hm.symm, ?_⟩
  rw [hphi, hreal, ← he', ← hSm, Nat.cast_mul]
  have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  field_simp

/-- Membership in a lower ramification group through `i_G`, written as a property of `i_G(σ)`:
the property `fun i => ∀ n, i = n → u + 1 ≤ n` is monotone. -/
private theorem ceil_property_mono {u : ℝ} {a b : ℕ∞} (hab : a ≤ b)
    (ha : ∀ n : ℕ, a = n → u + 1 ≤ n) : ∀ n : ℕ, b = n → u + 1 ≤ n := by
  intro n hn
  rw [hn] at hab
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hab)
  have hk : (k : ℝ) ≤ n := by exact_mod_cast (ENat.natCast_le_natCast.mp hab)
  linarith [ha k rfl]

/-- **Herbrand's theorem** (Fontaine–Ouyang, Theorem 1.71). Let `A → C → B` be a tower of
commutative rings with `B` and `C` discrete valuation rings, `B` a finite flat torsion-free
`C`-module with separable residue field extension and `C → B` a local homomorphism. Let a finite
group `G` act on `B` fixing the image of `A`, a group `Q` act on `C` fixing the image of `A`, and
`π : G →* Q` a surjective homomorphism with `algebraMap C B (π s • c) = s • algebraMap C B c`,
whose kernel `π.ker` is a Galois group of `B` over `C`. Let `x` generate `B` and `y` generate `C`
as `A`-algebras. Then for every real `u`, the image under `π` of the lower ramification group
`G_u = ramificationGroup G 𝔪_B ⌈u⌉` is `Q_v = ramificationGroup Q 𝔪_C ⌈v⌉`, where
`v = φ_{L/K'}(u)` and `φ_{L/K'} = Ideal.herbrandFunction π.ker 𝔪_B` is the Herbrand function of
`π.ker` acting on `B`. The source states this for `u ≥ -1`; for `u < -1` both sides are the whole
group. -/
theorem map_ramificationGroup_eq_ramificationGroup_herbrandFunction [SMulCommClass Q A C]
    (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (u : ℝ) :
    (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉).map π =
      Ideal.ramificationGroup Q (maximalIdeal C)
        ⌈Ideal.herbrandFunction π.ker (maximalIdeal B) u⌉ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  ext δ
  -- a preimage `s` of `δ` with `i_G(s)` maximal
  obtain ⟨s₀, hs₀⟩ := hsurj δ
  obtain ⟨s, hsF, hsmax⟩ := Finset.exists_max_image (Finset.univ.filter fun s => π s = δ)
    (iG x) ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  have hs : π s = δ := (Finset.mem_filter.mp hsF).2
  have hmax : ∀ t ∈ π.ker, iG x (s * t) ≤ iG x s := fun t ht =>
    hsmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, MonoidHom.mem_ker.mp ht, mul_one, hs]⟩)
  have hleft : δ ∈ (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉).map π ↔
      ∀ n : ℕ, iG x s = n → u + 1 ≤ n := by
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨s', hs'G, hs'⟩
      rw [mem_ramificationGroup_ceil_iff hx] at hs'G
      exact ceil_property_mono
        (hsmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩)) hs'G
    · intro h
      exact ⟨s, (mem_ramificationGroup_ceil_iff hx u s).mpr h, hs⟩
  rw [hleft, mem_ramificationGroup_ceil_iff hy, ← hs]
  by_cases htop : iG x s = ⊤
  · -- `i_G(s) = ∞`: then `i_Q(δ) = ∞` and `δ` lies in both groups
    have hyt : iG y (π s) = ⊤ := by
      have h1 := ramificationIdx_mul_iG_map π hπ hx hy s
      have h2 : iG x s ≤ ∑ t : π.ker, iG x (s * t) := by
        have := Finset.single_le_sum (f := fun t : π.ker => iG x (s * t))
          (fun _ _ => zero_le) (Finset.mem_univ 1)
        simpa using this
      rw [htop, top_le_iff, ← h1] at h2
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm] at h2
      exact ENat.natCast_ne_top _ (by exact_mod_cast h2)
    rw [htop, hyt]
    exact ⟨fun _ n hn => absurd hn.symm (ENat.natCast_ne_top n),
      fun _ n hn => absurd hn.symm (ENat.natCast_ne_top n)⟩
  · -- `i_G(s) = n`: by (1.42), `i_Q(δ) = m` with `m - 1 = φ(n - 1)`
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨m, hm, hmn⟩ := iG_map_sub_one_eq_herbrandFunction π hπ hx hy s hmax hn.symm
    have key : ∀ (a : ℕ) (w : ℝ), (∀ k : ℕ, (a : ℕ∞) = k → w + 1 ≤ k) ↔ w + 1 ≤ a :=
      fun a w => ⟨fun h => h a rfl, fun h k hk => by rwa [← Nat.cast_inj.mp hk]⟩
    rw [← hn, hm, key, key]
    have hmono := (Ideal.strictMono_herbrandFunction π.ker (maximalIdeal B)).le_iff_le
      (a := u) (b := (n : ℝ) - 1)
    constructor
    · intro h
      have := hmono.mpr (by linarith)
      linarith
    · intro h
      have := hmono.mp (by linarith)
      linarith

end Herbrand

end IsDiscreteValuationRing
