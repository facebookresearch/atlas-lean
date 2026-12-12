/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Basic
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Reductions.RigidPartition

/-!
# From an aperiodic system of tiling equations to a single aperiodic tiling equation

Theorem 3.1 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): an aperiodic system `A ⊕ F i = G`, `i < M`, of tiling equations yields a
single aperiodic tiling equation in `G × ℤ/2^rℤ`, using a "rigid" partition of `ℤ/2^rℤ`
(Lemma 3.2).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

variable {G : Type*} [AddCommGroup G]

/-- **Concatenating an aperiodic system into one tile** (Greenfeld–Tao, Theorem 3.1). If finite
non-empty sets `F 0, …, F (M - 1)` with `M ≥ 1` form an aperiodic system of tiling equations in
`G`, then some finite non-empty `F' ⊆ G × ℤ/2^rℤ` forms an aperiodic tiling equation. -/
theorem exists_aperiodicTilingEquation_of_system {M : ℕ} (F : Fin M → Set G) (hM : 0 < M)
    (hfin : ∀ i, (F i).Finite) (hne : ∀ i, (F i).Nonempty) (h : IsAperiodicTilingSystem F) :
    ∃ r : ℕ, ∃ F' : Set (G × ZMod (2 ^ r)),
      F'.Finite ∧ F'.Nonempty ∧ IsAperiodicTilingEquation F' := by
  classical
  obtain ⟨r, c, hc⟩ := Reductions.exists_isRigidColoring_fin hM
  refine ⟨r, {p | p.1 ∈ F (c p.2)}, ?_, ?_, ?_, ?_⟩
  · refine ((Set.finite_iUnion hfin).prod Set.finite_univ).subset ?_
    rintro ⟨g, z⟩ hp
    exact ⟨Set.mem_iUnion.2 ⟨c z, hp⟩, Set.mem_univ _⟩
  · obtain ⟨f, hf⟩ := hne (c 0)
    exact ⟨(f, 0), hf⟩
  · -- the graph of the zero function over a common tiling set solves the single equation
    obtain ⟨A, hA⟩ := h.solvable
    refine ⟨A ×ˢ {0}, Reductions.isTiling_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨g, z⟩
      obtain ⟨a, ha, f, hf, hg⟩ := (Reductions.isTiling_iff.1 (hA (c z))).1 g
      exact ⟨(a, 0), ⟨ha, rfl⟩, (f, z), hf, by simp [hg]⟩
    · rintro ⟨a, w⟩ ⟨ha, hw⟩ ⟨f, u⟩ hf ⟨a', w'⟩ ⟨ha', hw'⟩ ⟨f', u'⟩ hf' he
      simp only [Set.mem_singleton_iff] at hw hw'
      subst hw hw'
      simp only [Prod.mk_add_mk, Prod.mk.injEq, zero_add] at he
      obtain ⟨he1, rfl⟩ := he
      simp only [Set.mem_ofPred_eq] at hf hf'
      rw [(Reductions.isTiling_iff.1 (hA (c u))).2 a ha f hf a' ha' f' hf' he1]
  · intro At hAt hper
    obtain ⟨hex, huniq⟩ := Reductions.isTiling_iff.1 hAt
    -- every vertical line meets `At` at most once
    have hvert : ∀ a z₁ z₂, (a, z₁) ∈ At → (a, z₂) ∈ At → z₁ = z₂ := by
      intro a z₁ z₂ h₁ h₂
      obtain ⟨f, hf⟩ := hne (c 0)
      obtain ⟨x, hx, hx'⟩ := hc.exists_pair (z₂ - z₁) (c 0)
      have := huniq (a, z₁) h₁ (f, x + (z₂ - z₁)) (by simpa [hx'] using hf) (a, z₂) h₂ (f, x)
        (by simpa [hx] using hf) (Prod.ext rfl (by simp only [Prod.snd_add]; abel))
      exact (Prod.mk.injEq _ _ _ _ ▸ this).2
    -- the translates of each `F m` by the projection of `At` are disjoint
    have hcls : ∀ m, ∀ a ∈ Prod.fst '' At, ∀ f ∈ F m, ∀ a' ∈ Prod.fst '' At, ∀ f' ∈ F m,
        a + f = a' + f' → a = a' := by
      rintro m _ ⟨⟨a, w⟩, ha, rfl⟩ f hf _ ⟨⟨a', w'⟩, ha', rfl⟩ f' hf' he
      obtain ⟨x, hx, hx'⟩ := hc.exists_pair (w - w') m
      have := huniq (a, w) ha (f, x) (by simpa [hx] using hf) (a', w') ha'
        (f', x + (w - w')) (by simpa [hx'] using hf')
        (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨he, by abel⟩)
      exact (Prod.mk.injEq _ _ _ _ ▸ this).1
    have htile : ∀ m, IsTiling (F m) (Prod.fst '' At) := by
      intro m
      refine Reductions.isTiling_iff.2 ⟨fun g => ?_, hcls m⟩
      choose p hp q hq hpq using fun z : ZMod (2 ^ r) => hex (g, z)
      have hinj : Function.Injective fun z => (q z).2 := by
        intro z₁ z₂ hz
        simp only at hz
        have h1 := congrArg Prod.fst (hpq z₁)
        have h2 := congrArg Prod.fst (hpq z₂)
        have hq₁ : (q z₁).1 ∈ F (c (q z₁).2) := hq z₁
        have hq₂ : (q z₂).1 ∈ F (c (q z₁).2) := hz ▸ hq z₂
        have hp1 : (p z₁).1 = (p z₂).1 := hcls _ _ ⟨_, hp z₁, rfl⟩ _ hq₁ _ ⟨_, hp z₂, rfl⟩ _ hq₂
          (by simp only [Prod.fst_add] at h1 h2; rw [h1, h2])
        have hp2 : (p z₁).2 = (p z₂).2 := hvert (p z₁).1 _ _ (hp z₁) (hp1 ▸ hp z₂)
        have e1 := congrArg Prod.snd (hpq z₁)
        have e2 := congrArg Prod.snd (hpq z₂)
        simp only [Prod.snd_add] at e1 e2
        rw [← e1, ← e2, hp2, hz]
      obtain ⟨u, hu⟩ := hc.1 m
      obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hinj) u
      have hq' : (q z).1 ∈ F m := by
        have := hq z
        simp only [Set.mem_ofPred_eq] at this
        simp only at hz
        rwa [hz, hu] at this
      exact ⟨(p z).1, ⟨_, hp z, rfl⟩, (q z).1, hq', by
        simpa only [Prod.fst_add] using congrArg Prod.fst (hpq z)⟩
    exact h.aperiodic _ htile (Reductions.IsPeriodicTilingSet.image_of_surjective
      (AddMonoidHom.fst G (ZMod (2 ^ r))) Prod.fst_surjective hper)

end MathlibExt.Combinatorics.PeriodicTiling
