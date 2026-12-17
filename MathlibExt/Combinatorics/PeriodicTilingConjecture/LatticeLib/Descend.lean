/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Lift

/-!
# Tilings by the lifted tile come from tilings of `X × G₀`

Every tiling of `X × ℤ^ι` by the lifted tile `F̃` of `LiftData.lift` arises, fibre by fibre over
`X`, from a tiling of `X × G₀` by `F`, and a periodic tiling by `F̃` gives a periodic tiling by
`F`. This is the inclusion `Tile₀(F̃) ⊆ N π⁻¹(Tile₀(F))` of T. Meyerovitch, S. Sanadhya and
Y. Solomon, *A note on reduction of tiling problems* (arXiv:2211.07140), Theorem 1.1, used in
their Corollary 1.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open Jigsaw

namespace LiftData

variable {ι G₀ X : Type*} [DecidableEq ι] [AddCommGroup G₀] [AddCommGroup X]
variable {S : LiftData ι G₀} {F : Set (X × G₀)} {A : Set (X × (ι → ℤ))}

variable (S F A) in
/-- The cells occupied by jigsaw copies in a tiling by the lifted tile. -/
def cells : Set (X × (ι → ℤ)) := {P | ∃ a ∈ A, ∃ f ∈ F, P = a + S.cellOf f}

/-- The positions of a tiling by the lifted tile are occupied cells (of `f = 0`). -/
theorem mem_cells_of_mem (h0 : (0 : X × G₀) ∈ F) {a : X × (ι → ℤ)} (ha : a ∈ A) :
    a ∈ cells S F A :=
  ⟨a, ha, 0, h0, by simp⟩

/-- The occupied cells are invariant under `{0} × N ℤ^ι`. -/
theorem cells_add [Finite ι] (h : IsTiling (S.lift F) A) {P : X × (ι → ℤ)}
    (hP : P ∈ cells S F A) (v : ι → ℤ) : P + (0, S.N • v) ∈ cells S F A := by
  let _ := Fintype.ofFinite ι
  have step : ∀ k < S.n₁, ∀ Q ∈ cells S F A, Q - (0, S.N • S.w k) ∈ cells S F A := by
    rintro k hk _ ⟨a, ha, f, hf, rfl⟩
    obtain ⟨a', ha', f', hf', -, he⟩ := forcing h ha hf (lt_of_lt_of_le hk (n₁_le_typ f))
    exact ⟨a', ha', f', hf', he.symm⟩
  let Q : AddSubgroup (ι → ℤ) :=
    { carrier := {v | ∀ P ∈ cells S F A, P + (0, S.N • v) ∈ cells S F A ∧
        P - (0, S.N • v) ∈ cells S F A}
      add_mem' := by
        intro u v hu hv P hP
        obtain ⟨h1, h2⟩ := hu P hP
        refine ⟨?_, ?_⟩
        · convert (hv _ h1).1 using 1; ext <;> simp [smul_add, add_assoc]
        · convert (hv _ h2).2 using 1; ext <;> simp [smul_add, sub_sub]
      zero_mem' := by
        intro P hP
        simp only [smul_zero]
        rw [show ((0 : X), (0 : ι → ℤ)) = 0 from rfl, add_zero, sub_zero]
        exact ⟨hP, hP⟩
      neg_mem' := by
        intro v hv P hP
        obtain ⟨h1, h2⟩ := hv P hP
        refine ⟨?_, ?_⟩
        · convert h2 using 1; ext <;> simp [sub_eq_add_neg]
        · convert h1 using 1; ext <;> simp [sub_eq_add_neg] }
  have hgen : ∀ i, Pi.single i (1 : ℤ) ∈ Q := by
    intro i P hP
    obtain ⟨k, hk, hk'⟩ := S.hneg i
    obtain ⟨k', hk2, hk2'⟩ := S.hpos i
    refine ⟨?_, ?_⟩
    · convert step k hk P hP using 1; rw [hk']; ext <;> simp
    · convert step k' hk2 P hP using 1; rw [hk2']
  have hv : v ∈ Q := by
    rw [pi_eq_sum_univ' v]
    refine Q.sum_mem fun i _ => ?_
    have := Q.zsmul_mem (hgen i) (v i)
    simpa using this
  exact (hv P hP).1

/-- Two occupied cells in the same fibre are congruent modulo `N`. -/
theorem cells_congr [Finite ι] (h : IsTiling (S.lift F) A) {P P' : X × (ι → ℤ)}
    (hP : P ∈ cells S F A) (hP' : P' ∈ cells S F A) (h1 : P.1 = P'.1) :
    ∃ v, P'.2 = P.2 + S.N • v := by
  obtain ⟨a', ha', f', hf', rfl⟩ := hP'
  obtain ⟨u, r, hr, hur⟩ := exists_smul_add S.N_pos ((a' + S.cellOf f').2 - P.2)
  obtain ⟨a'', ha'', f'', hf'', hP''⟩ := cells_add h hP u
  have hur' : (a' + S.cellOf f').2 = P.2 + (S.N • u + r) := by rw [← hur]; abel
  have hz : a'' + S.cellOf f'' + (0, r) = a' + S.cellOf f' + (0, 0) := by
    rw [← hP'']
    refine Prod.ext ?_ ?_
    · simpa using h1
    · change P.2 + S.N • u + r = (a' + S.cellOf f').2 + 0
      rw [hur', add_zero, add_assoc]
  by_cases hd : r ∈ dents S.i₀ S.K (S.typ f'')
  · exfalso
    obtain ⟨k, hk, hck⟩ := mem_dents_iff.mp hd
    obtain ⟨a₃, ha₃, f₃, hf₃, hk₃, he₃⟩ := forcing h ha'' hf'' hk
    have hτ : S.N • S.w k + r ∈ S.T f₃ := smul_add_mem_tile hk₃ hck
    obtain ⟨-, -, e⟩ := copies_unique h ha₃ ha' hf₃ hf' hτ (zero_mem_tile _) (by
      rw [← hz, he₃]; ext <;> simp; ring)
    have := eq_of_smul_add_eq (u := S.w k) (u' := 0) (dents_subset_box (typ_le f'') hd)
      zero_mem_box (by rw [smul_zero, add_zero]; exact e)
    exact S.hw k (lt_of_lt_of_le hk (typ_le f'')) this.1
  · have hτ : r ∈ S.T f'' := mem_tile_of_mem_box hr hd
    obtain ⟨-, -, e⟩ := copies_unique h ha'' ha' hf'' hf' hτ (zero_mem_tile _) hz
    exact ⟨u, by rw [hur', e, add_zero]⟩

/-- Every fibre contains an occupied cell, and all occupied cells of a fibre share a residue
modulo `N`. -/
theorem exists_residue [Finite ι] (h : IsTiling (S.lift F) A) (x : X) :
    ∃ r ∈ box S.N, ∀ P ∈ cells S F A, P.1 = x → ∃ v, P.2 = S.N • v + r := by
  obtain ⟨a, ha, f, hf, τ, -, he⟩ := copies_cover h (x, 0)
  have hP : a + S.cellOf f ∈ cells S F A := ⟨a, ha, f, hf, rfl⟩
  have hx : (a + S.cellOf f).1 = x := by simpa using (congrArg Prod.fst he).symm
  obtain ⟨u, r, hr, hu⟩ := exists_smul_add S.N_pos (a + S.cellOf f).2
  refine ⟨r, hr, fun P hP' hPx => ?_⟩
  obtain ⟨v, hv⟩ := cells_congr h hP hP' (by rw [hx, hPx])
  exact ⟨u + v, by rw [hv, hu, smul_add]; abel⟩

variable (S F A) in
/-- The common residue modulo `N` of the occupied cells over `x`. -/
noncomputable def res [Finite ι] (h : IsTiling (S.lift F) A) (x : X) : ι → ℤ :=
  Classical.choose (exists_residue h x)

/-- The residue of a fibre lies in the box. -/
theorem res_mem_box [Finite ι] (h : IsTiling (S.lift F) A) (x : X) :
    res S F A h x ∈ box S.N :=
  (Classical.choose_spec (exists_residue h x)).1

/-- Every occupied cell is congruent to the residue of its fibre modulo `N`. -/
theorem res_spec [Finite ι] (h : IsTiling (S.lift F) A) {P : X × (ι → ℤ)}
    (hP : P ∈ cells S F A) : ∃ v, P.2 = S.N • v + res S F A h P.1 :=
  (Classical.choose_spec (exists_residue h P.1)).2 P hP rfl

/-- The residue of a fibre is the remainder modulo `N` of any occupied cell in it. -/
theorem res_unique [Finite ι] (h : IsTiling (S.lift F) A) {P : X × (ι → ℤ)}
    (hP : P ∈ cells S F A) {v r : ι → ℤ} (hr : r ∈ box S.N) (he : P.2 = S.N • v + r) :
    res S F A h P.1 = r := by
  obtain ⟨v', hv'⟩ := res_spec h hP
  exact (eq_of_smul_add_eq (res_mem_box h _) hr (hv'.symm.trans he)).2

variable (S F A) in
/-- The tiling set of `X × G₀` read off a tiling by the lifted tile. -/
noncomputable def descend [Finite ι] (h : IsTiling (S.lift F) A) : Set (X × G₀) :=
  {γ | ∃ v, S.π₀ v = γ.2 ∧ (γ.1, res S F A h γ.1 + S.N • v) ∈ A}

/-- A tiling by the lifted tile descends to a tiling of `X × G₀` by `F`. -/
theorem isTiling_descend [Finite ι] (h : IsTiling (S.lift F) A) (h0 : (0 : X × G₀) ∈ F) :
    IsTiling F (descend S F A h) := by
  rw [isTiling_iff]
  refine ⟨fun γ => ?_, ?_⟩
  · obtain ⟨x, g⟩ := γ
    obtain ⟨a, ha, f, hf, τ, hτ, he⟩ :=
      copies_cover h (x, res S F A h x + S.N • S.σ₀ g)
    have hP : a + S.cellOf f ∈ cells S F A := ⟨a, ha, f, hf, rfl⟩
    have hx : (a + S.cellOf f).1 = x := by simpa using (congrArg Prod.fst he).symm
    obtain ⟨v', hv'⟩ := res_spec h hP
    rw [hx] at hv'
    have h2 : res S F A h x + S.N • S.σ₀ g = (a + S.cellOf f).2 + τ := by
      simpa using congrArg Prod.snd he
    have hτ0 : τ = 0 := eq_zero_of_mem_tile (typ_le f) hτ (u := S.σ₀ g - v') (by
      rw [hv'] at h2; rw [eq_sub_of_add_eq' h2.symm, smul_sub]; abel)
    subst hτ0
    have haP : a ∈ cells S F A := mem_cells_of_mem h0 ha
    have ha2 : a.2 = S.N • (S.σ₀ g - S.σ₀ f.2) + res S F A h x := by
      have := congrArg Prod.snd he
      simp only [Prod.snd_add, cellOf, add_zero] at this
      rw [eq_sub_of_add_eq this.symm, smul_sub]; abel
    have hres : res S F A h a.1 = res S F A h x :=
      res_unique h haP (res_mem_box h x) ha2
    refine ⟨(a.1, g - f.2), ⟨S.σ₀ g - S.σ₀ f.2, by simp [S.hσ], ?_⟩, f, hf, ?_⟩
    · have : (a.1, res S F A h a.1 + S.N • (S.σ₀ g - S.σ₀ f.2)) = a := by
        ext
        · rfl
        · rw [hres, ha2, add_comm]
      rw [this]; exact ha
    · have := congrArg Prod.fst he
      simp only [Prod.fst_add, cellOf, add_zero] at this
      ext
      · exact this.symm
      · simp
  · rintro γ₁ ⟨v₁, hv₁, hA₁⟩ γ₂ ⟨v₂, hv₂, hA₂⟩ f hf f' hf' he
    set a₁ : X × (ι → ℤ) := (γ₁.1, res S F A h γ₁.1 + S.N • v₁)
    set a₂ : X × (ι → ℤ) := (γ₂.1, res S F A h γ₂.1 + S.N • v₂)
    have hx : γ₁.1 + f.1 = γ₂.1 + f'.1 := congrArg Prod.fst he
    have hg : γ₁.2 + f.2 = γ₂.2 + f'.2 := congrArg Prod.snd he
    have hP₁ : a₁ + S.cellOf f ∈ cells S F A := ⟨a₁, hA₁, f, hf, rfl⟩
    have hP₂ : a₂ + S.cellOf f' ∈ cells S F A := ⟨a₂, hA₂, f', hf', rfl⟩
    have r₁ : res S F A h (γ₁.1 + f.1) = res S F A h γ₁.1 :=
      res_unique h hP₁ (v := v₁ + S.σ₀ f.2) (res_mem_box h _) (by
        simp only [a₁, cellOf, Prod.snd_add, smul_add]; abel)
    have r₂ : res S F A h (γ₂.1 + f'.1) = res S F A h γ₂.1 :=
      res_unique h hP₂ (v := v₂ + S.σ₀ f'.2) (res_mem_box h _) (by
        simp only [a₂, cellOf, Prod.snd_add, smul_add]; abel)
    have hr : res S F A h γ₁.1 = res S F A h γ₂.1 := by rw [← r₁, ← r₂, hx]
    set ℓ := v₁ + S.σ₀ f.2 - v₂ - S.σ₀ f'.2
    have hℓ : S.π₀ ℓ = 0 := by
      simp only [ℓ, map_sub, map_add, S.hσ, hv₁, hv₂]
      rw [hg]; abel
    have hA₂' : a₂ + (0, S.N • ℓ) ∈ A := (mem_iff_of_ker h h0 hℓ a₂).mp hA₂
    obtain ⟨-, hff, -⟩ := copies_unique h hA₁ hA₂' hf hf' (zero_mem_tile _)
      (zero_mem_tile _) (by
        refine Prod.ext ?_ ?_
        · simpa [a₁, a₂, cellOf] using hx
        · simp only [a₁, a₂, ℓ, cellOf, Prod.snd_add, add_zero, hr]
          module)
    subst hff
    exact ⟨add_right_cancel he, rfl⟩

/-- A periodic tiling by the lifted tile descends to a periodic tiling of `X × G₀`. -/
theorem isPeriodicTilingSet_descend [Finite ι] [Finite G₀] (h : IsTiling (S.lift F) A)
    (h0 : (0 : X × G₀) ∈ F) (hA : IsPeriodicTilingSet A) :
    IsPeriodicTilingSet (descend S F A h) := by
  rw [isPeriodicTilingSet_iff] at hA ⊢
  obtain ⟨H, hH, hinv⟩ := hA
  have hK : ((H.comap (AddMonoidHom.inl X (ι → ℤ))).prod (⊥ : AddSubgroup G₀)).FiniteIndex := by
    rw [AddSubgroup.finiteIndex_iff, AddSubgroup.index_prod]
    exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  refine ⟨_, hK, ?_⟩
  rintro ⟨u, g⟩ ⟨hu, hg⟩ γ ⟨v, hv, hγ⟩
  replace hu : ((u, 0) : X × (ι → ℤ)) ∈ H := hu
  obtain rfl : g = 0 := AddSubgroup.mem_bot.mp hg
  have h1 := hinv _ hu _ hγ
  have hres : res S F A h (γ.1 + u) = res S F A h γ.1 :=
    res_unique h (P := _ + (u, 0)) (mem_cells_of_mem h0 h1) (v := v) (res_mem_box h _)
      (by simp only [Prod.snd_add, add_zero]; abel)
  refine ⟨v, by simpa using hv, ?_⟩
  convert h1 using 1
  ext
  · rfl
  · simp [hres]

/-- **Aperiodicity of the lifted tile** (Meyerovitch–Sanadhya–Solomon, Corollary 1.2): if `F`
contains `0` and no tiling of `X × G₀` by `F` is periodic, then no tiling of `X × ℤ^ι` by the
lifted tile is periodic. -/
theorem not_isPeriodicTilingSet_of_lift [Finite ι] [Finite G₀] (h0 : (0 : X × G₀) ∈ F)
    (hF : ∀ B, IsTiling F B → ¬ IsPeriodicTilingSet B) (h : IsTiling (S.lift F) A) :
    ¬ IsPeriodicTilingSet A := fun hA =>
  hF _ (isTiling_descend h h0) (isPeriodicTilingSet_descend h h0 hA)

end LiftData

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib
