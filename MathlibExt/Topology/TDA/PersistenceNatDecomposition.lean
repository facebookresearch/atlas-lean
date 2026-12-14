/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.PersistenceModule
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Barcodes of tame persistence modules over `ℕ`

A persistence module `V : ℕ ⥤ ModuleCat k` whose spaces are finite-dimensional and whose
structure maps `V n ⟶ V (n + 1)` are isomorphisms for all large `n` is isomorphic to a finite
direct sum of interval modules (`exists_iso_sigma_intervalModule_nat_of_tame`).

The proof here is elementary and avoids graded modules. Let `m` be the first index with
`V m ≠ 0` and pick `v ≠ 0` in `V m`. If the images of `v` die, let `M` be the last index where
the image of `v` is nonzero and `J = [m, M]`; otherwise let `M = max m N`, with `N` a tameness
bound, and `J = [m, ∞)`. The images of `v` span a copy of `k_J` inside `V`, and a linear form
on `V M` that is `1` on the image of `v`, pulled back along the structure maps (and along their
inverses beyond `M` in the second case), is a retraction `V ⟶ k_J`. Since `V` vanishes below `m`,
both maps are natural. Splitting the complementary idempotent gives `V ≅ k_J ⊕ W`, where `W` is
again tame with the same bound and has smaller total dimension on `[0, N]`, so induction
applies. The summands are assembled with `isBilimitOfTotal`.

## References

* F. Chazal, V. de Silva, M. Glisse and S. Oudot, *The structure and stability of persistence
  modules*, [arXiv:1207.3674v3](https://arxiv.org/pdf/1207.3674v3), Theorem 1.4(2),
  pp. 12–13 (interval decomposition for locally finite subsets of the real line and
  finite-dimensional fibres).
-/

@[expose] public section

open CategoryTheory Limits MathlibExt.Topology.TDA

universe u

namespace MathlibExt.Topology.PersistenceModuleWanted

namespace NatDecomposition

variable {k : Type u} [Field k]

open Classical in
/-- A decomposition of `V` into finitely many interval modules, recorded by the inclusions and
projections of the summands. -/
private def Decomp (V : ℕ ⥤ ModuleCat.{u} k) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (I : ι → Set ℕ)
    (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected)
    (ιs : ∀ i, intervalModule k (I i) (hI i).2 ⟶ V)
    (πs : ∀ i, V ⟶ intervalModule k (I i) (hI i).2),
    (∀ i j, ιs i ≫ πs j = if h : i = j then
      eqToHom (congrArg (fun i => intervalModule k (I i) (hI i).2) h) else 0) ∧
    ∑ i, πs i ≫ ιs i = 𝟙 V

/-- Structure maps compose: the image of `x` under two consecutive structure maps is its image
under the structure map of the composite inequality. -/
private theorem map_map_apply (V : ℕ ⥤ ModuleCat.{u} k) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (x : V.obj a) :
    (V.map (homOfLE h₂)).hom ((V.map (homOfLE h₁)).hom x) =
      (V.map (homOfLE (h₁.trans h₂))).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp]
  rfl

private theorem map_comp_homOfLE (V : ℕ ⥤ ModuleCat.{u} k) {a b c : ℕ} (h₁ : a ≤ b)
    (h₂ : b ≤ c) :
    V.map (homOfLE h₁) ≫ V.map (homOfLE h₂) = V.map (homOfLE (h₁.trans h₂)) := by
  rw [← V.map_comp]
  rfl

private theorem map_refl_apply (V : ℕ ⥤ ModuleCat.{u} k) (a : ℕ) (x : V.obj a) :
    (V.map (homOfLE (le_refl a))).hom x = x := by
  have : homOfLE (le_refl a) = 𝟙 a := rfl
  rw [this, V.map_id]
  rfl

/-- Past a tameness bound, every structure map is an isomorphism. -/
private theorem isIso_map_of_le (V : ℕ ⥤ ModuleCat.{u} k) {N : ℕ}
    (hN : ∀ n, N ≤ n → IsIso (V.map (homOfLE (Nat.le_succ n)))) {a : ℕ} (ha : N ≤ a) :
    ∀ b (hab : a ≤ b), IsIso (V.map (homOfLE hab)) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    have : homOfLE (le_refl a) = 𝟙 a := rfl
    rw [this, V.map_id]
    infer_instance
  | succ b hab ih =>
    rw [← map_comp_homOfLE V hab (Nat.le_succ b)]
    have := hN b (ha.trans hab)
    infer_instance

/-- A section `k_J ⟶ V` and a retraction `V ⟶ k_J`, from a vector `v` at the first index `m`
of `J` whose images vanish off `J`, and a compatible family of maps `g` from the spaces at
points of `J` to a fixed space where `v` stays nonzero. -/
private theorem exists_split_of {V : ℕ ⥤ ModuleCat.{u} k} {m : ℕ} (J : Set ℕ)
    (hJ : J.OrdConnected) (hmJ : m ∈ J) (hJm : ∀ t ∈ J, m ≤ t)
    (hbelow : ∀ t < m, Subsingleton (V.obj t)) (v : V.obj m)
    (hvan : ∀ t (h : m ≤ t), t ∉ J → (V.map (homOfLE h)).hom v = 0)
    {X : ModuleCat.{u} k} (g : ∀ t, V.obj t ⟶ X)
    (hg : ∀ s t (hst : s ≤ t), s ∈ J → t ∈ J → V.map (homOfLE hst) ≫ g t = g s)
    (hgv : (g m).hom v ≠ 0) :
    ∃ (s : intervalModule k J hJ ⟶ V) (r : V ⟶ intervalModule k J hJ), s ≫ r = 𝟙 _ := by
  classical
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : Module.Dual k X, φ ((g m).hom v) ≠ 0 := by
    by_contra! h
    exact hgv ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  set φ : Module.Dual k X := (φ₀ ((g m).hom v))⁻¹ • φ₀ with hφdef
  have hφ : φ ((g m).hom v) = 1 := by
    simp [hφdef, inv_mul_cancel₀ hφ₀]
  -- the image of `v` at `t`
  let vt : ∀ t, t ∈ J → V.obj t := fun t ht => (V.map (homOfLE (hJm t ht))).hom v
  have hgvt : ∀ t (ht : t ∈ J), (g t).hom (vt t ht) = (g m).hom v := by
    intro t ht
    simp only [vt]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hg m t _ hmJ ht]
  let sApp : ∀ t, (intervalModule k J hJ).obj t ⟶ V.obj t := fun t =>
    ModuleCat.ofHom (if ht : t ∈ J then
      (LinearMap.proj (R := k) (φ := fun _ : PLift (t ∈ J) => k) ⟨ht⟩).smulRight (vt t ht)
      else 0)
  have sApp_apply : ∀ t (f : PLift (t ∈ J) → k),
      (sApp t).hom f = if ht : t ∈ J then f ⟨ht⟩ • vt t ht else 0 := by
    intro t f
    by_cases ht : t ∈ J
    · simp only [sApp, dite_eq_left ht]
      rfl
    · simp only [sApp, dite_eq_right ht]
      rfl
  let s : intervalModule k J hJ ⟶ V :=
    { app := sApp
      naturality := by
        intro a b q
        have hab : a ≤ b := leOfHom q
        have hq : q = homOfLE hab := rfl
        subst hq
        refine ModuleCat.hom_ext (LinearMap.ext fun (f : PLift (a ∈ J) → k) => ?_)
        simp only [ModuleCat.hom_comp]
        change (sApp b).hom (intervalModuleMap k J a b f) = (V.map _).hom ((sApp a).hom f)
        rw [sApp_apply, sApp_apply]
        by_cases ha : a ∈ J
        · by_cases hb : b ∈ J
          · simp only [ha, hb, dite_true, intervalModuleMap, LinearMap.coe_mk, AddHom.coe_mk,
              map_smul, vt, map_map_apply]
          · simp only [ha, hb, dite_true, dite_false, map_smul, vt, map_map_apply,
              hvan b ((hJm a ha).trans hab) hb, smul_zero]
        · simp [ha, intervalModuleMap] }
  let r : V ⟶ intervalModule k J hJ :=
    { app := fun t => ModuleCat.ofHom (LinearMap.pi fun _ => φ ∘ₗ (g t).hom)
      naturality := by
        intro a b q
        have hab : a ≤ b := leOfHom q
        have hq : q = homOfLE hab := rfl
        subst hq
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun hb => ?_)
        change φ ((g b).hom ((V.map (homOfLE hab)).hom x)) =
          intervalModuleMap k J a b (fun _ => φ ((g a).hom x)) hb
        by_cases ha : a ∈ J
        · simp only [intervalModuleMap, LinearMap.coe_mk, AddHom.coe_mk, ha, dite_true]
          rw [← LinearMap.comp_apply (g b).hom, ← ModuleCat.hom_comp, hg a b hab ha hb.down]
        · have ham : a < m := by
            by_contra! hma
            exact ha (hJ.out hmJ hb.down ⟨hma, hab⟩)
          have := hbelow a ham
          rw [Subsingleton.elim x 0]
          simp [intervalModuleMap, ha] }
  refine ⟨s, r, ?_⟩
  ext t : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (f : PLift (t ∈ J) → k) => funext fun ht => ?_)
  change φ ((g t).hom ((sApp t).hom f)) = f ht
  rw [sApp_apply, dite_eq_left ht.down, map_smul, hgvt t ht.down, map_smul, hφ, smul_eq_mul,
    mul_one]

/-- A nonzero tame module splits off an interval module `k_J` meeting `[0, N]`. -/
private theorem exists_split (V : ℕ ⥤ ModuleCat.{u} k) {N : ℕ}
    (hN : ∀ n, N ≤ n → IsIso (V.map (homOfLE (Nat.le_succ n))))
    (hnz : ¬ ∀ t, Subsingleton (V.obj t)) :
    ∃ (J : Set ℕ) (hJ : J.Nonempty ∧ J.OrdConnected) (m : ℕ), m ≤ N ∧ m ∈ J ∧
      ∃ (s : intervalModule k J hJ.2 ⟶ V) (r : V ⟶ intervalModule k J hJ.2), s ≫ r = 𝟙 _ := by
  classical
  have hex : ∃ t, Nontrivial (V.obj t) := by
    obtain ⟨t, ht⟩ := not_forall.1 hnz
    exact ⟨t, not_subsingleton_iff_nontrivial.1 ht⟩
  have hexN : ∃ t, t ≤ N ∧ Nontrivial (V.obj t) := by
    obtain ⟨t, ht⟩ := hex
    by_cases htN : t ≤ N
    · exact ⟨t, htN, ht⟩
    · refine ⟨N, le_rfl, ?_⟩
      have hNt : N ≤ t := (lt_of_not_ge htN).le
      have := isIso_map_of_le V hN (le_refl N) t hNt
      exact (asIso (V.map (homOfLE hNt))).toLinearEquiv.surjective.nontrivial
  let m := Nat.find hex
  have hm : Nontrivial (V.obj m) := Nat.find_spec hex
  have hmN : m ≤ N := by
    obtain ⟨t, htN, ht⟩ := hexN
    exact (Nat.find_min' hex ht).trans htN
  have hbelow : ∀ t < m, Subsingleton (V.obj t) := fun t ht =>
    not_nontrivial_iff_subsingleton.1 (Nat.find_min hex ht)
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj m)
  by_cases hA : ∃ t, ∃ h : m ≤ t, (V.map (homOfLE h)).hom v = 0
  · -- the images of `v` die: `J = [m, M]` with `M` the last index where they survive
    let d := Nat.find hA
    obtain ⟨hmd, hd⟩ : ∃ h : m ≤ d, (V.map (homOfLE h)).hom v = 0 := Nat.find_spec hA
    have hdm : m ≠ d := by
      intro h
      apply hv
      have h2 := map_map_apply V hmd (h.symm.le) v
      rw [hd, map_zero] at h2
      exact (h2.trans (map_refl_apply V m v)).symm
    set M := d - 1 with hMdef
    have hmM : m ≤ M := by omega
    have hMd : M < d := by omega
    have hvM : (V.map (homOfLE hmM)).hom v ≠ 0 := fun h0 =>
      Nat.find_min hA hMd ⟨hmM, h0⟩
    let J : Set ℕ := Set.Icc m M
    have hJ : J.Nonempty ∧ J.OrdConnected := ⟨⟨m, le_rfl, hmM⟩, Set.ordConnected_Icc⟩
    refine ⟨J, hJ, m, hmN, ⟨le_rfl, hmM⟩, ?_⟩
    let g : ∀ t, V.obj t ⟶ V.obj M := fun t =>
      if h : t ≤ M then V.map (homOfLE h) else 0
    refine exists_split_of J hJ.2 ⟨le_rfl, hmM⟩ (fun t ht => ht.1) hbelow v ?_ g ?_ ?_
    · intro t hmt htJ
      have hdt : d ≤ t := by
        simp only [J, Set.mem_Icc, not_and, not_le] at htJ
        have := htJ hmt
        omega
      rw [← map_map_apply V hmd hdt, hd, map_zero]
    · intro s t hst hs ht
      simp only [g, dite_eq_left hs.2, dite_eq_left ht.2]
      exact map_comp_homOfLE V hst ht.2
    · simpa [g, dite_eq_left hmM] using hvM
  · -- the images of `v` survive: `J = [m, ∞)`
    simp only [not_exists] at hA
    let M := max m N
    have hNM : N ≤ M := le_max_right m N
    have hmM : m ≤ M := le_max_left m N
    have hiso : ∀ a b (hab : a ≤ b), M ≤ a → IsIso (V.map (homOfLE hab)) :=
      fun a b hab ha => isIso_map_of_le V hN (hNM.trans ha) b hab
    let J : Set ℕ := Set.Ici m
    have hJ : J.Nonempty ∧ J.OrdConnected := ⟨⟨m, Set.mem_Ici.2 le_rfl⟩, Set.ordConnected_Ici⟩
    refine ⟨J, hJ, m, hmN, Set.mem_Ici.2 le_rfl, ?_⟩
    let g : ∀ t, V.obj t ⟶ V.obj M := fun t =>
      if h : t ≤ M then V.map (homOfLE h)
      else
        haveI := hiso M t (lt_of_not_ge h).le le_rfl
        inv (V.map (homOfLE (lt_of_not_ge h).le))
    refine exists_split_of J hJ.2 (Set.mem_Ici.2 le_rfl) (fun t ht => Set.mem_Ici.1 ht) hbelow v
      ?_ g ?_ ?_
    · intro t hmt htJ
      exact absurd hmt htJ
    · intro s t hst _ _
      by_cases ht : t ≤ M
      · simp only [g, dite_eq_left ht, dite_eq_left (hst.trans ht)]
        exact map_comp_homOfLE V hst ht
      · have hMt : M ≤ t := (lt_of_not_ge ht).le
        have := hiso M t hMt le_rfl
        simp only [g, dite_eq_right ht]
        by_cases hs : s ≤ M
        · simp only [dite_eq_left hs]
          rw [IsIso.comp_inv_eq, map_comp_homOfLE]
        · have hMs : M ≤ s := (lt_of_not_ge hs).le
          have := hiso M s hMs le_rfl
          simp only [dite_eq_right hs]
          rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, map_comp_homOfLE]
    · simpa [g, dite_eq_left hmM] using hA M hmM

open Classical in
/-- Adding one summand to a decomposition, in any preadditive category. -/
private theorem decomp_step {C : Type*} [Category C] [Preadditive C] {ι : Type*} [Fintype ι]
    (F : Option ι → C) {V W : C}
    (ιs : ∀ i, F (some i) ⟶ W) (πs : ∀ i, W ⟶ F (some i))
    (hιπ : ∀ i j, ιs i ≫ πs j = if h : i = j then
      eqToHom (congrArg (fun i => F (some i)) h) else 0)
    (htot : ∑ i, πs i ≫ ιs i = 𝟙 W)
    (s : F none ⟶ V) (r : V ⟶ F none) (i : W ⟶ V) (p : V ⟶ W)
    (hsr : s ≫ r = 𝟙 _) (hip : i ≫ p = 𝟙 W) (hsp : s ≫ p = 0) (hir : i ≫ r = 0)
    (hsum : r ≫ s + p ≫ i = 𝟙 V) :
    ∃ (ιs' : ∀ o, F o ⟶ V) (πs' : ∀ o, V ⟶ F o),
      (∀ o o', ιs' o ≫ πs' o' = if h : o = o' then eqToHom (congrArg F h) else 0) ∧
      ∑ o, πs' o ≫ ιs' o = 𝟙 V := by
  classical
  refine ⟨fun o => Option.rec s (fun j => ιs j ≫ i) o,
    fun o => Option.rec r (fun j => p ≫ πs j) o, ?_, ?_⟩
  · rintro (_ | j) (_ | j')
    · simpa using hsr
    · simp [reassoc_of% hsp]
    · simp [hir]
    · simp only [Category.assoc, reassoc_of% hip, hιπ, Option.some.injEq]
  · rw [Fintype.sum_option]
    simp only
    rw [← hsum]
    congr 1
    calc ∑ j, (p ≫ πs j) ≫ ιs j ≫ i = p ≫ (∑ j, πs j ≫ ιs j) ≫ i := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = p ≫ i := by rw [htot, Category.id_comp]

private theorem decomp_of_subsingleton (V : ℕ ⥤ ModuleCat.{u} k)
    (h : ∀ t, Subsingleton (V.obj t)) : Decomp V := by
  refine ⟨PEmpty.{u + 1}, inferInstance, PEmpty.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, fun i => i.elim, ?_⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  ext t : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact Subsingleton.elim _ _

/-- The total dimension of `V` on `[0, N]`. -/
private noncomputable def size (N : ℕ) (V : ℕ ⥤ ModuleCat.{u} k) : ℕ :=
  ∑ t ∈ Finset.range (N + 1), Module.finrank k (V.obj t)

private theorem decomp_of_tame (N : ℕ) :
    ∀ (n : ℕ) (V : ℕ ⥤ ModuleCat.{u} k), size N V = n → (∀ t, FiniteDimensional k (V.obj t)) →
      (∀ t, N ≤ t → IsIso (V.map (homOfLE (Nat.le_succ t)))) → Decomp V := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hsize hfin hN
  by_cases hzero : ∀ t, Subsingleton (V.obj t)
  · exact decomp_of_subsingleton V hzero
  obtain ⟨J, hJ, m, hmN, hmJ, s, r, hsr⟩ := exists_split V hN hzero
  -- split the complementary idempotent
  let e : V ⟶ V := 𝟙 V - r ≫ s
  have he : e ≫ e = e := by
    simp only [e, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.assoc, reassoc_of% hsr]
    abel
  obtain ⟨W, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split V e he
  have hse : s ≫ e = 0 := by
    simp [e, Preadditive.comp_sub, reassoc_of% hsr]
  have her : e ≫ r = 0 := by
    simp [e, Preadditive.sub_comp, hsr]
  have hsp : s ≫ p = 0 := by
    calc s ≫ p = s ≫ (p ≫ i) ≫ p := by rw [Category.assoc, hip, Category.comp_id]
      _ = 0 := by rw [hpi, ← Category.assoc, hse, zero_comp]
  have hir : i ≫ r = 0 := by
    calc i ≫ r = i ≫ (p ≫ i) ≫ r := by rw [Category.assoc, reassoc_of% hip]
      _ = 0 := by rw [hpi, her, comp_zero]
  have hsum : r ≫ s + p ≫ i = 𝟙 V := by
    rw [hpi]
    simp only [e]
    abel
  -- pointwise consequences
  have hipt : ∀ t (y : W.obj t), (p.app t).hom ((i.app t).hom y) = y := by
    intro t y
    have := congrArg (fun φ => φ.hom y) (NatTrans.congr_app hip t)
    simpa using this
  have hinj : ∀ t, Function.Injective (i.app t).hom := fun t =>
    Function.LeftInverse.injective (hipt t)
  have hWfin : ∀ t, FiniteDimensional k (W.obj t) := fun t =>
    Module.Finite.of_injective (i.app t).hom (hinj t)
  have hWN : ∀ t, N ≤ t → IsIso (W.map (homOfLE (Nat.le_succ t))) := by
    intro t ht
    have := hN t ht
    refine ⟨⟨i.app (t + 1) ≫ inv (V.map (homOfLE (Nat.le_succ t))) ≫ p.app t, ?_, ?_⟩⟩
    · rw [← Category.assoc, i.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
        ← NatTrans.comp_app, hip, NatTrans.id_app]
    · rw [Category.assoc, Category.assoc, ← p.naturality, IsIso.inv_hom_id_assoc,
        ← NatTrans.comp_app, hip, NatTrans.id_app]
  have hle : ∀ t, Module.finrank k (W.obj t) ≤ Module.finrank k (V.obj t) := fun t =>
    LinearMap.finrank_le_finrank_of_injective (hinj t)
  have hlt : Module.finrank k (W.obj m) < Module.finrank k (V.obj m) := by
    refine lt_of_le_of_ne (hle m) fun heq => ?_
    have hsurj : Function.Surjective (i.app m).hom :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 (hinj m)
    obtain ⟨y, hy⟩ := hsurj ((s.app m).hom fun _ => 1)
    have h1 : (r.app m).hom ((s.app m).hom fun _ => 1) = fun _ => 1 := by
      have := congrArg (fun φ => φ.hom (fun _ => (1 : k))) (NatTrans.congr_app hsr m)
      simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id] at this
      exact this
    have h0 : (r.app m).hom ((i.app m).hom y) = 0 := by
      have := congrArg (fun φ => φ.hom y) (NatTrans.congr_app hir m)
      simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at this
      exact this
    rw [hy, h1] at h0
    exact one_ne_zero (congrFun h0 ⟨hmJ⟩)
  have hsize' : size N W < n := by
    rw [← hsize]
    exact Finset.sum_lt_sum (fun t _ => hle t) ⟨m, Finset.mem_range.2 (by omega), hlt⟩
  obtain ⟨ι, _, I, hI, ιs, πs, hιπ, htot⟩ := ih _ hsize' W rfl hWfin hWN
  let I' : Option ι → Set ℕ := fun o => Option.rec J I o
  have hI' : ∀ o, (I' o).Nonempty ∧ (I' o).OrdConnected := fun o =>
    Option.rec hJ hI o
  obtain ⟨ιs', πs', hιπ', htot'⟩ :=
    decomp_step (fun o => intervalModule k (I' o) (hI' o).2) ιs πs hιπ htot s r i p hsr hip hsp
      hir hsum
  refine ⟨Option ι, inferInstance, I', hI', ιs', πs', fun o o' => ?_, htot'⟩
  rw [hιπ' o o']
  congr

end NatDecomposition

open NatDecomposition in
/-- **Barcodes of tame persistence modules over $\mathbb{N}$ (Zomorodian–Carlsson)
(not read; unverified).** Let $k$ be
a field and $V$ a persistence module over $\mathbb{N}$ with values in $k$-vector spaces. If every
$V_n$ is finite-dimensional and the structure maps $V_n \to V_{n+1}$ are isomorphisms for all large
$n$, then $V$ is isomorphic to the direct sum of a finite family of interval modules $k_I$, each $I$
a nonempty order-connected subset of $\mathbb{N}$, that is, a set $\{m, \dots, n\}$ with
$m \le n$ or a ray $\{m, m + 1, \dots\}$.

Source: F. Chazal, V. de Silva, M. Glisse and S. Oudot, *The structure and stability of
persistence modules*, [Theorem 1.4(2), pp. 12–13](https://arxiv.org/pdf/1207.3674v3#page=12),
for interval decomposition over locally finite subsets of the real line with pointwise
finite-dimensional fibres. The finite number of summands under eventual invertibility on
the natural numbers is derived here. -/
theorem exists_iso_sigma_intervalModule_nat_of_tame (k : Type u) [Field k]
    (V : ℕ ⥤ ModuleCat.{u} k)
    (hV : ∀ n, FiniteDimensional k (V.obj n))
    (htame : ∃ N, ∀ n, N ≤ n → IsIso (V.map (homOfLE (Nat.le_succ n)))) :
    ∃ (ι : Type u) (_ : Finite ι) (I : ι → Set ℕ)
      (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected),
      Nonempty (V ≅ ∐ fun i => intervalModule k (I i) (hI i).2) := by
  obtain ⟨N, hN⟩ := htame
  obtain ⟨ι, _, I, hI, ιs, πs, hιπ, htot⟩ := decomp_of_tame N _ V rfl hV hN
  let b : Bicone fun i => intervalModule k (I i) (hI i).2 :=
    { pt := V, π := πs, ι := ιs, ι_π := hιπ }
  exact ⟨ι, inferInstance, I, hI,
    ⟨(isBilimitOfTotal b htot).isColimit.coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩

end MathlibExt.Topology.PersistenceModuleWanted
