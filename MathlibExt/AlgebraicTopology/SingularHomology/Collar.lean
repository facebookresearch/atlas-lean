/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.HomotopyInvariance
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Relative singular homology after removing a collared subspace

A collar is supplied, not constructed. Two inclusions of pairs lead to the common pair
consisting of the original space and the whole collar neighborhood. Both induce isomorphisms.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3, p. 253,
  the paragraph after Proposition 3.42 and before Theorem 3.43. Page numbers are printed pages.
-/

public noncomputable section

open CategoryTheory Set Topology ContinuousMap

universe u

namespace AlgebraicTopology.CollarHomology

variable {X : TopCat.{u}} {B : Set X} {r : ℝ}

/-- **Topological collar data for a subspace.** A collar of width $r>0$ on $B\subset X$
is an open embedding $B\times[0,r)\to X$ that sends $(b,0)$ to $b$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, for a collar of the boundary of a manifold with interval $[0,1)$.
The arbitrary-subspace and variable-width formulation is used here. -/
structure Collar (B : Set X) (r : ℝ) where
  pos : 0 < r
  chart : B × Ico (0 : ℝ) r → X
  openEmbedding : IsOpenEmbedding chart
  anchor (b : B) : chart (b, ⟨0, le_rfl, pos⟩) = b.val

variable (c : Collar B r)

abbrev Collar.neighborhood := range c.chart

lemma boundary_subset : B ⊆ c.neighborhood := fun b hb =>
  ⟨(⟨b, hb⟩, ⟨0, le_rfl, c.pos⟩), c.anchor ⟨b, hb⟩⟩

private abbrev posIncl := Prod.map (id : B → B)
  (Set.inclusion (Ioo_subset_Ico_self : Ioo (0 : ℝ) r ⊆ Ico 0 r))

private def posChart (p : B × Ioo (0 : ℝ) r) := c.chart (posIncl p)

private lemma pos_not_mem (p : B × Ioo (0 : ℝ) r) : posChart c p ∉ B := by
  intro h
  have eq := c.openEmbedding.injective (c.anchor (⟨posChart c p, h⟩ : B))
  have h₀ := congrArg (fun w : B × Ico (0 : ℝ) r => w.2.val) eq
  exact p.2.property.1.ne' h₀.symm

private lemma pos_open : IsOpenEmbedding (posChart c) :=
  c.openEmbedding.comp (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion Ioo_subset_Ico_self
    (isOpen_Ioo.preimage continuous_subtype_val)))

private lemma pos_range : range (posChart c) = c.neighborhood ∩ Bᶜ := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨mem_range_self _, pos_not_mem c p⟩
  · rintro ⟨⟨⟨b, t⟩, rfl⟩, hx⟩
    have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he => hx (by
      have eq : t = ⟨0, le_rfl, c.pos⟩ := Subtype.ext he.symm
      rw [eq, c.anchor]; exact b.property))
    exact ⟨(b, ⟨t.val, ht, t.property.2⟩), rfl⟩

def positiveInclusion : TopCat.of (B × Ioo (0 : ℝ) r) ⟶ TopCat.of ↥(Bᶜ) :=
  TopCat.ofHom ⟨fun p => ⟨posChart c p, pos_not_mem c p⟩, (pos_open c).continuous.subtype_mk _⟩

lemma isEmbedding_positiveInclusion : IsEmbedding (positiveInclusion c) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp (pos_open c).isEmbedding

-- The marked space is literally the positive cylinder, embedded in the complement of B.
@[expose] def positivePair : TopPair.{u} :=
  TopPair.of (positiveInclusion c) (isEmbedding_positiveInclusion c)

private def positiveExcisionIso : positivePair c ≅ TopPair.excisionSource X c.neighborhood Bᶜ :=
  MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo <|
    (pos_open c).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (pos_range c)))
    (Iso.refl _) (by ext; rfl)

abbrev enlarge : TopPair.ofSubset (X := X) B ⟶ TopPair.ofSubset (X := X) c.neighborhood :=
  TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (boundary_subset c)) rfl

def includePositive : positivePair c ⟶ TopPair.ofSubset (X := X) c.neighborhood :=
  (positiveExcisionIso c).hom ≫ TopPair.excisionHom X c.neighborhood Bᶜ

private def zeroSection : HomotopyEquiv B (B × Ico (0 : ℝ) r) where
  toFun := ⟨fun b => (b, ⟨0, le_rfl, c.pos⟩), continuous_id.prodMk continuous_const⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := .refl _
  right_inv := ⟨{
    toFun p := (p.2.1, ⟨p.1.val * p.2.2.val, mul_nonneg p.1.property.1 p.2.2.property.1,
      (mul_le_of_le_one_left p.2.2.property.1 p.1.property.2).trans_lt p.2.2.property.2⟩)
    continuous_toFun := by fun_prop
    map_zero_left p := Prod.ext rfl (Subtype.ext (zero_mul _))
    map_one_left p := Prod.ext rfl (Subtype.ext (one_mul _)) }⟩

private lemma enlarge_iso (G : AddCommGrpCat.{u}) (n : ℤ) :
    IsIso ((relativeSingularHomologyIntFunctor _ G n).map (enlarge c)) := by
  let H := singularHomologyIntData _ G
  let e := (zeroSection c).trans c.openEmbedding.isEmbedding.toHomeomorph.toHomotopyEquiv
  have he : (TopCat.ofHom (X := TopCat.of B) (Y := TopCat.of c.neighborhood) e.toFun) =
      TopPair.Hom.snd (enlarge c) := by ext b; exact c.anchor b
  let (j : ℤ) : IsIso ((H.H j).map (TopPair.Hom.snd (enlarge c))) := by
    rw [← he]
    exact (H.absoluteIsoOfHomotopyEquiv (X := TopCat.of B) (Y := TopCat.of c.neighborhood)
      e j).isIso_hom
  let (j : ℤ) : IsIso ((H.H j).map (TopPair.Hom.fst (enlarge c))) := by
    change IsIso ((H.H j).map (𝟙 X)); infer_instance
  exact TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps H n (enlarge c)

private lemma positive_iso (hB : IsClosed B) (G : AddCommGrpCat.{u}) (n : ℤ) :
    IsIso ((relativeSingularHomologyIntFunctor _ G n).map (includePositive c)) := by
  let F := relativeSingularHomologyIntFunctor _ G n
  let k := TopPair.excisionHom X c.neighborhood Bᶜ
  have cover : (univ : Set X) ⊆ interior c.neighborhood ∪ interior Bᶜ := by
    rw [c.openEmbedding.isOpen_range.interior_eq, hB.isOpen_compl.interior_eq]
    intro x _; by_cases h : x ∈ B
    · exact Or.inl (boundary_subset c h)
    · exact Or.inr h
  have : IsIso (F.map k) := TopPair.HomologyTheoryData.IsExcisive.isIso_map_excision
    (E := singularHomologyIntData _ G) n X c.neighborhood Bᶜ cover
  change IsIso (F.map ((positiveExcisionIso c).hom ≫ k))
  erw [F.map_comp]
  exact ((F.mapIso (positiveExcisionIso c)) ≪≫ asIso (F.map k)).isIso_hom

/-- **Relative homology comparison for a supplied collar.** Let $B$ be a closed subspace of
$X$ with a collar of positive width $r$. In each integer degree and with abelian coefficients
$G$, the relative singular groups of $(X,B)$ and $(X\setminus B,B\times(0,r))$ are canonically
isomorphic. The positive cylinder is marked by its collar embedding into $X\setminus B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, paragraph before Theorem 3.43: the relative comparison for a
compact manifold with boundary and its boundary collar, with ring coefficients.
The result for any supplied collar of a closed subspace and abelian coefficients is derived here. -/
def comparison (hB : IsClosed B) (G : AddCommGrpCat.{u}) (n : ℤ) :
    (relativeSingularHomologyIntFunctor _ G n).obj (TopPair.ofSubset (X := X) B) ≅
      (relativeSingularHomologyIntFunctor _ G n).obj (positivePair c) := by
  let F := relativeSingularHomologyIntFunctor _ G n
  have := enlarge_iso c G n
  have := positive_iso c hB G n
  exact asIso (F.map (enlarge c)) ≪≫ (asIso (F.map (includePositive c))).symm

lemma comparison_hom_include (hB : IsClosed B) (G : AddCommGrpCat.{u}) (n : ℤ) :
    (comparison c hB G n).hom ≫ (relativeSingularHomologyIntFunctor _ G n).map (includePositive c) =
      (relativeSingularHomologyIntFunctor _ G n).map (enlarge c) := by
  let F := relativeSingularHomologyIntFunctor _ G n
  have := positive_iso c hB G n
  change (F.map (enlarge c) ≫ inv (F.map (includePositive c))) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private def projection : TopCat.of c.neighborhood ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun z => (c.openEmbedding.isEmbedding.toHomeomorph.symm z).1,
    continuous_fst.comp c.openEmbedding.isEmbedding.toHomeomorph.symm.continuous⟩

private lemma project_enlarge : TopPair.Hom.snd (enlarge c) ≫ projection c = 𝟙 _ := by
  apply TopCat.hom_ext; ext b
  have h : TopCat.Hom.hom (TopPair.Hom.snd (enlarge c)) b =
      c.openEmbedding.isEmbedding.toHomeomorph (b, ⟨0, le_rfl, c.pos⟩) :=
    Subtype.ext (c.anchor b).symm
  change (c.openEmbedding.isEmbedding.toHomeomorph.symm _).1.val = b.val
  exact congrArg (fun p : B × Ico (0 : ℝ) r => p.1.val) <|
    (congrArg c.openEmbedding.isEmbedding.toHomeomorph.symm h).trans
      (c.openEmbedding.isEmbedding.toHomeomorph.symm_apply_apply _)

private abbrev forgetHeight : TopCat.of (B × Ioo (0 : ℝ) r) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private lemma project_positive :
    TopPair.Hom.snd (includePositive c) ≫ projection c = forgetHeight := by
  apply TopCat.hom_ext; ext p
  change (c.openEmbedding.isEmbedding.toHomeomorph.symm
    (c.openEmbedding.isEmbedding.toHomeomorph (posIncl p))).1.val = p.1.val
  rw [Homeomorph.symm_apply_apply]; rfl

private lemma projected_boundary (H : TopPair.HomologyTheoryData.{u} AddCommGrpCat.{u})
    (n : ℤ) {D : TopPair.{u}} (k : D ⟶ TopPair.ofSubset c.neighborhood) :
    (H.Hₚ n).map k ≫ H.boundary n _ ≫ (H.H (n - 1)).map (projection c) =
      H.boundary n D ≫ (H.H (n - 1)).map (TopPair.Hom.snd k ≫ projection c) := by
  let A := H.H (n - 1)
  have h := (H.δ n (n - 1)).naturality k
  change (H.Hₚ n).map k ≫ H.boundary n _ = H.boundary n D ≫ A.map (TopPair.Hom.snd k) at h
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg (fun g => H.boundary n D ≫ g) (A.map_comp (TopPair.Hom.snd k) (projection c)).symm

/-- **Boundary of a class transported through a collar.** Under the relative collar comparison
for a closed subspace $B$ of $X$, take the connecting homomorphism into the homology of the
positive cylinder $B\times(0,r)$ and project to $B$. This gives the original connecting
homomorphism into the homology of $B$, with no change of sign.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, for the relative homology comparison at a boundary collar of a
compact manifold. The connecting-map identity for a supplied collar is derived here. -/
theorem comparison_boundary (hB : IsClosed B) (G : AddCommGrpCat.{u}) (n : ℤ) :
    let H := singularHomologyIntData _ G
    (comparison c hB G n).hom ≫ H.boundary n (positivePair c) ≫
      (H.H (n - 1)).map (TopCat.ofHom (X := TopCat.of (B × Ioo (0 : ℝ) r))
        (Y := TopCat.of B) ⟨Prod.fst, continuous_fst⟩) = H.boundary n (TopPair.ofSubset B) := by
  intro H
  let F := H.Hₚ n
  let A := H.H (n - 1)
  have hj := projected_boundary c H n (includePositive c)
  have he := projected_boundary c H n (enlarge c)
  rw [project_positive] at hj
  rw [project_enlarge] at he
  erw [(H.H (n - 1)).map_id (TopCat.of B)] at he
  have hd := he.trans (Category.comp_id _)
  change (comparison c hB G n).hom ≫ H.boundary n (positivePair c) ≫ A.map forgetHeight = _
  let k := H.boundary n (TopPair.ofSubset c.neighborhood) ≫ A.map (projection c)
  have hc := comparison_hom_include c hB G n
  change (comparison c hB G n).hom ≫ F.map (includePositive c) = F.map (enlarge c) at hc
  exact (congrArg (fun g => (comparison c hB G n).hom ≫ g) hj.symm).trans <|
    (Category.assoc _ (F.map (includePositive c)) k).symm.trans <|
    (congrArg (fun g => g ≫ k) hc).trans hd

-- Narrowing changes the domain of the collar, not its parametrization.
private abbrev shorten {s : ℝ} (hle : s ≤ r) : B × Ico (0 : ℝ) s → B × Ico (0 : ℝ) r :=
  Prod.map id (Set.inclusion (Ico_subset_Ico_right hle))

def Collar.trim {s : ℝ} (hs : 0 < s) (hle : s ≤ r) : Collar B s where
  pos := hs
  chart := c.chart ∘ shorten hle
  openEmbedding := c.openEmbedding.comp <| IsOpenEmbedding.id.prodMap <|
    IsOpenEmbedding.inclusion _ (by
      have eq : (Subtype.val : Ico (0 : ℝ) r → ℝ) ⁻¹' Ico 0 s = {t | t.val < s} := by
        ext t; exact ⟨fun h => h.2, fun h => ⟨t.property.1, h⟩⟩
      rw [eq]; exact isOpen_lt continuous_subtype_val continuous_const)
  anchor := c.anchor

lemma trim_chart {s : ℝ} (hs : 0 < s) (hle : s ≤ r) (b : B) (t : Ico (0 : ℝ) s) :
    (c.trim hs hle).chart (b, t) =
      c.chart (b, ⟨t.val, t.property.1, t.property.2.trans_le hle⟩) := by rfl

private abbrev trimSubset {s : ℝ} (hs : 0 < s) (hle : s ≤ r) :
    (c.trim hs hle).neighborhood ⊆ c.neighborhood :=
  range_comp_subset_range (shorten (B := B) hle) c.chart

-- Map of interior pairs given by the inclusion of the two positive cylinders.
def widen {s : ℝ} (hs : 0 < s) (hle : s ≤ r) : positivePair (c.trim hs hle) ⟶ positivePair c :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (X := TopCat.of (B × Ioo (0 : ℝ) s))
    (Y := TopCat.of (B × Ioo (0 : ℝ) r))
    ⟨Prod.map id (Set.inclusion (Ioo_subset_Ioo_right hle)),
      continuous_id.prodMap (continuous_inclusion _)⟩) rfl

lemma comparison_trim {s : ℝ} (hs : 0 < s) (hle : s ≤ r) (hB : IsClosed B)
    (G : AddCommGrpCat.{u}) (n : ℤ) : (comparison (c.trim hs hle) hB G n).hom ≫
      (relativeSingularHomologyIntFunctor _ G n).map (widen c hs hle) =
        (comparison c hB G n).hom := by
  let d := c.trim hs hle
  let F := relativeSingularHomologyIntFunctor _ G n
  let j : TopPair.ofSubset (X := X) d.neighborhood ⟶ TopPair.ofSubset c.neighborhood :=
    TopPair.ofHom (𝟙 _) (TopCat.subspaceInclOfSubset (trimSubset c hs hle)) rfl
  have h₁ : widen c hs hle ≫ includePositive c = includePositive d ≫ j := by ext <;> rfl
  have h₂ : enlarge d ≫ j = enlarge c := by ext <;> rfl
  have eq₁ := congrArg F.map h₁
  simp only [Functor.map_comp] at eq₁
  have := positive_iso c hB G n
  apply (cancel_mono (F.map (includePositive c))).mp
  change ((comparison d hB G n).hom ≫ F.map (widen c hs hle)) ≫ _ = _
  rw [Category.assoc, eq₁, ← Category.assoc, comparison_hom_include, comparison_hom_include]
  exact (F.map_comp (enlarge d) j).symm.trans (congrArg F.map h₂)

lemma exists_trim_avoiding {x : X} (hx : x ∉ B) :
    ∃ (s : ℝ) (hs : 0 < s) (hle : s ≤ r), x ∉ (c.trim hs hle).neighborhood := by
  by_cases h : x ∈ c.neighborhood
  · obtain ⟨⟨b, t⟩, rfl⟩ := h
    have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he => hx (by
      have eq : t = ⟨0, le_rfl, c.pos⟩ := Subtype.ext he.symm
      rw [eq, c.anchor]; exact b.property))
    refine ⟨t.val, ht, t.property.2.le, ?_⟩
    rintro ⟨⟨a, u⟩, hu⟩
    have eq := c.openEmbedding.injective hu
    exact u.property.2.ne (congrArg (fun p : B × Ico (0 : ℝ) r => p.2.val) eq)
  · exact ⟨r, c.pos, le_rfl, fun hm => h (trimSubset c c.pos le_rfl hm)⟩

end AlgebraicTopology.CollarHomology
