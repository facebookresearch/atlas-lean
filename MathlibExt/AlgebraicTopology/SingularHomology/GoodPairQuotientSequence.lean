/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.GoodPairReduced
public import MathlibExt.AlgebraicTopology.SingularHomology.ReducedPairSequence

/-!
# The exact homology sequence of a good pair and its quotient

The quotient map induces the second arrow in the reduced sequence. This identification uses
naturality twice: for the inclusion of reduced homology and for the map to relative homology.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Theorem 2.13,
  p. 114, and Proposition 2.22, p. 124. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Set Topology

namespace AlgebraicTopology

local notation "Zc" => AddCommGrpCat.of ℤ
local notation "RH" => reducedSingularHomologyFunctor AddCommGrpCat Zc
local notation "ιr" => reducedSingularHomologyι AddCommGrpCat Zc
local notation "relH" => relativeSingularHomologyFunctor AddCommGrpCat Zc
local notation "jH" => singularHomologyPairQuotientMap AddCommGrpCat Zc

variable {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A))

private noncomputable def quotientToRelative (n : ℕ) :
    (RH n).obj Y ⟶ (relH n).obj (TopPair.ofSubset A) := by
  let f := TopPair.ofSubsetHom q (mapsTo_image q A)
  have : IsIso ((relH n).map f) :=
    isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair n q hq hA hker
  exact ((ιr n).app Y ≫ jH (TopPair.ofSubset (q '' A)) n) ≫ inv ((relH n).map f)

private theorem isIso_quotientToRelative (n : ℕ) : IsIso (quotientToRelative q hq hA hker n) := by
  obtain ⟨_, s, hs, _⟩ := relativeSingularHomology_goodPair_quotient n q hq hA hker
  have : IsIso ((ιr n).app Y ≫ jH (TopPair.ofSubset (q '' A)) n) := hs ▸ s.isIso_inv
  unfold quotientToRelative
  infer_instance

private theorem map_comp_quotientToRelative (n : ℕ) :
    (RH n).map q ≫ quotientToRelative q hq hA hker n =
      (ιr n).app X ≫ jH (TopPair.ofSubset A) n := by
  let P := TopPair.ofSubset A
  let Q := TopPair.ofSubset (q '' A)
  let f : P ⟶ Q := TopPair.ofSubsetHom q (mapsTo_image q A)
  let t := (relH n).map f
  have : IsIso t := isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair n q hq hA hker
  have hj : jH P n ≫ t = ((singularHomologyFunctor _ n).obj Zc).map q ≫ jH Q n :=
    singularHomologyPairQuotientMap_naturality _ Zc n f
  -- Paste the reduced-inclusion square and the relative-quotient square.
  have paste {U V W U' V' W' : AddCommGrpCat} (u : U ⟶ V) (v : V ⟶ W)
      (u' : U' ⟶ V') (v' : V' ⟶ W') (a : U ⟶ U') (b : V ⟶ V') (e : W ≅ W')
      (h₁ : a ≫ u' = u ≫ b) (h₂ : v ≫ e.hom = b ≫ v') :
      a ≫ (u' ≫ v') ≫ e.inv = u ≫ v := by
    calc
      _ = (a ≫ u') ≫ v' ≫ e.inv := by simp
      _ = u ≫ b ≫ v' ≫ e.inv := by rw [h₁, Category.assoc]
      _ = u ≫ v ≫ e.hom ≫ e.inv := by rw [reassoc_of% h₂]
      _ = _ := by simp
  exact paste _ _ _ _ _ _ (asIso t) ((ιr n).naturality q) hj

/-- **Boundary map for the quotient of a good pair.** Let $A$ be nonempty and closed in $X$
with a neighborhood deforming onto $A$ relative to $A$. Let $q:X\to Y$ be a quotient map
identifying two points exactly when they coincide or both lie in $A$. For each $n\ge 0$, the
connecting map $\widetilde H_{n+1}(Y)\to\widetilde H_n(A)$ with integer coefficients is the
composite from reduced homology into $H_{n+1}(Y,q(A))$, through the inverse of the relative
isomorphism induced by $q$, and then through the reduced boundary of $(X,A)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Theorem 2.13, p. 114, and Proposition 2.22, p. 124. -/
noncomputable def goodPairQuotientBoundary (n : ℕ) :
    (RH (n + 1)).obj Y ⟶ (RH n).obj (TopPair.ofSubset A).snd :=
  quotientToRelative q hq hA hker (n + 1) ≫ reducedRelativeSingularBoundary (TopPair.ofSubset A) n

private theorem exact_of_vertical_isos {A B C A' B' C' : AddCommGrpCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (f' : A' ⟶ B') (g' : B' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') [IsIso a] [IsIso b] [IsIso c]
    (h₁ : a ≫ f' = f ≫ b) (h₂ : b ≫ g' = g ≫ c) (he : Function.Exact f' g') :
    Function.Exact f g :=
  (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
    f.hom g.hom f'.hom g'.hom a.hom b.hom c.hom
    (congrArg (fun k => k.hom) h₁) (congrArg (fun k => k.hom) h₂)
    (ConcreteCategory.bijective_of_isIso a).2 (ConcreteCategory.bijective_of_isIso b)
    (ConcreteCategory.bijective_of_isIso c).1).mpr he

/-- **Reduced homology sequence of a good pair and its quotient.** Suppose that $A$ is a
nonempty closed subspace of $X$ and a deformation retract of a neighborhood in $X$. Let
$i:A\hookrightarrow X$ be inclusion and $q:X\to Y$ a quotient map collapsing $A$ to a
point and making no other identifications. With integral coefficients, the sequence

$$
\cdots\to\widetilde H_n(A)\xrightarrow{i_*}\widetilde H_n(X)\xrightarrow{q_*}
\widetilde H_n(Y)\xrightarrow{\partial}\widetilde H_{n-1}(A)\to\cdots
$$

is exact and ends in $\widetilde H_0(X)\to\widetilde H_0(Y)\to 0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Theorem 2.13, p. 114. -/
theorem goodPairQuotient_exact :
    let i (n : ℕ) := (RH n).map (TopPair.ofSubset A).map
    let j (n : ℕ) := (RH n).map q
    let δ (n : ℕ) := goodPairQuotientBoundary q hq hA hker n
    (∀ n, Function.Exact (i n) (j n)) ∧ (∀ n, Function.Exact (j (n + 1)) (δ n)) ∧
      (∀ n, Function.Exact (δ n) (i n)) ∧ Function.Surjective (j 0) := by
  intro i j δ
  let P := TopPair.ofSubset A
  let p (n : ℕ) := (ιr n).app X ≫ jH P n
  let d (n : ℕ) := reducedRelativeSingularBoundary P n
  let t := quotientToRelative q hq hA hker
  have ht (n : ℕ) : IsIso (t n) := isIso_quotientToRelative q hq hA hker n
  have sq (n : ℕ) : j n ≫ t n = p n := map_comp_quotientToRelative q hq hA hker n
  obtain ⟨h₁, h₂, h₃, h₀⟩ := reducedSingularHomology_pair_exact P hA.1.to_subtype
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · exact exact_of_vertical_isos (i n) (j n) (i n) (p n) (𝟙 _) (𝟙 _) (t n)
      (by simp) ((Category.id_comp _).trans (sq n).symm) (h₁ n)
  · exact exact_of_vertical_isos (j (n + 1)) (δ n) (p (n + 1)) (d n)
      (𝟙 _) (t (n + 1)) (𝟙 _) ((Category.id_comp _).trans (sq _).symm)
      (Category.comp_id (δ n)).symm (h₂ n)
  · exact exact_of_vertical_isos (δ n) (i n) (d n) (i n) (t (n + 1)) (𝟙 _) (𝟙 _)
      (Category.comp_id (δ n)).symm (by simp) (h₃ n)
  · intro y
    obtain ⟨x, hx⟩ := h₀ (t 0 y)
    refine ⟨x, (ConcreteCategory.bijective_of_isIso (t 0)).1 ?_⟩
    exact (ConcreteCategory.congr_hom (sq 0) x).trans hx

end AlgebraicTopology
