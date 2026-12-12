/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.Contractible

/-!
# Singular chains with local coefficients

A local system assigns a group to each point, so restricting a simplex to a face can change the
coefficient group. Take the coproduct of the first-vertex fibres and use transport inside the
simplex on each summand. Transport is independent of the path inside the simplex; the resulting
simplicial abelian group gives a chain complex by the alternating face map construction.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1, p. 103,
  and §3.H, pp. 330–331. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits Convexity
open scoped Simplicial

universe u

noncomputable section

namespace LocalCoefficientSystem.SingularChains

private abbrev Δt (n : SimplexCategoryᵒᵖ) := StdSimplex ℝ (Fin (n.unop.len + 1))
private abbrev v₀ (n : SimplexCategoryᵒᵖ) : Δt n := StdSimplex.single 0

private instance simplexSimplyConnected (n : SimplexCategoryᵒᵖ) : SimplyConnectedSpace (Δt n) := by
  let ι := Fin (n.unop.len + 1)
  have : ContractibleSpace (Set.range (fun t : StdSimplex ℝ ι ↦ ⇑t.weights)) := by
    apply Convex.contractibleSpace _ (Set.range_nonempty _)
    rw [StdSimplex.range_toFun_comp_weights]
    refine (convex_iInter fun i ↦ convex_halfSpace_ge
      (LinearMap.proj i (R := ℝ) (φ := fun _ : ι ↦ ℝ)).isLinear 0).inter ?_
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using
      convex_hyperplane (∑ i : ι, LinearMap.proj i (R := ℝ) (φ := fun _ : ι ↦ ℝ)).isLinear 1
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.contractibleSpace
  infer_instance

variable {X : TopCat.{u}} (L : LocalCoefficientSystem.{u, u} ↑X)

private abbrev fibre {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj X).obj n) :=
  L.obj ⟨X.toSSetObjEquiv n σ (v₀ n)⟩

private abbrev route {n} (a b : Δt n) : Path.Homotopic.Quotient a b :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)

private def travel {n : SimplexCategoryᵒᵖ} (s : C(Δt n, X)) (a b : Δt n) :
    L.obj ⟨s a⟩ ⟶ L.obj ⟨s b⟩ :=
  (FundamentalGroupoid.map s ⋙ L).map (X := ⟨a⟩) (Y := ⟨b⟩) (route a b)

private lemma travel_self {n} (s : C(Δt n, X)) (a : Δt n) : travel L s a a = 𝟙 _ := by
  unfold travel
  rw [show route a a = 𝟙 (FundamentalGroupoid.mk a) from Subsingleton.elim ..]
  exact (FundamentalGroupoid.map s ⋙ L).map_id _

private lemma travel_trans {n} (s : C(Δt n, X)) (a b c : Δt n) :
    travel L s a b ≫ travel L s b c = travel L s a c := by
  refine ((FundamentalGroupoid.map s ⋙ L).map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩)
    (route a b) (route b c)).symm.trans ?_
  exact congrArg ((FundamentalGroupoid.map s ⋙ L).map (X := ⟨a⟩) (Y := ⟨c⟩))
    (Subsingleton.elim (α := Path.Homotopic.Quotient a c) _ _)

private lemma travel_precomp {n m} (s : C(Δt n, X)) (f : C(Δt m, Δt n)) (a b : Δt m) :
    travel L (s.comp f) a b = travel L s (f a) (f b) := by
  apply congrArg (L.map (X := ⟨s (f a)⟩) (Y := ⟨s (f b)⟩))
  change (route a b).map (s.comp f) = (route (f a) (f b)).map s
  rw [Path.Homotopic.Quotient.map_comp]
  exact congrArg (·.map s) (Subsingleton.elim (α := Path.Homotopic.Quotient (f a) (f b)) _ _)

private abbrev chains (n : SimplexCategoryᵒᵖ) :=
  ∐ fun σ : (TopCat.toSSet.obj X).obj n ↦ fibre L σ

private def push {n m} (f : C(Δt m, Δt n)) : chains L n ⟶ chains L m :=
  Sigma.desc fun σ ↦ travel L (X.toSSetObjEquiv n σ) (v₀ n) (f (v₀ m)) ≫
    Sigma.ι (fibre L) ((X.toSSetObjEquiv m).symm ((X.toSSetObjEquiv n σ).comp f))

set_option backward.isDefEq.respectTransparency false in
private lemma push_id (n : SimplexCategoryᵒᵖ) : push L (ContinuousMap.id (Δt n)) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro σ
  obtain ⟨s, rfl⟩ := (X.toSSetObjEquiv n).symm.surjective σ
  simp [push, travel_self]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma push_comp {n m k} (f : C(Δt m, Δt n)) (g : C(Δt k, Δt m)) :
    push L (f.comp g) = push L f ≫ push L g := by
  apply Sigma.hom_ext
  intro σ
  simp only [push, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc]
  change _ = travel L (X.toSSetObjEquiv n σ) _ _ ≫
    travel L ((X.toSSetObjEquiv n σ).comp f) _ _ ≫ _
  rw [travel_precomp, ← Category.assoc, travel_trans]
  rfl

private def induced {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : C(Δt m, Δt n) :=
  (SimplexCategory.toTop₀.map f.unop).hom

private def simplicialChains : SimplicialObject AddCommGrpCat.{u} where
  obj := chains L
  map f := push L (induced f)
  map_id n := by
    rw [← push_id L]
    exact congrArg (push L) (congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_id n.unop))
  map_comp f g := by
    rw [← push_comp]
    exact congrArg (push L) (congrArg TopCat.Hom.hom
      (SimplexCategory.toTop₀.map_comp g.unop f.unop))

/-- **Vertex of a singular simplex.** For a singular $n$-simplex $σ$ in a topological space
$X$ and $0 \le j \le n$, its $j$-th vertex is $σ(v_j)$, where $v_j$ has barycentric coordinate
$1$ in position $j$ and $0$ elsewhere.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 103 (vertices of the standard simplex), §3.H, p. 331. -/
@[expose] def vertexValue (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (j : Fin (n + 1)) : ↑X :=
  (X.toSSetObjEquiv _) σ (StdSimplex.single j)

/-- **A face with a first-vertex coefficient.** Let $L$ be a local system on $X$, $C$ a chain
complex of abelian groups, and let $ι_τ : L(τ(v_0)) \to C_m$ be given for every singular
$m$-simplex $τ$. For an $(n+1)$-simplex $σ$, its $i$-th face component maps $L(σ(v_0))$ into
$C_n$ using $ι$ for the face opposite $v_i$. When $i=0$ it first transports the coefficient to
$σ(v_1)$ along the image of a path from $v_0$ to $v_1$ in the simplex; otherwise it uses the
original coefficient. This component does not include the alternating sign.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, p. 331, for restriction to a face and the first-vertex convention in the
bundle model. -/
@[expose] def faceComponent (X : TopCat.{u}) (L : LocalCoefficientSystem.{u, u} ↑X)
    (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X n :=
  if hi : i = 0 then
    let γ := (PathConnectedSpace.somePath (StdSimplex.single (0 : Fin (n + 2)))
      (StdSimplex.single (1 : Fin (n + 2)))).map ((X.toSSetObjEquiv _) σ).continuous
    (L.transport (.mk γ)).hom ≫ eqToHom (congrArg (fun x : ↑X ↦ L.obj ⟨x⟩) (by
      change vertexValue X σ 1 = vertexValue X (((TopCat.toSSet.obj X).δ 0) σ) 0
      simp [vertexValue, StdSimplex.map_single])) ≫ ι n (((TopCat.toSSet.obj X).δ 0) σ)
  else
    eqToHom (congrArg (fun x : ↑X ↦ L.obj ⟨x⟩) (by
      simp [vertexValue, StdSimplex.map_single, hi])) ≫ ι n (((TopCat.toSSet.obj X).δ i) σ)

/-- **Singular chain complex with local coefficients.** For a local system $L$ of abelian groups
on $X$, the group of $n$-chains is the direct sum of $L(σ(v_0))$ over the singular $n$-simplices
$σ$. Its differential is the alternating sum of the face maps: the face omitting the first
vertex transports its coefficient to the next vertex, and all other faces keep the coefficient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, pp. 330–331, for chains with coefficients in a bundle of abelian groups. -/
def _root_.LocalCoefficientSystem.singularChainComplex : ChainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (simplicialChains L)

private abbrev incl (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    L.obj ⟨vertexValue X σ 0⟩ ⟶ L.singularChainComplex.X n := Sigma.ι (fibre L) σ

private lemma travel_congr_right {n} (s : C(Δt n, X)) (a b c : Δt n) (h : b = c) :
    travel L s a b ≫ eqToHom (congrArg (fun t ↦ L.obj ⟨s t⟩) h) = travel L s a c := by
  subst c
  simp

set_option backward.isDefEq.respectTransparency false in
private lemma incl_face {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    incl L (n + 1) σ ≫ (simplicialChains L).δ i =
      faceComponent X L L.singularChainComplex (incl L) n σ i := by
  let s := X.toSSetObjEquiv _ σ
  let a : Δt (Opposite.op ⦋n + 1⦌) := StdSimplex.single 0
  let b := induced (SimplexCategory.δ i).op (v₀ (Opposite.op ⦋n⦌))
  change Sigma.ι _ σ ≫ Sigma.desc _ = _
  rw [Sigma.ι_comp_desc]
  change travel L s a b ≫ incl L n ((TopCat.toSSet.obj X).δ i σ) = _
  by_cases hi : i = 0
  · subst i
    simp only [faceComponent]
    rw [← Category.assoc]
    congr 1
    apply (travel_congr_right L s a (StdSimplex.single 1) b _).symm
    change StdSimplex.single 1 = StdSimplex.map (0 : Fin (n + 2)).succAbove (StdSimplex.single 0)
    simp
  · simp only [faceComponent, dite_eq_right hi]
    congr 1
    have hab : a = b := by
      change StdSimplex.single 0 = StdSimplex.map i.succAbove (StdSimplex.single 0)
      simp [hi]
    rw [← travel_congr_right L s a a b hab, travel_self, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma incl_d (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    incl L (n + 1) σ ≫ L.singularChainComplex.d (n + 1) n =
    ∑ i : Fin (n + 2), (-1) ^ i.val • faceComponent X L L.singularChainComplex (incl L) n σ i := by
  change _ ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj (simplicialChains L)).d _ _ = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, incl_face]

set_option backward.isDefEq.respectTransparency false in
/-- **Constant coefficients.** For a space $X$ and an abelian group $A$, the singular chain
complex of the constant local system with fibre $A$ is isomorphic to the ordinary singular
chain complex of $X$ with coefficients in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, p. 331 (the product bundle). -/
def _root_.LocalCoefficientSystem.singularChainComplexConstantIso (A : AddCommGrpCat.{u}) :
    (LocalCoefficientSystem.constant (X := ↑X) A).singularChainComplex ≅
      ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj X :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (NatIso.ofComponents (F := simplicialChains (X := X) (LocalCoefficientSystem.constant A))
      (G := TopCat.toSSet.obj X ⋙ sigmaConst.obj A) (fun _ ↦ Iso.refl _) (by
        intro n m f
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        apply Sigma.hom_ext
        intro σ
        change Sigma.ι _ σ ≫ Sigma.desc _ = Sigma.ι _ σ ≫ Sigma.map' _ _
        simp only [Sigma.ι_comp_desc, Sigma.ι_comp_map']
        rfl))

end LocalCoefficientSystem.SingularChains

namespace MathlibExt.Topology.SingularHomologyWithLocalCoefficientsWanted

open LocalCoefficientSystem.SingularChains

/-- **Singular homology with local coefficients.** For a local system of abelian groups $L$ on
$X$ and a natural number $n$, take the degree-$n$ homology of a chain complex whose group of
$m$-chains is the coproduct of the fibres $L(σ(v_0))$ over the singular $m$-simplices $σ$.
The differential on each summand is the alternating sum of its face maps. Omitting vertex
zero transports the coefficient from $σ(v_0)$ to $σ(v_1)$ along the image of a path in the
simplex; omitting any other vertex preserves the coefficient. For a constant system of fibre
$A$, the complex is isomorphic to the ordinary singular chain complex with coefficients in $A$.

Here $L$ is a functor from the fundamental groupoid of $X$ to abelian groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, pp. 330–331, for singular homology with coefficients in a bundle of abelian
groups. -/
def singularHomologyWithLocalCoefficients (X : TopCat.{u})
    (L : LocalCoefficientSystem.{u, u} ↑X) (n : ℕ) :
    { H : AddCommGrpCat.{u} //
      ∃ C : ChainComplex AddCommGrpCat.{u} ℕ,
      ∃ ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
          L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m,
      (∀ m, Nonempty (IsColimit (Cofan.mk _ (ι m)))) ∧
      (∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m + 1⦌),
        ι (m + 1) σ ≫ C.d (m + 1) m =
          ∑ i : Fin (m + 2), (-1) ^ i.val • faceComponent X L C ι m σ i) ∧
      (∀ (A : AddCommGrpCat.{u}) (_ : L = LocalCoefficientSystem.constant A),
        Nonempty
          (C ≅ ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj X)) ∧
      H = C.homology n } := by
  refine ⟨L.singularChainComplex.homology n, L.singularChainComplex, incl L, ?_,
    incl_d L, ?_, rfl⟩
  · intro m
    exact ⟨coproductIsCoproduct _⟩
  · rintro A rfl
    exact ⟨LocalCoefficientSystem.singularChainComplexConstantIso A⟩

end MathlibExt.Topology.SingularHomologyWithLocalCoefficientsWanted
