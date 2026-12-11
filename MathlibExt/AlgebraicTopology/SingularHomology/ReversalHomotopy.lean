/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Reversal
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.Functor
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# A natural homotopy from signed reversal to the identity

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.11, pp. 210–212. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Convexity
open scoped Simplicial

universe w v u

namespace AlgebraicTopology.SingularReversal

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

private abbrev chains := (singularChainComplexFunctor.{w} C).obj R

-- Contract the simplex to a point, not its chain complex to zero: the point has nonzero H₀.
private def pointEquiv (X : TopCat.{w}) [ContractibleSpace X] :
    HomotopyEquiv ((chains R).obj X) ((chains R).obj (TopCat.of PUnit.{w+1})) := by
  let e := (ContractibleSpace.hequiv (X := X) (Y := PUnit.{w+1})).some
  let a : X ⟶ TopCat.of PUnit := TopCat.ofHom e.toFun
  let b : TopCat.of PUnit ⟶ X := TopCat.ofHom e.invFun
  refine ⟨(chains R).map a, (chains R).map b, ?_, ?_⟩
  · have h : TopCat.Homotopy (a ≫ b) (𝟙 X) := e.left_inv.some
    rw [← (chains R).map_comp, ← (chains R).map_id]
    exact h.singularChainComplexFunctorObjMap R
  · have h : TopCat.Homotopy (b ≫ a) (𝟙 _) := e.right_inv.some
    rw [← (chains R).map_comp, ← (chains R).map_id]
    exact h.singularChainComplexFunctorObjMap R

private lemma fill_cycle (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ)
    (z : R ⟶ ((chains R).obj X).X (n + 1)) (hz : z ≫ ((chains R).obj X).d _ n = 0) :
    ∃ b : R ⟶ ((chains R).obj X).X (n + 2), b ≫ ((chains R).obj X).d _ (n + 1) = z := by
  have := hasCoproducts_shrink.{0, w} (C := C)
  have : HasZeroObject C := ⟨_, initialIsInitial.isZero⟩
  let P := TopCat.of PUnit.{w+1}
  let e := ((pointEquiv R X).trans (.ofIso
    (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace C R P))).trans
    (ChainComplex.alternatingConstHomotopyEquiv _)
  let H := e.homotopyHomInvId.symm
  have hc := H.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hc
  have he : e.hom.f (n + 1) = 0 :=
    (isZero_single_obj_X (.down ℕ) 0 _ _ (Nat.succ_ne_zero n)).eq_of_tgt _ _
  refine ⟨z ≫ H.hom (n+1) (n+2), ?_⟩
  have hh := congrArg (fun m => z ≫ m) hc
  simpa only [HomologicalComplex.id_f, HomologicalComplex.comp_f, he, zero_comp, add_zero,
    Category.comp_id, Preadditive.comp_add, ← Category.assoc, hz, zero_add] using hh.symm

private instance instContractibleModel (n : ℕ) :
    ContractibleSpace (SimplexCategory.toTop.{w}.obj ⦋n⦌) := by
  let ι := Fin (n + 1)
  have : ContractibleSpace (Set.range (fun t : StdSimplex ℝ ι => ⇑t.weights)) :=
    MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights.contractibleSpace
      (Set.range_nonempty _)
  have : ContractibleSpace (SimplexCategory.toTop₀.obj ⦋n⦌) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.contractibleSpace
  exact (TopCat.uliftFunctorObjHomeo (SimplexCategory.toTop₀.obj ⦋n⦌)).symm.contractibleSpace

private def system : ChainComplex (TopCat.{w} ⥤ C) ℕ where
  X n := chains R ⋙ eval C (.down ℕ) n
  d i j := Functor.whiskerLeft (chains R) (dNatTrans C (.down ℕ) i j)
  shape i j h := by ext X; exact ((chains R).obj X).shape i j h
  d_comp_d' i j k _ _ := by ext X; exact ((chains R).obj X).d_comp_d i j k

-- One universal positive-degree cycle on the model simplex determines the natural cycle.
private lemma fill_natural (n : ℕ) (z : (system R).X (n + 1) ⟶ (system R).X (n + 1))
    (hz : z ≫ (system R).d _ n = 0) :
    ∃ b : (system R).X (n + 1) ⟶ (system R).X (n + 2), b ≫ (system R).d _ (n + 1) = z := by
  let j := singularChainComplexFunctorAdjunction.{w} C (n + 1)
  let t := (j.homEquiv R ((system R).X (n + 1))) z
  have ht : t ≫ ((chains R).obj (SimplexCategory.toTop.obj ⦋n + 1⦌)).d _ n = 0 := by
    let D := SimplexCategory.toTop.{w}.obj ⦋n + 1⦌
    let u : R ⟶ ((system R).X (n + 1)).obj D := j.unit.app R
    have h := congr_app hz D
    change z.app D ≫ ((system R).d _ n).app D = 0 at h
    change (u ≫ z.app D) ≫ ((system R).d _ n).app D = 0
    rw [Category.assoc, h, comp_zero]
  obtain ⟨b, hb⟩ := fill_cycle R _ n t ht
  let L := (evaluation TopCat.{w} C).obj (SimplexCategory.toTop.obj ⦋n + 1⦌)
  let B : R ⟶ L.obj ((system R).X (n + 2)) := b
  let g := (j.homEquiv R ((system R).X (n + 2))).symm B
  refine ⟨g, (j.homEquiv R _).injective ?_⟩
  refine (j.homEquiv_naturality_right g ((system R).d _ _)).trans ?_
  have hg : (j.homEquiv R _) g = B := Equiv.apply_symm_apply _ _
  rw [hg]; exact hb

private def reversal : system R ⟶ system R where
  f n := Functor.whiskerRight (chainMap R) (eval C (.down ℕ) n)
  comm' i j _ := by ext X; exact ((chainMap R).app X).comm i j

private def nullHomotopy (e : system R ⟶ system R) (h₀ : e.f 0 = 0) : Homotopy e 0 := by
  have h₁ := fill_natural R 0 (e.f 1) (by rw [e.comm, h₀, comp_zero])
  refine Homotopy.mkInductive e 0 (by rw [h₀, zero_comp]) h₁.choose
    (by rw [comp_zero, zero_add, h₁.choose_spec]) ?_
  rintro n ⟨p, q, h⟩
  let L := system R
  let z := e.f (n + 2) - L.d (n + 2) (n + 1) ≫ q
  have hz : z ≫ L.d (n + 2) (n + 1) = 0 := by
    dsimp only [z]
    rw [Preadditive.sub_comp, e.comm, Category.assoc, h, Preadditive.comp_add,
      L.d_comp_d_assoc, zero_comp, zero_add, sub_self]
  have H := fill_natural R (n + 1) z hz
  refine ⟨H.choose, ?_⟩
  rw [H.choose_spec]; dsimp only [z, L]; abel

private def systemHomotopy : Homotopy (reversal R) (𝟙 _) :=
  Homotopy.equivSubZero.symm (nullHomotopy R _ (by
    apply NatTrans.ext; funext X
    exact sub_eq_zero.mpr (chainMap_f_zero R X)))

/-- **Signed vertex reversal is chain homotopic to the identity.**
For every space $X$, there is a chain homotopy from signed vertex reversal on the singular
chains of $X$ to the identity. In degree $n$, reversal multiplies the simplex with the reversed
vertex order by $(-1)^{n(n+1)/2}$. This holds for coefficients in a preadditive category
admitting the coproducts indexed by the simplices.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–212, for integral singular chains.
The construction for preadditive coefficients by filling cycles on simplices is derived here. -/
def homotopy (X : TopCat.{w}) : Homotopy ((chainMap R).app X) (𝟙 _) :=
  ((evaluation _ _).obj X).mapHomotopy (systemHomotopy R)

theorem homotopy_zero (X : TopCat.{w}) : (homotopy R X).hom 0 1 = 0 := by
  change ((systemHomotopy R).hom 0 1).app X = 0
  have h : (systemHomotopy R).hom 0 1 = 0 := by
    simp [systemHomotopy, Homotopy.equivSubZero, nullHomotopy, Homotopy.mkInductive,
      Homotopy.mkInductiveAux₂]
  rw [h]; rfl

/-- **Naturality of the reversal homotopy in the space.**
Let $P_X$ denote the chosen homotopy from signed reversal to the identity on the singular
chains of $X$, with coefficients in a preadditive category admitting the required coproducts.
For any continuous $f:X\to Y$, applying $P_Y$ after the chain map of $f$ equals applying that
chain map after $P_X$, component by component.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 211–212, for an integral chain homotopy on
singular simplices. Naturality of the chosen model-simplex fillings is derived here. -/
@[reassoc] theorem homotopy_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (i j : ℕ) :
    (((singularChainComplexFunctor C).obj R).map f).f i ≫ (homotopy R Y).hom i j =
      (homotopy R X).hom i j ≫ (((singularChainComplexFunctor C).obj R).map f).f j :=
  ((systemHomotopy R).hom i j).naturality f

end AlgebraicTopology.SingularReversal
