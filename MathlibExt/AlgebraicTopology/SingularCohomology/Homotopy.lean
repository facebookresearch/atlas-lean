/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.Topology.Category.TopPair.HomotopyEquiv

/-!
# Homotopy invariance of relative singular cohomology

Precomposition with the relative singular prism lowers cochain degree by one. On a cocycle it
exhibits the difference of the two endpoint pullbacks as an explicit coboundary. We use the
chain homotopy convention `f - g`; the opposite sign convention uses the negative operator.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1, p. 201,
  “Homotopy Invariance”; §2.1, Theorem 2.10, pp. 111–113 (the prism operator).
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe u

namespace AlgebraicTopology

private abbrev chains : TopPair.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
  relativeSingularChainFunctor _ singularIntegralCoefficients.{u}

variable (G : AddCommGrpCat.{u}) {P Q : TopPair.{u}} {f g : P ⟶ Q}

/-- **Homotopic maps of pairs induce homotopic pullbacks on relative cochains.**
Let $G$ be an abelian group and $f,g:(X,A)\to(Y,B)$ continuous maps of topological pairs.
A homotopy from $f$ to $g$ through maps of pairs induces a cochain homotopy between the
pullbacks $f^*,g^*:C^*(Y,B;G)\to C^*(X,A;G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 201. -/
@[expose] def relativeSingularCochainHomotopy (F : TopPair.Homotopy f g) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    Homotopy (D.map f.op) (D.map g.op) := by
  intro K D
  let h : Homotopy (K.map f) (K.map g) :=
    relativeSingularChainMapHomotopy (C := AddCommGrpCat.{u}) singularIntegralCoefficients.{u} F
  let h' := h.mapHomCochainComplex G
  exact h'

@[simp]
theorem relativeSingularCochainHomotopy_apply (F : TopPair.Homotopy f g) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    ∀ φ : (K.obj Q).X (n + 1) ⟶ G,
      (relativeSingularCochainHomotopy G F).hom (n + 1) n φ =
        (relativeSingularChainMapHomotopy singularIntegralCoefficients F).hom n (n + 1) ≫ φ := by
  intro K φ
  rfl

/-- **The relative prism gives a primitive for the difference of cocycle pullbacks.**
Let $F$ be a homotopy between maps $f,g:(X,A)\to(Y,B)$ of topological pairs, and let $G$ be
an abelian group. For $n\ge0$ and a closed cochain $z\in C^{n+1}(Y,B;G)$, the difference
$f^*z-g^*z$ is the coboundary of the cochain in $C^n(X,A;G)$ obtained by evaluating $z$ on
the relative prism for $F$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 201, with the sign of the prism reversed to give $f^*-g^*$. -/
theorem relativeSingularCochainHomotopy_cocycle (F : TopPair.Homotopy f g) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    ∀ z : (D.obj (op Q)).X (n + 1), (D.obj (op Q)).d (n + 1) (n + 2) z = 0 →
      (D.map f.op).f (n + 1) z - (D.map g.op).f (n + 1) z =
        (D.obj (op P)).d n (n + 1) ((relativeSingularCochainHomotopy G F).hom (n + 1) n z) := by
  intro K D z hz
  let H := relativeSingularCochainHomotopy G F
  have e := H.comm (n + 1)
  rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at e
  have h := ConcreteCategory.congr_hom e z
  change (D.map f.op).f (n + 1) z =
    H.hom (n + 2) (n + 1) ((D.obj (op Q)).d _ _ z) + (D.obj (op P)).d _ _ (H.hom _ _ z) +
      (D.map g.op).f (n + 1) z at h
  rw [hz, map_zero, zero_add] at h
  exact sub_eq_iff_eq_add.mpr h

theorem relativeSingularCochainHomotopy_d_zero (F : TopPair.Homotopy f g) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    ∀ z : (D.obj (op Q)).X 0,
      (relativeSingularCochainHomotopy G F).hom 1 0 ((D.obj (op Q)).d 0 1 z) =
        (D.map f.op).f 0 z - (D.map g.op).f 0 z := by
  intro K D z
  let H := relativeSingularCochainHomotopy G F
  have e := H.comm 0
  rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero] at e
  exact (sub_eq_iff_eq_add.mpr (ConcreteCategory.congr_hom e z)).symm

@[simp]
theorem relativeSingularCochainHomotopy_zeroCocycle (F : TopPair.Homotopy f g) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    ∀ z : (D.obj (op Q)).X 0, (D.obj (op Q)).d 0 1 z = 0 → (D.map f.op).f 0 z =
      (D.map g.op).f 0 z := by
  intro K D z hz
  have e := relativeSingularCochainHomotopy_d_zero G F z
  rw [hz, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- **Relative singular cohomology is invariant under homotopies of pairs.**
Let $f,g:(X,A)\to(Y,B)$ be homotopic maps of topological pairs. For every abelian group $G$
and every $n\ge0$, the induced maps $f^*,g^*:H^n(Y,B;G)\to H^n(X,A;G)$ are equal.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 201. -/
theorem relativeSingularCohomology_map_eq_of_homotopy (F : TopPair.Homotopy f g) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let H := K.op ⋙ homCochainComplexFunctor _ G ⋙ homologyFunctor _ (.up ℕ) n
    H.map f.op = H.map g.op :=
  (relativeSingularCochainHomotopy G F).homologyMap_eq n

private def pairChainEquivalence (e : TopPair.HomotopyEquiv P Q) :
    HomotopyEquiv (chains.obj P) (chains.obj Q) where
  hom := chains.map e.hom
  inv := chains.map e.inv
  homotopyHomInvId := by
    rw [← Functor.map_comp, ← chains.map_id P]
    exact relativeSingularChainMapHomotopy _ e.homotopyHomInvId
  homotopyInvHomId := by
    rw [← Functor.map_comp, ← chains.map_id Q]
    exact relativeSingularChainMapHomotopy _ e.homotopyInvHomId

/-- **A homotopy equivalence of pairs gives cohomology isomorphisms natural in coefficients.**
Let $f:(X,A)\to(Y,B)$ be a homotopy equivalence of topological pairs. For every $n\ge0$ and
abelian group $G$, pullback gives an isomorphism $H^n(Y,B;G)\to H^n(X,A;G)$. These isomorphisms
commute with the maps induced by homomorphisms of coefficient groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 201, for fixed coefficients. The coefficient naturality is derived here. -/
def relativeSingularCohomologyHomotopyEquiv (e : TopPair.HomotopyEquiv P Q) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    homCochainComplexHomologyFunctor AddCommGrpCat (K.obj Q) n ≅
      homCochainComplexHomologyFunctor AddCommGrpCat (K.obj P) n :=
  HomologicalComplex.HomotopyEquiv.homCochainComplexHomologyNatIso (pairChainEquivalence e) n

@[simp]
theorem relativeSingularCohomologyHomotopyEquiv_hom_app (e : TopPair.HomotopyEquiv P Q) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    (relativeSingularCohomologyHomotopyEquiv e n).hom.app G =
      homologyMap ((homCochainComplexFunctor _ G).map (K.map e.hom).op) n := by
  rfl

private theorem chainMap_eq_zero_of_factors (b : P.fst ⟶ Q.snd)
    (hb : TopPair.Hom.fst g = b ≫ Q.map) : chains.map g = 0 := by
  let R := singularIntegralCoefficients.{u}
  let K := (singularChainComplexFunctor AddCommGrpCat.{u}).obj R
  let q (T : TopPair.{u}) := relativeSingularChainQuotient _ R T
  have he : Epi (q P) := (singularPairShortComplex_shortExact _ R P).epi_g
  apply (cancel_epi (q P)).mp
  have hz : K.map Q.map ≫ q Q = 0 := ((singularPairShortComplexFunctor _ R).obj Q).zero
  calc
    q P ≫ chains.map g = K.map (TopPair.Hom.fst g) ≫ q Q :=
      relativeSingularChainQuotient_naturality _ R g
    _ = (K.map b ≫ K.map Q.map) ≫ q Q := by rw [hb, K.map_comp]
    _ = q P ≫ 0 := by rw [Category.assoc, hz, comp_zero, comp_zero]

theorem relativeSingularCochainPullback_zero_of_factors (b : P.fst ⟶ Q.snd)
    (hb : TopPair.Hom.fst g = b ≫ Q.map) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    D.map g.op = 0 := by
  intro K D
  let U := homCochainComplexFunctor AddCommGrpCat G
  change U.map (K.map g).op = 0
  have hz : K.map g = 0 := chainMap_eq_zero_of_factors b hb
  rw [hz, op_zero, U.map_zero]

/-- **Compression into the target subspace makes relative cochain pullback null-homotopic.**
Let $f:(X,A)\to(Y,B)$ be a map of topological pairs, and let $G$ be an abelian group. If $f$ is
homotopic through maps of pairs to a map whose ambient map factors through $B\hookrightarrow Y$,
then $f^*:C^*(Y,B;G)\to C^*(X,A;G)$ is cochain homotopic to zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–201, for relative cochains and homotopy invariance. The
null-homotopy for a compressed map is derived here. -/
def relativeSingularCochainNullHomotopy (F : TopPair.Homotopy f g) (b : P.fst ⟶ Q.snd)
    (hb : TopPair.Hom.fst g = b ≫ Q.map) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let D := K.op ⋙ homCochainComplexFunctor _ G
    Homotopy (D.map f.op) 0 := by
  intro K D
  exact (relativeSingularCochainHomotopy G F).trans
    (Homotopy.ofEq (relativeSingularCochainPullback_zero_of_factors G b hb))

end AlgebraicTopology
