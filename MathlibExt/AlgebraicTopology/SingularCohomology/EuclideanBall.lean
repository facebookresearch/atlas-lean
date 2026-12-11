/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sets.Compacts
import Mathlib.CategoryTheory.Limits.Preorder
public import MathlibExt.Topology.Category.TopCat.Subspace
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
import MathlibExt.AlgebraicTopology.SingularHomology.Local
import MathlibExt.Algebra.Homology.HomCochainComplexSingle
import MathlibExt.Algebra.Homology.HomCochainComplexQuasiIso
import MathlibExt.Algebra.Homology.SingleQuasiIso
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Relative singular cohomology at closed Euclidean balls

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Example 3.34, pp. 244–245. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits ZeroObject TopologicalSpace HomologicalComplex Opposite
open Metric Set ContinuousMap
open scoped Simplicial

namespace AlgebraicTopology.EuclideanBallCohomology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- All pairs live in the same ambient space. Increasing the radius shrinks the complement.
abbrev ballPair (n : ℕ) (r : ℝ) :=
  TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℝ (Fin n))) (closedBall 0 r)ᶜ

abbrev restriction {r s : ℝ} (h : r ≤ s) (n : ℕ) : ballPair n s ⟶ ballPair n r :=
  TopPair.ofHom (𝟙 _) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr
    (closedBall_subset_closedBall h))) rfl

section Polar

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private lemma outside_iff {r : ℝ} {x : V} : x ∈ (closedBall 0 r)ᶜ ↔ r < ‖x‖ := by
  simp [mem_closedBall, dist_zero_right]

-- Restrict the usual polar homeomorphism without changing its angular coordinate.
private def exteriorPolar {r : ℝ} (hr : 0 ≤ r) :
    ((closedBall (0 : V) r)ᶜ : Set V) ≃ₜ sphere (0 : V) 1 × Ioi r := by
  let e := homeomorphUnitSphereProd V
  let tail (x : ((closedBall (0 : V) r)ᶜ : Set V)) : ({0}ᶜ : Set V) :=
    ⟨x.val, fun h => by
      have hn := (outside_iff V).mp x.property; change x.val = 0 at h
      rw [h, norm_zero] at hn; exact hn.not_ge hr⟩
  let lift (t : sphere (0 : V) 1 × Ioi r) : sphere (0 : V) 1 × Ioi (0 : ℝ) :=
    (t.1, ⟨t.2.val, hr.trans_lt t.2.property⟩)
  refine { toFun := fun x => ((e (tail x)).1, ⟨(e (tail x)).2.val, by
             simpa only [mem_Ioi, e, homeomorphUnitSphereProd_apply_snd_coe, tail] using
               (outside_iff V).mp x.property⟩)
           invFun := fun t => ⟨(e.symm (lift t)).val, (outside_iff V).mpr ?_⟩
           left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · change r < ‖t.2.val • t.1.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_lt t.2.property),
      mem_sphere_zero_iff_norm.mp t.1.property, mul_one]; exact t.2.property
  · intro x; exact Subtype.ext (congrArg (fun y : ({0}ᶜ : Set V) => y.val)
      (e.symm_apply_apply (tail x)))
  · intro t; apply Prod.ext
    · exact congrArg (fun y : sphere (0 : V) 1 × Ioi (0 : ℝ) => y.1) (e.apply_symm_apply (lift t))
    · apply Subtype.ext; exact congrArg (fun v : sphere (0 : V) 1 × Ioi (0 : ℝ) => v.2.val)
        (e.apply_symm_apply (lift t))
  · have h := e.continuous.comp (show Continuous tail from continuous_subtype_val.subtype_mk _)
    exact h.fst.prodMk ((continuous_subtype_val.comp h.snd).subtype_mk _)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))

private def direction {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (ballPair (m + 1) r).snd ≃ₕ TopCat.sphere.{0} m := by
  let S := sphere (0 : E (m + 1)) 1
  have : ContractibleSpace (Ioi r) := (convex_Ioi r).contractibleSpace ⟨r + 1, by simp⟩
  let c := (ContractibleSpace.hequiv_unit (Ioi r)).some
  exact (exteriorPolar (E (m + 1)) hr).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl S).prodCongr c).trans
      ((Homeomorph.prodUnique S Unit).trans Homeomorph.ulift.symm).toHomotopyEquiv)

end Polar

private abbrev F := relativeSingularHomologyFunctor AddCommGrpCat.{0} singularIntegralCoefficients
private abbrev K (P : TopPair.{0}) := (relativeSingularChainFunctor AddCommGrpCat.{0}
  singularIntegralCoefficients).obj P

private lemma zeroDimIso {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : IsIso (restriction h 0) := by
  have he : closedBall (0 : E 0) r = closedBall 0 s := by
    ext x; rw [Subsingleton.elim x 0]; simp [hr, hr.trans h]
  have same {A B : Set (E 0)} (hab : B ⊆ A) (e : A = B) :
      IsIso (TopPair.ofHom (X := TopPair.ofSubset (X := TopCat.of (E 0)) B)
        (Y := TopPair.ofSubset A) (𝟙 _) (TopCat.subspaceInclOfSubset hab) rfl) := by
    subst B; change IsIso (𝟙 _); infer_instance
  exact same _ (congrArg compl he)

private lemma transitionHomology {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (n i : ℕ) :
    IsIso ((F i).map (restriction hrs n)) := by
  let hₛ := hr.trans hrs
  cases n with
  | zero => let := zeroDimIso hr hrs; exact (F i).map_isIso _
  | succ m =>
    cases i with
    | zero =>
      have hz (t) (ht : 0 ≤ t) : IsZero ((F 0).obj (ballPair (m + 1) t)) := by
        let e := direction ht m
        let P := ballPair (m + 1) t
        let : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace (E (m + 1)))
        exact isZero_relativeSingularHomologyZero_of_pathConnectedSpace _ _ P
          ⟨e.invFun (ULift.up (northPt m))⟩
      exact IsZero.isIso (hz s hₛ) (hz r hr) _
    | succ k =>
      let f := restriction hrs (m + 1)
      let P := ballPair (m + 1) s
      let Q := ballPair (m + 1) r
      let G := singularIntegralCoefficients.{0}
      let R := reducedSingularHomologyFunctor AddCommGrpCat.{0} G k
      let α (t : ℝ) (ht : 0 ≤ t) :=
        TopCat.ofHom (X := (ballPair (m + 1) t).snd) (Y := TopCat.sphere.{0} m)
          (direction ht m).toFun
      have hi (t) (ht : 0 ≤ t) : IsIso (R.map (α t ht)) := by
        let e := direction ht m
        exact (reducedSingularHomologyMapIso AddCommGrpCat.{0} k (α t ht)
          (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some G).isIso_hom
      have fac : TopPair.Hom.snd f ≫ α r hr = α s hₛ := by ext y; rfl
      have : IsIso (R.map (TopPair.Hom.snd f)) := IsIso.of_isIso_fac_right
        (show R.map (TopPair.Hom.snd f) ≫ R.map (α r hr) = R.map (α s hₛ) from
          (R.map_comp _ _).symm.trans (congrArg R.map fac))
      let : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace (E (m + 1)))
      let : ContractibleSpace Q.fst := inferInstanceAs (ContractibleSpace (E (m + 1)))
      let a := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} G P k
      let b := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} G Q k
      let right := a ≪≫ asIso (R.map (TopPair.Hom.snd f))
      exact IsIso.of_isIso_fac_right (show (F (k + 1)).map f ≫ b.hom = right.hom from
        relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_naturality G f k)

private def stageHomology (n i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (F i).obj (ballPair n r) ≅ (if i = n then singularIntegralCoefficients else 0) := by
  let U := (univ : Set (E n))
  let u : U := ⟨0, trivial⟩
  let f : TopCat.of U ⟶ TopCat.of (E n) := TopCat.subspaceIncl (X := TopCat.of (E n)) U
  have hf : Topology.IsOpenEmbedding f := isOpen_univ.isOpenEmbedding_subtypeVal
  let a := (F i).map (puncturedPairMap f u fun _ => hf.injective.ne)
  have := isIso_localSingularHomologyMap_of_isOpenEmbedding singularIntegralCoefficients.{0}
    i f hf u isClosed_singleton
  have e : ballPair n 0 = TopPair.ofSubset (X := TopCat.of (E n)) ({(0 : E n)}ᶜ : Set (E n)) := by
    simp only [ballPair, closedBall_zero]
  have := transitionHomology (r := 0) le_rfl hr n i
  exact asIso ((F i).map (restriction hr n)) ≪≫ (F i).mapIso (eqToIso e) ≪≫ (asIso a).symm ≪≫
    openEuclideanLocalHomologyIso singularIntegralCoefficients n i isOpen_univ u

private lemma projectiveTerms (P : TopPair.{0}) (i : ℕ) : Projective ((K P).X i) := by
  let f := singularIntegralChainFunctor.map P.map
  let j := (TopCat.toSSet.map P.map).app (op ⦋i⦌)
  let e := PreservesCokernel.iso (eval _ _ i) f ≪≫
    (cokernelIsCokernel (f.f i)).coconePointUniqueUpToIso
      (isColimitSigmaConstCokernelCofork singularIntegralCoefficients j)
  exact Projective.of_iso e.symm (inferInstanceAs
    (Projective (∐ fun _ : ((Set.range j)ᶜ : Set _) => singularIntegralCoefficients)))

private def singleEquiv (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HomotopyEquiv (K (ballPair n r)) ((single AddCommGrpCat.{0} (.down ℕ) n).obj
      singularIntegralCoefficients) := by
  let P := ballPair n r
  let e : singularIntegralCoefficients ≅ (K P).homology n :=
    eqToIso (ite_eq_left rfl).symm ≪≫ (stageHomology n n hr).symm
  let f := singleToComplexOfProjective n e
  have (i : ℕ) : Projective ((K P).X i) := projectiveTerms P i
  have : QuasiIso f := singleToComplexOfProjective_quasiIso n e (fun i hi =>
    (Iso.isZero_iff (stageHomology n i hr ≪≫ eqToIso (ite_eq_right hi))).mpr (isZero_zero _))
  exact (homotopyEquivOfQuasiIsoOfProjective f).symm

/-- **Relative singular cohomology supported on a closed Euclidean ball.**
For an abelian group $G$, a closed ball $B$ about the origin in $\mathbb R^n$ of nonnegative
radius, and $i\ge0$, the group $H^i(\mathbb R^n,\mathbb R^n\setminus B;G)$ is isomorphic
to $G$ if $i=n$ and to zero otherwise. This includes radius zero and dimension zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244, for the cofinal balls in positive integer radii.
The formulation for every nonnegative real radius, including a point, is derived here. -/
def stageIso (G : AddCommGrpCat.{0}) (n i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (relativeSingularCohomologyFunctor G i).obj (op (ballPair n r)) ≅ if i = n then G else 0 := by
  let e := singleEquiv n hr
  by_cases hi : i = n
  · subst i; rw [ite_eq_left rfl]
    exact (HomotopyEquiv.homCochainComplexHomologyFunctorIsoOfSingle e).app G ≪≫
      AddEquiv.toAddCommGrpIso (AddCommGrpCat.uliftZMultiplesAddEquiv G)
  · rw [ite_eq_right hi]
    exact ((Functor.isZero_iff _).mp
      (HomotopyEquiv.isZero_homCochainComplexHomologyFunctor_of_single e hi) G).isoZero

/-- **Enlarging a closed Euclidean support ball preserves relative cohomology.**
Let $0\le r\le s$. The identity on $\mathbb R^n$ and the inclusion of complements of the
concentric closed balls induce an isomorphism from the cohomology supported on the radius-$r$
ball to that supported on the radius-$s$ ball, in every degree with any abelian coefficients.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244, for the top-degree transition isomorphisms in
the exhaustion by integer-radius balls. The arbitrary nonnegative radii form is derived here. -/
theorem isIso_transition (G : AddCommGrpCat.{0}) (n i : ℕ) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    IsIso ((relativeSingularCohomologyFunctor G i).map (restriction h n).op) := by
  let P := ballPair n s
  let Q := ballPair n r
  let f : K P ⟶ K Q := (relativeSingularChainFunctor AddCommGrpCat.{0}
    singularIntegralCoefficients.{0}).map
    (restriction h n)
  have (j : ℕ) : Projective ((K P).X j) := projectiveTerms P j
  have (j : ℕ) : Projective ((K Q).X j) := projectiveTerms Q j
  have : QuasiIso f := (quasiIso_iff f).mpr fun j => (quasiIsoAt_iff_isIso_homologyMap f j).mpr
    (transitionHomology hr h n j)
  exact (quasiIsoAt_iff_isIso_homologyMap _ i).mp (((quasiIso_iff _).mp
    (homCochainComplexFunctor_map_quasiIso_of_projective f G)) i)

/-- **Exhaustion of Euclidean space by compact balls.**
For $n\ge0$, assign to $j=0,1,\ldots$ the closed ball of radius $j+1$ about the origin of
$\mathbb R^n$, regarded as a compact subset. This assignment is increasing with $j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244, for the exhaustion by integer-radius balls. -/
@[expose] def exhaustion (n : ℕ) : ℕ →o Compacts (EuclideanSpace ℝ (Fin n)) where
  toFun j := ⟨closedBall 0 ((j : ℝ) + 1), isCompact_closedBall _ _⟩
  monotone' _ _ h := closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ h)

/-- **Euclidean support balls are cofinal among compact subsets.**
For every compact subset of $\mathbb R^n$ there is a positive integer-radius closed ball
about the origin containing it. Consequently the functor from the ordered radii to the
compact subsets ordered by inclusion is final for taking direct limits.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244. -/
@[instance] theorem exhaustion_final (n : ℕ) : (exhaustion n).monotone.functor.Final := by
  rw [Monotone.final_functor_iff]; intro K
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : E n)
  exact ⟨⌈r⌉₊, hr.trans (closedBall_subset_closedBall ((Nat.le_ceil r).trans (by linarith)))⟩

/-- **Relative singular cohomology along the compact ball exhaustion.**
For $n,i\ge0$ and an abelian group $G$, the stage at $j\ge0$ is the degree-$i$ singular
cohomology of $\mathbb R^n$ relative to the complement of its closed radius-$(j+1)$ ball.
Each arrow to a later stage is pullback under the inclusion of complement pairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244. -/
@[expose] def stages (G : AddCommGrpCat.{0}) (n i : ℕ) : ℕ ⥤ AddCommGrpCat.{0} :=
  let pairs : ℕ ⥤ TopPair.{0}ᵒᵖ := {
    obj j := op (ballPair n ((j : ℝ) + 1))
    map {j k} f := (restriction (by exact_mod_cast Nat.succ_le_succ (leOfHom f)) n).op
    map_id _ := rfl
    map_comp _ _ := rfl }
  pairs ⋙ relativeSingularCohomologyFunctor G i

@[simp] theorem stages_map (G : AddCommGrpCat.{0}) (n i : ℕ) {j k : ℕ} (f : j ⟶ k) :
    (stages G n i).map f = (relativeSingularCohomologyFunctor G i).map
      (restriction (r := (j : ℝ) + 1) (s := (k : ℝ) + 1)
        (by exact_mod_cast Nat.succ_le_succ (leOfHom f)) n).op := rfl

instance stages_map_isIso (G : AddCommGrpCat.{0}) (n i : ℕ) (j k : ℕ) (f : j ⟶ k) :
    IsIso ((stages G n i).map f) := by rw [stages_map]; apply isIso_transition; positivity

private abbrev zeroInitial : IsInitial (0 : ℕ) := isInitialBot

private def colimAtZero (G : AddCommGrpCat.{0}) (n i : ℕ) :
    colimit (stages G n i) ≅ (stages G n i).obj 0 :=
  (colimit.isColimit _).coconePointUniqueUpToIso (colimitOfDiagramInitial zeroInitial _)

/-- **Compactly supported Euclidean cohomology from the ball direct limit.**
For every abelian group $G$ and $n,i\ge0$, the direct limit of the groups
$H^i(\mathbb R^n,\mathbb R^n\setminus\overline B(0,j+1);G)$ over $j\ge0$ is isomorphic
to $G$ for $i=n$ and to zero otherwise. This uses the maps induced by enlarging supports.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244. -/
def colimitIso (G : AddCommGrpCat.{0}) (n i : ℕ) :
    colimit (stages G n i) ≅ if i = n then G else 0 :=
  colimAtZero G n i ≪≫ stageIso G n i (r := (0 : ℕ) + 1) (by norm_num)

/-- **The Euclidean support limit agrees with the unit-ball coordinate.**
Let $G$ be an abelian group, $n,i\ge0$, and start with a relative cohomology class supported
on the closed unit ball in $\mathbb R^n$. Enlarging its support to any integer-radius ball
about zero of radius at least one and taking its limit coordinate gives its original
unit-ball coordinate, in $G$ if $i=n$ and the zero group otherwise.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244, for the direct limit and transition maps.
The compatibility with the chosen coordinate at the unit ball is derived here. -/
@[reassoc] theorem from_first (G : AddCommGrpCat.{0}) (n i j : ℕ) :
    (stages G n i).map (homOfLE (Nat.zero_le j)) ≫ colimit.ι (stages G n i) j ≫
      (colimitIso G n i).hom = (stageIso G n i (r := (0 : ℕ) + 1) (by norm_num)).hom := by
  let D := stages G n i
  let T := colimitOfDiagramInitial zeroInitial D
  have h : colimit.ι D 0 ≫ (colimAtZero G n i).hom = 𝟙 _ := by
    refine ((colimit.isColimit D).comp_coconePointUniqueUpToIso_hom T 0).trans ?_
    change inv (D.map (zeroInitial.to 0)) = 𝟙 _
    apply (cancel_epi (D.map (zeroInitial.to 0))).mp
    simp only [IsIso.hom_inv_id, Category.comp_id]
    exact (D.map_id 0).symm.trans (congrArg D.map (Subsingleton.elim _ _))
  rw [colimit.w_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- **Every Euclidean ball stage maps isomorphically to the support limit.**
For any abelian group $G$, any $n,i\ge0$ and every positive integer-radius ball about zero
in $\mathbb R^n$, the canonical map from that ball's degree-$i$ relative cohomology group to
the direct limit over the ball exhaustion is an isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.34, p. 244, for the transition isomorphisms and direct-limit
calculation. The statement about every canonical structure map is derived here. -/
theorem isIso_to_colimit (G : AddCommGrpCat.{0}) (n i j : ℕ) :
    IsIso (colimit.ι (stages G n i) j) := by
  let D := stages G n i
  let a : D.obj 0 ≅ (if i = n then G else 0) :=
    stageIso G n i (r := (0 : ℕ) + 1) (by norm_num)
  have h : D.map (homOfLE (Nat.zero_le j)) ≫ colimit.ι D j ≫ (colimitIso G n i).hom = a.hom :=
    from_first G n i j
  have : IsIso a.hom := a.isIso_hom
  have : IsIso (D.map (homOfLE (Nat.zero_le j))) := stages_map_isIso G n i 0 j _
  have : IsIso (colimit.ι D j ≫ (colimitIso G n i).hom) := IsIso.of_isIso_fac_left h
  exact IsIso.of_isIso_comp_right (colimit.ι D j) (colimitIso G n i).hom

end AlgebraicTopology.EuclideanBallCohomology
