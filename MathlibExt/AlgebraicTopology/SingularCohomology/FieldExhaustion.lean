/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import MathlibExt.AlgebraicTopology.SingularSet.Simplex
import MathlibExt.Topology.CWComplex.CompactSubset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Field cohomology of an increasing union

The restriction map is an isomorphism when each compact set is contained in a stage, in
particular for an increasing exhaustion by CW subcomplexes. The proof uses cochains directly:
any finite set of compatibility equations can be solved on one stage, and consistent linear
equations with finitely supported rows over a field have a simultaneous solution.

Reference: A. Hatcher, *Algebraic Topology*, author's online edition
(https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.F, Proposition 3F.5, pp. 312–313.
-/

open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicTopology.CohomologyExhaustion

variable (K : Type u) [Field K]
private abbrev G := AddCommGrpCat.of K
private abbrev onZ := AddCommGrpCat.uliftZMultiplesAddEquiv (G K)

private def values {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C]
    {B T : C} (e : (B ⟶ T) ≃+ K) (S : SSet.{u}) (n : ℕ) :
    ((S.chainComplex B).X n ⟶ T) ≃+ (S _⦋n⦌ → K) where
  toFun f x := e (S.ιChainComplex x ≫ f)
  invFun v := Sigma.desc (fun x ↦ e.symm (v x))
  left_inv f := by
    apply SSet.chainComplex_hom_ext
    intro x; simp [SSet.ιChainComplex]
  right_inv v := by funext x; simp [SSet.ιChainComplex]
  map_add' f g := by funext x; simp [Preadditive.comp_add]

private lemma values_d {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C]
    {B T : C} (e : (B ⟶ T) ≃+ K) (S : SSet.{u}) (n : ℕ) (φ : (S.chainComplex B).X n ⟶ T)
    (x : S _⦋n + 1⦌) : values K e S (n + 1) ((S.chainComplex B).d (n + 1) n ≫ φ) x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • values K e S n φ (S.δ i x) := by
  change e (_ ≫ _ ≫ _) = _
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro i _; rw [Preadditive.zsmul_comp, map_zsmul]; rfl

private lemma values_map {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C]
    {B T : C} (e : (B ⟶ T) ≃+ K) {S S' : SSet.{u}} (f : S ⟶ S') (n : ℕ)
    (φ : (S'.chainComplex B).X n ⟶ T) (x : S _⦋n⦌) :
    values K e S n ((SSet.chainComplexMap f B).f n ≫ φ) x = values K e S' n φ (f.app _ x) := by
  change e (_ ≫ _ ≫ _) = _; rw [← Category.assoc, SSet.ι_chainComplexMap_f]; rfl
variable {X : TopCat.{u}} (A : ℕ → Set X) (hA : Monotone A)
open Topology Set

private lemma compactStage [T2Space X] [CWComplex (Set.univ : Set X)]
    (B : ℕ → RelCWComplex.Subcomplex (Set.univ : Set X))
    (hB : Monotone fun j ↦ (B j : Set X)) (hU : (⋃ j, (B j : Set X)) = Set.univ)
    (L : Set X) (hL : IsCompact L) : ∃ i, L ⊆ B i := by
  classical
  let C : Set X := Set.univ
  let Cell := Σ n, RelCWComplex.cell C n
  have pick (c : Cell) : ∃ j, RelCWComplex.openCell c.1 c.2 ⊆ B j := by
    obtain ⟨z, hz⟩ := RelCWComplex.openCell_nonempty c.1 c.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU ▸ (Set.mem_univ z))
    refine ⟨j, (B j).openCell_subset_of_mem ?_⟩
    by_contra hn; exact ((B j).disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left hz hj
  choose stage hstage using pick
  let T : Set Cell := {c | (L ∩ RelCWComplex.openCell c.1 c.2).Nonempty}
  have fin : T.Finite := RelCWComplex.finite_setOf_inter_openCell_nonempty (C := C) hL
  obtain ⟨N, hN⟩ := (fin.image stage).bddAbove
  refine ⟨N, fun z hz ↦ ?_⟩
  have hall := CWComplex.iUnion_openCell_eq_complex (C := C)
  have hz' : z ∈ C := Set.mem_univ _
  rw [← hall] at hz'
  obtain ⟨n, j, hj⟩ := Set.mem_iUnion₂.mp hz'
  let c : Cell := ⟨n, j⟩
  have hc : c ∈ T := ⟨z, hz, hj⟩
  exact hB (hN (Set.mem_image_of_mem stage hc)) (hstage c hj)

private abbrev cochains (X : TopCat.{u}) := (singularCochainComplexFunctor (G K)).obj (op X)
private abbrev cohomology (X : TopCat.{u}) (n : ℕ) := (cochains K X).homology n
private abbrev I (n : ℕ) := (ComplexShape.up ℕ).prev n
private abbrev O (n : ℕ) := (ComplexShape.up ℕ).next n
private abbrev coc {X : TopCat.{u}} (n : ℕ) := ((cochains K X).sc n).g.hom.ker

private def cls {X : TopCat.{u}} {n : ℕ} (a : coc K (X := X) n) : cohomology K X n :=
  ((cochains K X).sc n).abHomologyIso.inv
    (QuotientAddGroup.mk (s := ((cochains K X).sc n).abToCycles.range) a)

private lemma cls_surj {X : TopCat.{u}} (n : ℕ) :
    Function.Surjective (cls K (X := X) (n := n)) := by
  intro x
  let S := (cochains K X).sc n
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (S.abHomologyIso.hom x)
  refine ⟨a, ?_⟩
  change S.abHomologyIso.inv _ = x
  rw [ha]
  exact ConcreteCategory.congr_hom S.abHomologyIso.hom_inv_id x

private lemma eq_cls {X : TopCat.{u}} {n : ℕ} (a b : coc K (X := X) n) : cls K a = cls K b ↔
    ∃ t : (cochains K X).X (I n), (cochains K X).d (I n) n t = a.val - b.val := by
  let S := (cochains K X).sc n
  change S.abHomologyIso.inv _ = S.abHomologyIso.inv _ ↔ _
  rw [(ConcreteCategory.bijective_of_isIso S.abHomologyIso.inv).injective.eq_iff,
    QuotientAddGroup.eq_iff_sub_mem]
  exact exists_congr fun t ↦ Subtype.ext_iff
private abbrev pull {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :=
  ((singularCochainComplexFunctor (G K)).map f.op).f n

private def pullCoc {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (a : coc K (X := Y) n) :
    coc K (X := X) n :=
  ⟨pull K f n a.val, by
    change (cochains K X).d n (O n) _ = 0
    rw [← ConcreteCategory.comp_apply, ((singularCochainComplexFunctor (G K)).map f.op).comm]
    change pull K f (O n) ((cochains K Y).d n (O n) a.val) = 0
    rw [show (cochains K Y).d n (O n) a.val = 0 from a.property, map_zero]⟩

private lemma cls_pi {X : TopCat.{u}} {n : ℕ} (a : coc K (X := X) n) :
    cls K a = (cochains K X).homologyπ n (((cochains K X).sc n).abCyclesIso.inv a) := by
  let S := (cochains K X).sc n
  apply (ConcreteCategory.bijective_of_isIso S.abHomologyIso.hom).injective
  change S.abHomologyIso.hom (S.abHomologyIso.inv _) =
    S.abHomologyIso.hom (S.homologyπ (S.abCyclesIso.inv a))
  rw [← ConcreteCategory.comp_apply, S.abHomologyIso.inv_hom_id]
  rw [← ConcreteCategory.comp_apply, ShortComplex.abHomologyIso,
    S.abLeftHomologyData.homologyπ_comp_homologyIso_hom]
  change _ = QuotientAddGroup.mk (S.abCyclesIso.hom (S.abCyclesIso.inv a))
  rw [← ConcreteCategory.comp_apply, S.abCyclesIso.inv_hom_id]; rfl

private lemma cls_pull {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (a : coc K (X := Y) n) :
    (singularCohomologyFunctor (G K) n).map f.op (cls K a) = cls K (pullCoc K f a) := by
  let m := (singularCochainComplexFunctor (G K)).map f.op
  let y := ((cochains K Y).sc n).abCyclesIso.inv a
  rw [cls_pi, cls_pi]
  change homologyMap m n ((cochains K Y).homologyπ n y) = _
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (AddCommGrpCat.mono_iff_injective ((cochains K X).iCycles n)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]
  change m.f n (((cochains K Y).sc n).iCycles (((cochains K Y).sc n).abCyclesIso.inv a)) =
    ((cochains K X).sc n).iCycles (((cochains K X).sc n).abCyclesIso.inv (pullCoc K f a))
  rw [ShortComplex.abCyclesIso_inv_apply_iCycles, ShortComplex.abCyclesIso_inv_apply_iCycles]; rfl

-- A finite system only sees the span of finitely many rows. Its solutions make the
-- prescribed values respect every relation among rows; extend the functional on their span.
private lemma solveRows {U W : Type*} (row : W → U →₀ K) (rhs : W → K)
    (h : ∀ S : Finset W, ∃ x : U → K, ∀ w ∈ S, Finsupp.linearCombination K x (row w) = rhs w) :
    ∃ x : U → K, ∀ w, Finsupp.linearCombination K x (row w) = rhs w := by
  classical
  let T := Finsupp.linearCombination K row
  let b := Finsupp.linearCombination K rhs
  have ker : LinearMap.ker T ≤ LinearMap.ker b := by
    intro v hv; obtain ⟨x, hx⟩ := h v.support
    change T v = 0 at hv; change b v = 0
    have hz := congrArg (Finsupp.linearCombination K x) hv
    rw [Finsupp.apply_linearCombination, map_zero] at hz
    rw [Finsupp.linearCombination_apply] at hz ⊢
    exact (Finset.sum_congr rfl fun i hi ↦ congrArg (v i • ·) (hx i hi).symm).trans hz
  let φ := ((LinearMap.ker T).liftQ b ker).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := φ.exists_extend
  have eval (w : W) : g (row w) = rhs w := by
    let v := Finsupp.single w (1 : K)
    have he := LinearMap.congr_fun hg (⟨T v, ⟨v, rfl⟩⟩ : LinearMap.range T)
    change g (T v) = (LinearMap.ker T).liftQ b ker (T.quotKerEquivRange.symm ⟨T v, _⟩) at he
    rw [T.quotKerEquivRange_symm_apply_image v (T.mem_range_self v)] at he
    change g (T v) = b v at he
    simpa [v, T, b] using he
  refine ⟨fun u ↦ g (Finsupp.single u 1), fun w ↦ ?_⟩
  have he : Finsupp.linearCombination K (fun u ↦ g (Finsupp.single u 1)) = g := by
    ext u; simp
  rw [he, eval]

private abbrev Sx (X : TopCat.{u}) (i : ℕ) := (TopCat.toSSet.obj X) _⦋i⦌
private abbrev valC (X : TopCat.{u}) (i : ℕ) : (cochains K X).X i ≃+ (Sx X i → K) :=
  values K (onZ K) (TopCat.toSSet.obj X) i
private abbrev fx {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ) : Sx X i → Sx Y i :=
  (TopCat.toSSet.map f).app _

private lemma val_pull {X Y : TopCat.{u}} (f : X ⟶ Y) {i : ℕ} (v : (cochains K Y).X i)
    (σ : Sx X i) :
    valC K X i (pull K f i v) σ = valC K Y i v (fx f i σ) := values_map ..
-- Use the zero row in unrelated degrees, including the incoming differential at degree zero.
private def drow (X : TopCat.{u}) (i j : ℕ) (σ : Sx X j) : Sx X i →₀ K := by
  classical
  by_cases h : i + 1 = j
  · subst j
    exact ∑ k : Fin (i + 2), ((-1 : K) ^ k.val) • Finsupp.single ((TopCat.toSSet.obj X).δ k σ) 1
  · exact 0

private lemma val_d (X : TopCat.{u}) (i j : ℕ) (v : (cochains K X).X i) (σ : Sx X j) :
    valC K X j ((cochains K X).d i j v) σ =
      Finsupp.linearCombination K (valC K X i v) (drow K X i j σ) := by
  classical
  by_cases h : i + 1 = j
  · subst j; rw [show valC K X (i + 1) ((cochains K X).d i (i + 1) v) σ = _ from
        values_d K (onZ K) (TopCat.toSSet.obj X) i v σ]
    simp [drow, map_sum, zsmul_eq_mul, valC]; rfl
  · rw [(cochains K X).shape i j h]; simp [drow, h]

private lemma pull_surj {X : TopCat.{u}} (A : Set X) (n : ℕ) :
    Function.Surjective (pull K (TopCat.subspaceIncl A) n) := by
  intro v
  let f := fx (TopCat.subspaceIncl A) n
  have hi : Function.Injective f := by
    intro x y h
    apply ((TopCat.of A).toSSetObjEquiv _).injective; ext z
    exact congrArg (fun σ ↦ X.toSSetObjEquiv _ σ z) h
  let v' := Function.extend f (valC K _ n v) 0
  refine ⟨(valC K X n).symm v', ?_⟩
  apply (valC K _ n).injective; funext σ; rw [val_pull, AddEquiv.apply_symm_apply]
  exact hi.extend_apply ..

private abbrev st (j : ℕ) := TopCat.of (A j)
private abbrev inc (j : ℕ) := TopCat.subspaceIncl (X := X) (A j)
private abbrev step {i j : ℕ} (h : i ≤ j) := TopCat.subspaceInclOfSubset (X := X) (hA h)

private lemma liftSimplex (hc : ∀ L : Set X, IsCompact L → ∃ j, L ⊆ A j) {n : ℕ} (σ : Sx X n) :
    ∃ i, ∃ τ : Sx (st A i) n, fx (inc A i) n τ = σ := by
  let f := X.toSSetObjEquiv _ σ
  obtain ⟨i, hi⟩ := hc (Set.range f) (isCompact_range f.continuous)
  let g : C(_, A i) := ⟨fun z ↦ ⟨f z, hi (Set.mem_range_self z)⟩, f.continuous.subtype_mk _⟩
  refine ⟨i, ((st A i).toSSetObjEquiv _).symm g, ?_⟩
  apply (X.toSSetObjEquiv _).injective; ext z
  change X.toSSetObjEquiv _ ((TopCat.toSSet.map (inc A i)).app _ _) z = f z
  rw [TopCat.toSSetObjEquiv_map_apply, Equiv.apply_symm_apply]; rfl

private lemma jointly (hc : ∀ L : Set X, IsCompact L → ∃ j, L ⊆ A j) {n : ℕ}
    {v w : (cochains K X).X n}
    (h : ∀ j, pull K (inc A j) n v = pull K (inc A j) n w) : v = w := by
  apply (valC K X n).injective; funext σ; obtain ⟨j, τ, rfl⟩ := liftSimplex A hc σ
  rw [← val_pull, ← val_pull, h j]

private lemma pull_d {Y : TopCat.{u}} (f : Y ⟶ X) (n m : ℕ) (v : (cochains K X).X n) :
    pull K f m ((cochains K X).d n m v) = (cochains K Y).d n m (pull K f n v) :=
  (ConcreteCategory.congr_hom (((singularCochainComplexFunctor (G K)).map f.op).comm n m) v).symm

private lemma pull_comp {i j : ℕ} (h : i ≤ j) {n : ℕ} (v : (cochains K X).X n) :
    pull K (step A hA h) n (pull K (inc A j) n v) = pull K (inc A i) n v := by
  let F := singularCochainComplexFunctor (G K)
  have he := F.map_comp (inc A j).op (step A hA h).op
  exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he n) v).symm
include hA in
private lemma jointly_classes (hc : ∀ L : Set X, IsCompact L → ∃ j, L ⊆ A j) (n : ℕ)
    (a b : cohomology K X n) (h : ∀ j, (singularCohomologyFunctor (G K) n).map (inc A j).op a =
      (singularCohomologyFunctor (G K) n).map (inc A j).op b) : a = b := by
  classical
  obtain ⟨v, rfl⟩ := cls_surj K n a; obtain ⟨w, rfl⟩ := cls_surj K n b
  have localSol (j : ℕ) : ∃ t : (cochains K (st A j)).X (I n), (cochains K (st A j)).d (I n) n t =
      pull K (inc A j) n (v.val - w.val) := by
    rw [map_sub]
    exact (eq_cls K ..).mp ((cls_pull K _ v).symm.trans ((h j).trans (cls_pull K _ w)))
  let rhs := valC K X n (v.val - w.val)
  obtain ⟨q, hq⟩ := solveRows K (drow K X (I n) n) rhs (by
    intro F
    choose J lift hl using liftSimplex A hc (n := n)
    let N := F.sup J
    obtain ⟨t, ht⟩ := localSol N
    obtain ⟨u, hu⟩ := pull_surj K (A N) (I n) t
    refine ⟨valC K X (I n) u, fun σ hσ ↦ ?_⟩
    let τ := fx (step A hA (Finset.le_sup hσ : J σ ≤ N)) n (lift σ)
    have hτ : fx (inc A N) n τ = σ := hl σ
    have he := congrFun (congrArg (valC K (st A N) n) ht) τ
    rw [← hu, ← pull_d, val_pull, val_pull, hτ, val_d] at he; exact he)
  apply (eq_cls K v w).mpr
  refine ⟨(valC K X (I n)).symm q, (valC K X n).injective (funext fun σ ↦ ?_)⟩
  rw [val_d, AddEquiv.apply_symm_apply, hq]

-- Unknowns are one global n-cochain and one correcting (n−1)-cochain for each stage.
-- A largest stage in a finite subsystem supplies a simultaneous solution of its equations.
private lemma global_class (hc : ∀ L : Set X, IsCompact L → ∃ i, L ⊆ A i) (n : ℕ)
    (a : ∀ i, cohomology K (st A i) n) (ha : ∀ i j (h : i ≤ j),
      (singularCohomologyFunctor (G K) n).map (step A hA h).op (a j) = a i) :
    ∃ x : cohomology K X n, ∀ i, (singularCohomologyFunctor (G K) n).map (inc A i).op x = a i := by
  classical
  choose α hα using fun i ↦ cls_surj K n (a i)
  let co (i : ℕ) : (cochains K (st A i)).X n := (α i).val
  let W := Σ i, Sx (st A i) n
  let U := Sx X n ⊕ (Σ i, Sx (st A i) (I n))
  let row (w : W) : U →₀ K := Finsupp.single (Sum.inl (fx (inc A w.1) n w.2)) 1 -
    (drow K (st A w.1) (I n) n w.2).mapDomain (fun t ↦ Sum.inr ⟨w.1, t⟩)
  let rhs (w : W) := valC K _ n (co w.1) w.2
  have eqn (b : U → K) (i : ℕ) (σ : Sx (st A i) n) :
      Finsupp.linearCombination K b (row ⟨i, σ⟩) = b (.inl (fx (inc A i) n σ)) -
        Finsupp.linearCombination K (fun τ ↦ b (.inr ⟨i, τ⟩)) (drow K (st A i) (I n) n σ) := by
    simp [row, Finsupp.linearCombination_mapDomain, Function.comp_def]
  obtain ⟨b, hb⟩ := solveRows K row rhs (by
    intro F; let N := F.sup Sigma.fst
    obtain ⟨g, hg⟩ := pull_surj K (A N) n (co N)
    have loc (i : ℕ) (hi : i ≤ N) : ∃ t : (cochains K (st A i)).X (I n),
        (cochains K (st A i)).d (I n) n t = pull K (inc A i) n g - co i := by
      have he : cls K (pullCoc K (step A hA hi) (α N)) = cls K (α i) := by
        rw [← cls_pull, hα N, hα i, ha i N hi]
      rw [← pull_comp K A hA hi g, hg]; exact (eq_cls K ..).mp he
    let beta (i : ℕ) := if hi : i ≤ N then (loc i hi).choose else 0
    refine ⟨Sum.elim (valC K X n g) (fun t ↦ valC K _ (I n) (beta t.1) t.2), ?_⟩
    rintro ⟨i, σ⟩ hs
    have hi : i ≤ N := Finset.le_sup (f := Sigma.fst) hs
    have ht : (cochains K (st A i)).d (I n) n (beta i) = pull K (inc A i) n g - co i := by
      simpa only [beta, dite_eq_left hi] using (loc i hi).choose_spec
    have he := congrFun (congrArg (valC K _ n) ht) σ
    rw [map_sub] at he
    change valC K _ n ((cochains K (st A i)).d (I n) n (beta i)) σ =
      valC K _ n (pull K (inc A i) n g) σ - valC K _ n (co i) σ at he
    rw [val_d, val_pull] at he
    rw [eqn]
    dsimp only [Sum.elim_inl, Sum.elim_inr, rhs]
    rw [he]; abel)
  let g := (valC K X n).symm (fun σ ↦ b (.inl σ))
  let t (i : ℕ) := (valC K (st A i) (I n)).symm (fun τ ↦ b (.inr ⟨i, τ⟩))
  have stageEq (i : ℕ) : pull K (inc A i) n g = co i + (cochains K (st A i)).d (I n) n (t i) := by
    apply (valC K _ n).injective; funext σ
    have he := hb ⟨i, σ⟩; rw [eqn] at he
    rw [map_add]; change valC K _ n (pull K _ n g) σ = _ + _
    rw [val_pull, val_d]; simp only [g, t, AddEquiv.apply_symm_apply]; exact sub_eq_iff_eq_add.mp he
  have closed : g ∈ coc K (X := X) n := by
    change (cochains K X).d n (O n) g = 0
    apply jointly K A hc; intro i
    rw [pull_d, stageEq, map_add, map_zero]
    have hz : (cochains K _).d n (O n) (co i) = 0 := (α i).property
    rw [hz, zero_add, ← ConcreteCategory.comp_apply, (cochains K _).d_comp_d]; rfl
  refine ⟨cls K ⟨g, closed⟩, fun i ↦ ?_⟩; rw [cls_pull, ← hα i]; apply (eq_cls K ..).mpr
  exact ⟨t i, by change _ = pull K _ n g - co i; rw [stageEq]; abel⟩

private abbrev theory (n : ℕ) := singularCohomologyFunctor (AddCommGrpCat.of K) n
/-- **The inverse system of cohomology restrictions on an increasing sequence.**
For subspaces $A_0\subseteq A_1\subseteq\cdots$, the degree-$n$ group at stage $i$ is
$H^n(A_i;K)$. The transition from $j$ to $i$ for $i\le j$ is pullback by the inclusion.
The diagram itself does not require the subspaces to cover their ambient space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, for the tower of restrictions
on CW subcomplexes. The diagram here allows arbitrary increasing subspaces and fields. -/
@[expose] public def restrictionSystem (n : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{u} :=
  let spaces : ℕ ⥤ TopCat.{u} := {
    obj i := TopCat.of (A i)
    map f := TopCat.subspaceInclOfSubset (X := X) (hA (leOfHom f)) }
  spaces.op ⋙ singularCohomologyFunctor (AddCommGrpCat.of K) n


private def res (n : ℕ) : (theory K n).obj (op X) ⟶ limit (restrictionSystem K A hA n) :=
  limit.lift (restrictionSystem K A hA n) {
    pt := (theory K n).obj (op X)
    π := { app i := (theory K n).map (inc A i.unop).op
           naturality := by
             intro i j f
             exact (Category.id_comp ((theory K n).map (inc A j.unop).op)).trans
               ((theory K n).map_comp (inc A i.unop).op (step A hA (leOfHom f.unop)).op) } }

private lemma res_π (n i : ℕ) : res K A hA n ≫ limit.π (restrictionSystem K A hA n) (op i) =
    (theory K n).map (inc A i).op := limit.lift_π ..

private lemma res_iso (hc : ∀ L : Set X, IsCompact L → ∃ i, L ⊆ A i) (n : ℕ) :
    IsIso (res K A hA n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b h; apply jointly_classes K A hA hc n; intro i
    have eqv := res_π K A hA n i
    have hp := congrArg (limit.π (restrictionSystem K A hA n) (op i)).hom h
    exact (ConcreteCategory.congr_hom eqv a).symm.trans
      (hp.trans (ConcreteCategory.congr_hom eqv b))
  · intro z
    let F := restrictionSystem K A hA n
    let a (i : ℕ) := limit.π F (op i) z
    have compat (i j : ℕ) (h : i ≤ j) : (theory K n).map (step A hA h).op (a j) = a i :=
      ConcreteCategory.congr_hom (limit.w F ((homOfLE h).op)) z
    obtain ⟨x, hx⟩ := global_class K A hA hc n a compat
    refine ⟨x, ?_⟩
    let hF := isLimitOfPreserves (forget AddCommGrpCat) (limit.isLimit F)
    apply (Types.isLimitEquivSections hF).injective
    apply Subtype.ext; funext j
    change limit.π F j (res K A hA n x) = limit.π F j z
    exact (ConcreteCategory.congr_hom (res_π K A hA n j.unop) x).trans (hx j.unop)
/-- **Restriction computes field cohomology on a compactly cofinal exhaustion.**
Let $A_0\subseteq A_1\subseteq\cdots$ be subspaces of $X$ such that every compact subset lies
in one stage. For any field $K$ and any $n\geq0$, restriction identifies ordinary singular
cohomology $H^n(X; K)$ with the inverse limit of the groups $H^n(A_i; K)$ as an abelian group.
There is no finite-dimensionality or separation assumption on these spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, states this for a CW exhaustion
and rational or prime-field coefficients. The compactly cofinal, arbitrary-field form is derived
here. -/
public def restrictionIso (hc : ∀ L : Set X, IsCompact L → ∃ i, L ⊆ A i) (n : ℕ) :
    (singularCohomologyFunctor (AddCommGrpCat.of K) n).obj (op X) ≅
      limit (restrictionSystem K A hA n) :=
  letI := res_iso K A hA hc n
  asIso (res K A hA n)
/-- **The inverse-limit coordinate is restriction to the subspace.**
For a compactly cofinal increasing sequence of subspaces and coefficients in a field,
projection of the degree-$n$ comparison to stage $i$ is pullback by $A_i\hookrightarrow X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, for the restriction map in the
CW, prime-field and rational cases; the same formula in this generality is derived here. -/
public theorem restrictionIso_π (hc : ∀ L : Set X, IsCompact L → ∃ i, L ⊆ A i) (n i : ℕ) :
    (restrictionIso K A hA hc n).hom ≫ limit.π _ (op i) =
      (singularCohomologyFunctor (AddCommGrpCat.of K) n).map (TopCat.subspaceIncl (A i)).op :=
  res_π K A hA n i
/-- **Field cohomology of an increasing union of CW subcomplexes.**
Let a Hausdorff CW complex $X$ be the union of increasing CW subcomplexes $B_i$. For every
field $K$ and every degree $n\geq0$, the restriction map from $H^n(X; K)$ to the inverse limit
of the $H^n(B_i; K)$ is an isomorphism. The subcomplexes need not be finite.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, for $K=\mathbb Q$ or a prime field.
The extension to arbitrary fields is derived here. -/
public def cwRestrictionIso [T2Space X] [CWComplex (Set.univ : Set X)]
    (B : ℕ → RelCWComplex.Subcomplex (Set.univ : Set X))
    (hB : Monotone fun j ↦ (B j : Set X)) (hU : (⋃ j, (B j : Set X)) = Set.univ) (n : ℕ) :
    (singularCohomologyFunctor (AddCommGrpCat.of K) n).obj (op X) ≅
      limit (restrictionSystem K (fun j ↦ (B j : Set X)) hB n) :=
  restrictionIso K _ hB (compactStage B hB hU) n

/-- **Projection from the CW limit is pullback by the subcomplex inclusion.**
For an increasing CW exhaustion of a Hausdorff CW complex, the $i$-th coordinate of the
field-coefficient comparison in any nonnegative degree is the usual singular restriction map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, for the coordinates of the
comparison with rational or prime-field coefficients; arbitrary fields are a derived extension. -/
public theorem cwRestrictionIso_π [T2Space X] [CWComplex (Set.univ : Set X)]
    (B : ℕ → RelCWComplex.Subcomplex (Set.univ : Set X))
    (hB : Monotone fun j ↦ (B j : Set X)) (hU : (⋃ j, (B j : Set X)) = Set.univ) (n i : ℕ) :
    (cwRestrictionIso K B hB hU n).hom ≫ limit.π _ (op i) =
      (singularCohomologyFunctor (AddCommGrpCat.of K) n).map
        (TopCat.subspaceIncl (X := X) (B i : Set X)).op :=
  restrictionIso_π K _ hB (compactStage B hB hU) n i

/-- **Compatible classes on an exhaustion glue uniquely.**
Suppose every compact subset of a space belongs to one member of an increasing sequence of
subspaces. For a field $K$, every family of degree-$n$ cohomology classes on the subspaces
that agrees under restriction comes from a unique global class. Compatibility is required of
the classes, not of chosen cocycles.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=321),
author's online edition, §3.F, Proposition 3F.5, pp. 312–313, for the inverse-limit formulation
for CW subcomplexes over the rationals and prime fields. This elementwise extension is derived. -/
public theorem existsUnique_restrictions (hc : ∀ L : Set X, IsCompact L → ∃ i, L ⊆ A i) (n : ℕ)
    (a : ∀ i, (singularCohomologyFunctor (AddCommGrpCat.of K) n).obj (op (TopCat.of (A i))))
    (ha : ∀ i j (h : i ≤ j), (singularCohomologyFunctor (AddCommGrpCat.of K) n).map
      (TopCat.subspaceInclOfSubset (X := X) (hA h)).op (a j) = a i) :
    ∃! x, ∀ i, (singularCohomologyFunctor (AddCommGrpCat.of K) n).map
      (TopCat.subspaceIncl (A i)).op x = a i := by
  obtain ⟨x, hx⟩ := global_class K A hA hc n a ha
  exact ⟨x, hx, fun y hy ↦ jointly_classes K A hA hc n y x fun j ↦ (hy j).trans (hx j).symm⟩

end AlgebraicTopology.CohomologyExhaustion

end
