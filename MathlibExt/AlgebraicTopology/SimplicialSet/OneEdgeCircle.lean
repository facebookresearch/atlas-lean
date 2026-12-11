/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public
import MathlibExt.AlgebraicTopology.SpectraSource.AlgebraicTopology.SimplicialSet.Pointed.Circle
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# The generator of the one-edge simplicial circle

Work with the coequalizer of the endpoints of the standard simplicial interval. Counting the
zeros of a monotone map to the ordered pair identifies the two constant simplices and keeps
every interior cut. The unique nondegenerate edge gives the generator in ordinary homology.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Example 2.2, p. 106. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

namespace SSet.S1

private abbrev q := MathlibExt.SpectraSource.SSet.S1.quotient
private abbrev cutEquiv (n : ℕ) : Fin (n + 2) ≃ (Δ[1] : SSet.{0}) _⦋n⦌ :=
  SimplexCategory.toMk₁Equiv.trans stdSimplex.objEquiv.symm
private abbrev wrap {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i = Fin.last (n + 1) then 0 else i.castPred h
private lemma wrap_castSucc {n : ℕ} (i : Fin (n + 1)) : wrap i.castSucc = i := by
  simp [wrap]

private lemma extremes (n : ℕ) (x : (Δ[0] : SSet.{0}) _⦋n⦌) :
    (stdSimplex.δ (0 : Fin 2)).app _ x = stdSimplex.objMk₁ 0 ∧
    (stdSimplex.δ (1 : Fin 2)).app _ x = stdSimplex.objMk₁ (Fin.last (n + 1)) := by
  constructor
  · rw [stdSimplex.δ_zero_eq_const]; ext j : 1
    change (1 : Fin 2) = if j.castSucc < 0 then 0 else 1
    simp
  · rw [stdSimplex.δ_one_eq_const]; ext j : 1
    change (0 : Fin 2) = if j.castSucc < Fin.last (n + 1) then 0 else 1
    simp [Fin.castSucc_lt_last]

private lemma identify : stdSimplex.δ (0 : Fin 2) ≫ q = stdSimplex.δ 1 ≫ q :=
  (MathlibExt.SpectraSource.SSet.S1.δ_quotient 0).trans
    (MathlibExt.SpectraSource.SSet.S1.δ_quotient 1).symm

private def quotientColimit : IsColimit (Cofork.ofπ q identify) :=
  Cofork.IsColimit.mk _ (fun s => MathlibExt.SpectraSource.SSet.S1.desc s.π s.condition)
    (fun _ => MathlibExt.SpectraSource.SSet.S1.quotient_desc ..) (fun _ _ hm =>
      MathlibExt.SpectraSource.SSet.S1.hom_ext
        (hm.trans (MathlibExt.SpectraSource.SSet.S1.quotient_desc ..).symm))

private lemma collapse_last (n : ℕ) : q.app _ (stdSimplex.objMk₁ (Fin.last (n + 1))) =
    q.app _ (stdSimplex.objMk₁ (0 : Fin (n + 2))) := by
  let x := stdSimplex.const 0 0 (op ⦋n⦌)
  rw [← (extremes n x).2, ← (extremes n x).1]
  exact congrArg (fun f : Δ[0] ⟶ S1 => f.app _ x)
    identify.symm

private def tag (n : ℕ) : (Δ[1] : SSet.{0}) _⦋n⦌ ⟶ Fin (n + 1) :=
  TypeCat.ofHom (fun x => wrap ((cutEquiv n).symm x))

private lemma tag_cut (n : ℕ) (i : Fin (n + 2)) : tag n (stdSimplex.objMk₁ i) = wrap i :=
  congrArg wrap ((cutEquiv n).symm_apply_apply i)

private abbrev ev (n : ℕ) := SSet.evaluation.obj (op ⦋n⦌)
private lemma tag_condition (n : ℕ) : (ev n).map (stdSimplex.δ (0 : Fin 2)) ≫ tag n =
    (ev n).map (stdSimplex.δ (1 : Fin 2)) ≫ tag n := by
  apply ConcreteCategory.hom_ext; intro x
  change tag n ((stdSimplex.δ (0 : Fin 2)).app _ x) = tag n ((stdSimplex.δ (1 : Fin 2)).app _ x)
  rw [(extremes n x).1, (extremes n x).2, tag_cut, tag_cut]
  simp [wrap, Fin.ext_iff]

private def decode (n : ℕ) : S1 _⦋n⦌ ⟶ Fin (n + 1) :=
  (isColimitCoforkMapOfIsColimit (ev n) _ quotientColimit).desc
    (Cofork.ofπ (tag n) (tag_condition n))

private lemma decode_q (n : ℕ) (x : Δ[1] _⦋n⦌) : decode n (q.app _ x) = tag n x := by
  have h := (isColimitCoforkMapOfIsColimit (ev n) _ quotientColimit).fac
    (Cofork.ofπ (tag n) (tag_condition n)) WalkingParallelPair.one
  exact congrArg (fun f : Δ[1] _⦋n⦌ ⟶ Fin (n + 1) => f x) h

/-- **Cut coordinates for the simplices of the one-edge circle.** For $n\ge0$, the
$n$-simplices of the simplicial interval with its endpoints identified are indexed by
$0,\ldots,n$. Index zero is the constant simplex; index $i>0$ is the image of the monotone
map taking its first $i$ vertices to zero and its remaining vertices to one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the circle with one vertex and one edge as a
Δ-complex. The coordinates including all degenerate simplices are derived here. -/
def cutCoordinates (n : ℕ) : Fin (n + 1) ≃ S1 _⦋n⦌ where
  toFun i := q.app _ (stdSimplex.objMk₁ i.castSucc)
  invFun := decode n
  left_inv i := (decode_q n _).trans ((tag_cut n _).trans (wrap_castSucc i))
  right_inv x := by
    obtain ⟨y, rfl⟩ := (CategoryTheory.epi_iff_surjective (q.app _)).mp inferInstance x
    obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective y
    rw [decode_q, tag_cut]
    induction i using Fin.lastCases with
    | cast i => rw [wrap_castSucc]
    | last => simpa [wrap] using (collapse_last n).symm

private lemma coordinates_q (n : ℕ) (i : Fin (n + 1)) :
    cutCoordinates n i = q.app _ (stdSimplex.objMk₁ i.castSucc) := rfl

/-- **The interval quotient identifies exactly the two endpoint cuts.** In degree $n$, the
quotient from the standard simplicial interval to the one-edge circle sends an interval
simplex with $i$ initial zeros to cut coordinate $i$ modulo $n+1$. The constant zero and
constant one simplices have the same image; all the interior cuts remain distinct.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the identification of the two ends. The
quotient formula in every simplicial degree is derived here. -/
theorem quotient_cut (n : ℕ) (i : Fin (n + 2)) :
    MathlibExt.SpectraSource.SSet.S1.quotient.app _ (stdSimplex.objMk₁ i) =
      cutCoordinates n ⟨i.val % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
  induction i using Fin.lastCases with
  | last => simpa [coordinates_q] using collapse_last n
  | cast j => simp [coordinates_q, Nat.mod_eq_of_lt j.isLt]

/-- **Deleting a vertex in the cut coordinates of the simplicial circle.** An $(n+1)$-simplex
of the one-edge circle has a cut index $i$ between zero and $n+1$. Deleting vertex $j$
subtracts one from the cut if $j<i$ and leaves it unchanged otherwise. The two endpoint
indices $0$ and $n+1$ of the resulting interval simplex denote the same constant simplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the one-edge Δ-complex. The formula for faces
in all simplicial degrees is derived here. -/
theorem face_cutCoordinates {n : ℕ} (i j : Fin (n + 2)) :
    S1.δ j (cutCoordinates (n + 1) i) =
      cutCoordinates n ⟨(if j < i then i.val - 1 else i.val) % (n + 1),
        Nat.mod_lt _ (by omega)⟩ := by
  rw [coordinates_q, ← SSet.δ_naturality_apply]
  by_cases h : j < i
  · rw [stdSimplex.δ_objMk₁_of_lt _ _ (show j.castSucc < i.castSucc from h)]
    have h' : i.val - 1 < n + 1 := by omega
    simp only [ite_eq_left h, Nat.mod_eq_of_lt h', coordinates_q]
    congr 2
  · have hj : i.castSucc ≤ j.castSucc := le_of_not_gt h
    rw [stdSimplex.δ_objMk₁_of_le _ _ hj]
    by_cases hi : i = Fin.last (n + 1)
    · subst i
      simpa [h, coordinates_q] using collapse_last n
    · have hi' : i.val < n + 1 := (Fin.lt_last_iff_ne_last.mpr hi)
      simp only [ite_eq_right h, Nat.mod_eq_of_lt hi', coordinates_q]
      congr 2

/-- **Repeating a vertex in the cut coordinates of the simplicial circle.** Repeating vertex
$j$ of an $n$-simplex in the one-edge circle increases its cut index $i$ by one if $j<i$,
and leaves it unchanged otherwise. In particular repeating any vertex of the constant
simplex again gives the constant simplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the one-edge Δ-complex. The formula for
simplicial degeneracies is derived here. -/
theorem degeneracy_cutCoordinates {n : ℕ} (i j : Fin (n + 1)) :
    S1.σ j (cutCoordinates n i) =
      cutCoordinates (n + 1) (if j < i then i.succ else i.castSucc) := by
  rw [coordinates_q, ← SSet.σ_naturality_apply]
  by_cases h : j < i
  · rw [stdSimplex.σ_objMk₁_of_lt _ _ (show j.castSucc < i.castSucc from h), ite_eq_left h,
      coordinates_q]
    rfl
  · rw [stdSimplex.σ_objMk₁_of_le _ _ (show i.castSucc ≤ j.castSucc from le_of_not_gt h),
      ite_eq_right h, coordinates_q]

private abbrev vertex := cutCoordinates 0 0
private abbrev generator := cutCoordinates 1 1

private lemma singletonVertex (x : S1 _⦋0⦌) : x = vertex := by
  obtain ⟨i, rfl⟩ := (cutCoordinates 0).surjective x
  rw [@Subsingleton.elim (Fin 1) _ i 0]

private lemma σ_vertex : S1.σ 0 vertex = cutCoordinates 1 0 :=
  degeneracy_cutCoordinates 0 0

private lemma edge_cases (x : S1 _⦋1⦌) : x = S1.σ 0 vertex ∨ x = generator := by
  obtain ⟨i, rfl⟩ := (cutCoordinates 1).surjective x
  fin_cases i
  · exact Or.inl σ_vertex.symm
  · exact Or.inr rfl

private lemma generator_nondegenerate : generator ∈ S1.nonDegenerate 1 := by
  intro h
  rw [S1.degenerate_eq_iUnion_range_σ] at h
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp h
  rw [@Subsingleton.elim (Fin 1) _ i 0, singletonVertex x, σ_vertex] at hx
  exact (by decide : (0 : Fin 2) ≠ 1) ((cutCoordinates 1).injective hx)

instance instHasDimensionLTTwo : S1.HasDimensionLT 2 := hasDimensionLT_of_epi q 2

instance instIsConnected : S1.IsConnected := by
  apply (isConnected_iff _).mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨vertex⟩⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  exact congrArg π₀.mk ((singletonVertex x).trans (singletonVertex y).symm)

private lemma generator_eq : generator = yonedaEquiv q := by
  rw [show generator = q.app _ (stdSimplex.objMk₁ (1 : Fin 3)) from rfl,
    ← Category.id_comp q, yonedaEquiv_comp]
  change q.app _ _ = q.app _ _
  congr 1
  ext j : 1; fin_cases j <;> rfl

private lemma map_ext {X : SSet} {f g : S1 ⟶ X} (h : f.app _ generator = g.app _ generator) :
    f = g := by
  apply MathlibExt.SpectraSource.SSet.S1.hom_ext
  apply yonedaEquiv.injective
  simpa only [yonedaEquiv_comp, ← generator_eq] using h

/-- **Strict simplicial self-maps of the one-edge circle.** Every simplicial map from the
interval with its two endpoints identified to itself is either the identity or constant at
its unique vertex. This concerns strict maps of this particular simplicial model, not all
continuous maps of a topological circle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the one-vertex, one-edge Δ-complex. The
classification of strict self-maps of the simplicial set is derived here. -/
theorem endomorphism_eq (f : S1 ⟶ S1) : f = 𝟙 _ ∨ f = const (cutCoordinates 0 0) := by
  obtain hc | hi := edge_cases (f.app _ generator)
  · refine Or.inr (map_ext (g := const vertex) (hc.trans ?_))
    exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => S1.map t.op vertex) (Subsingleton.elim _ _)
  · exact Or.inl (map_ext (g := 𝟙 _) hi)

@[instance_reducible] private def uniqueEdge : Unique (S1.nonDegenerate 1) where
  default := ⟨generator, generator_nondegenerate⟩
  uniq x := by
    apply Subtype.ext
    obtain hc | hi := edge_cases x.val
    · exact (x.property (hc ▸ S1.σ_mem_degenerate 0 vertex)).elim
    · exact hi

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C)
private abbrev N := S1.normalizedChainComplex R
private abbrev g := S1.ιNormalizedChainComplex (R := R) generator

private lemma generator_iso : IsIso (g R) := by
  let _ := uniqueEdge
  let e := (Cofan.isColimitMkOfUnique (Iso.refl R) (S1.nonDegenerate 1)).coconePointUniqueUpToIso
    (S1.isColimitCofanNormalizedChainComplex R 1)
  have he : 𝟙 R ≫ e.hom = g R :=
    (Cofan.isColimitMkOfUnique (Iso.refl R) (S1.nonDegenerate 1)).comp_coconePointUniqueUpToIso_hom
      (S1.isColimitCofanNormalizedChainComplex R 1) (Discrete.mk (default : S1.nonDegenerate 1))
  rw [← he]; infer_instance

private lemma d_one : (N R).d 1 0 = 0 := by
  have hi := generator_iso R
  apply (cancel_epi (g R)).mp
  erw [SSet.ιNormalizedChainComplex_d, Fin.sum_univ_two, singletonVertex (S1.δ 0 generator),
    singletonVertex (S1.δ 1 generator)]
  simp

private lemma loop_cycle {X : SSet.{0}} (x : X _⦋1⦌) (h : X.δ 0 x = X.δ 1 x) :
    X.ιChainComplex x ≫ (X.chainComplex R).d 1 0 = 0 := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two, h]; simp

variable [CategoryWithHomology C]

private abbrev loop {X : SSet.{0}} (x : X _⦋1⦌) (h : X.δ 0 x = X.δ 1 x) :=
  (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (loop_cycle R x h) ≫
    (X.chainComplex R).homologyπ 1
private lemma ends_eq : S1.δ 0 generator = S1.δ 1 generator :=
  (singletonVertex _).trans (singletonVertex _).symm

private lemma class_iso : IsIso (loop R generator ends_eq) := by
  let φ := S1.toNormalizedChainComplex R
  have hg := generator_iso R
  have hd := d_one R
  have hz := S1.isZero_normalizedChainComplex_X_of_hasDimensionLT R 2 2
  have hπ := (N R).isIso_homologyπ 2 1 (by simp) (hz.eq_of_src _ _)
  have hi := (N R).isIso_iCycles 1 0 (by simp) hd
  let u := (N R).liftCycles (g R) 0 (by simp) (by rw [hd, comp_zero])
  have hu : IsIso u := IsIso.of_isIso_fac_right ((N R).liftCycles_i (g R) 0 (by simp) _)
  have hφ : IsIso (homologyMap φ 1) := (quasiIsoAt_iff_isIso_homologyMap φ 1).mp inferInstance
  apply IsIso.of_isIso_fac_right (f := homologyMap φ 1) (h := u ≫ (N R).homologyπ 1)
  dsimp only [loop]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]
  congr 1
  apply (cancel_mono ((N R).iCycles 1)).mp
  erw [liftCycles_i, liftCycles_i, SSet.ιChainComplex_toNormalizedChainComplex_f]

/-- **The loop edge generates the first homology of the simplicial circle.** Let $R$ be an
object of a preadditive category with homology and the coproducts required for simplicial
chains. The class of the oriented nondegenerate edge gives an isomorphism from $R$ to the
ordinary first simplicial homology of the interval with endpoints identified.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the integral generator in the one-edge
Δ-complex. Its identification in simplicial homology with coefficient objects is derived here. -/
def edgeHomologyIso : R ≅ S1.homology R 1 := @asIso _ _ _ _ _ (class_iso R)

/-- **A map out of the simplicial circle takes its generator to the image edge class.**
Let $f$ map the one-edge simplicial circle to a simplicial set $X$. For coefficients in an
object of a preadditive category with homology and the required coproducts, the image of the
first homology generator is represented in ordinary simplicial chains by the oriented edge
$f(e)$ of $X$, where $e$ is the nondegenerate circle edge.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the integral circle generator. The image
formula for maps of simplicial sets with coefficient objects is derived here. -/
theorem edgeHomologyIso_map {X : SSet.{0}} (f : S1 ⟶ X) :
    (edgeHomologyIso R).hom ≫ SSet.homologyMap f R 1 =
      (X.chainComplex R).liftCycles (X.ιChainComplex (f.app _ (cutCoordinates 1 1))) 0 (by simp)
        (by apply loop_cycle; rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ends_eq]) ≫
        (X.chainComplex R).homologyπ 1 := by
  change (loop R generator ends_eq) ≫ homologyMap (SSet.chainComplexMap f R) 1 = _
  dsimp only [loop]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]
  congr 1
  apply (cancel_mono ((X.chainComplex R).iCycles 1)).mp
  erw [liftCycles_i, liftCycles_i, SSet.ι_chainComplexMap_f]

/-- **Ordinary homology of the one-edge simplicial circle.** For coefficients $R$ in a
preadditive category with homology and the required coproducts, the augmentation identifies
ordinary degree-zero homology with $R$, the oriented edge identifies degree-one homology
with $R$, and all homology in degrees at least two vanishes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for integral Δ-complex homology. The simplicial-set
calculation with coefficient objects is derived here. -/
theorem homology_calculation : IsIso (S1.homology₀ε R) ∧ IsIso (edgeHomologyIso R).hom ∧
    ∀ n : ℕ, 2 ≤ n → IsZero (S1.homology R n) :=
  ⟨inferInstance, inferInstance, fun n h => S1.isZero_homology_of_hasDimensionLT R n 2 h⟩

private lemma const_zero : SSet.homologyMap (const (X := S1) vertex) R 1 = 0 := by
  let p : S1 ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hz := (Δ[0] : SSet).isZero_homology_of_hasDimensionLT R 1 1
  rw [← SSet.comp_const p vertex, SSet.homologyMap_comp, hz.eq_of_src
    (SSet.homologyMap (const (X := Δ[0]) vertex) R 1) 0, comp_zero]

/-- **First homology distinguishes the two strict self-maps of the one-edge circle.**
For any nonzero coefficient object $R$ of a preadditive category with homology and the
required coproducts, the action of strict simplicial self-maps of the one-edge circle on
$H_1(-;R)$ is faithful. Its image consists of precisely the identity and the zero morphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.2, p. 106, for the integral homology calculation. The action
on strict simplicial endomorphisms and its faithfulness are derived here. -/
theorem faithful_action (hR : ¬ IsZero R) :
    Function.Injective (fun f : S1 ⟶ S1 => SSet.homologyMap f R 1) ∧
      Set.range (fun f : S1 ⟶ S1 => SSet.homologyMap f R 1) = {𝟙 _, 0} := by
  have hne : 𝟙 (S1.homology R 1) ≠ 0 := fun h =>
    hR (((IsZero.iff_id_eq_zero _).mpr h).of_iso (edgeHomologyIso R))
  constructor
  · intro f g h
    rcases endomorphism_eq f with rfl | rfl <;> rcases endomorphism_eq g with rfl | rfl
    · rfl
    · exact (hne ((SSet.homologyMap_id _ _ _).symm.trans (h.trans (const_zero R)))).elim
    · exact (hne ((SSet.homologyMap_id _ _ _).symm.trans (h.symm.trans (const_zero R)))).elim
    · rfl
  · ext a
    constructor
    · rintro ⟨f, rfl⟩
      rcases endomorphism_eq f with rfl | rfl
      · exact Or.inl (SSet.homologyMap_id ..)
      · exact Or.inr (const_zero R)
    · rintro (rfl | h)
      · exact ⟨𝟙 _, SSet.homologyMap_id ..⟩
      · exact ⟨const vertex, (const_zero R).trans h.symm⟩

end SSet.S1
