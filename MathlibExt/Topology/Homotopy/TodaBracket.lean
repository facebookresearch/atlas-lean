/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.SuspensionHomomorphism
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Triple Toda brackets and their indeterminacy

A. Hatcher, *Algebraic Topology*, §4.2, pp. 387–388 and Exercise 39, p. 392.
We glue the two nullhomotopies in based mapping spaces. Paths run from the constant map
to the composite, and the first half of the resulting loop traverses the postcomposed
nullhomotopy. Actual cylinder nullhomotopies give the reduced-suspension map by descent,
without local compactness. Fundamental-group multiplication traverses the right factor first.
-/

public section
open CategoryTheory Topology ContinuousMap Set Function
open scoped unitInterval Pointwise
noncomputable section

namespace TodaBracket
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

-- Based continuous maps carry the subspace topology from the compact-open topology.

abbrev Based (w : W) (x : X) := {F : C(W, X) // F w = x}

abbrev base (w : W) (x : X) : Based w x := ⟨.const W x, rfl⟩

abbrev asBased (w : W) (f : C(W, X)) : Based w (f w) := ⟨f, rfl⟩

abbrev LoopGroup (w : W) (x : X) := FundamentalGroup (Based w x) (base w x)

-- Postcomposition and precomposition respect the marked points.

@[expose] def post (w : W) (y : Y) (h : C(Y, Z)) : C(Based w y, Based w (h y)) where
  toFun a := ⟨h.comp a.val, congrArg h a.property⟩
  continuous_toFun := ((continuous_postcomp h).comp continuous_subtype_val).subtype_mk _

@[expose] def pre (w : W) (f : C(W, X)) (z : Z) : C(Based (f w) z, Based w z) where
  toFun b := ⟨b.val.comp f, b.property⟩
  continuous_toFun := ((continuous_precomp f).comp continuous_subtype_val).subtype_mk _

abbrev Null (w : W) (f : C(W, X)) := Path (base w (f w)) (asBased w f)

abbrev NullClass (w : W) (f : C(W, X)) :=
  Path.Homotopic.Quotient (base w (f w)) (asBased w f)

variable (w : W) (f : C(W, X)) (g : C(X, Y)) (h : C(Y, Z))

/-- **The Toda loop obtained by gluing two nullhomotopies.** For three composable based maps,
choose based nullhomotopies of the two successive composites, directed from constant
to composite. Postcompose the first with the last map and follow it by the reverse
of the second precomposed with the first map. The triple composite is their common
seam, so the result is a loop at the constant map in the based mapping space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, for the two-cone construction. The based
mapping-space model and its orientation convention are used here. -/
def pasted (A : Null w (g.comp f)) (B : Null (f w) (h.comp g)) :
    Path (base w (h (g (f w)))) (base w (h (g (f w)))) :=
  (A.map (post w (g (f w)) h).continuous).trans (B.map (pre w f (h (g (f w)))).continuous).symm

-- The corresponding value only uses endpoint-fixed homotopy classes of the two paths.

@[expose] def value (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g)) :
    LoopGroup w (h (g (f w))) :=
  FundamentalGroup.fromPath ((A.map (post w (g (f w)) h)).trans (B.map (pre w f _)).symm)

theorem value_mk (A : Null w (g.comp f)) (B : Null (f w) (h.comp g)) :
    value w f g h (.mk A) (.mk B) = FundamentalGroup.fromPath (.mk (pasted w f g h A B)) := by rfl

/-- **The triple Toda bracket is a set of classes.** Keep the three based maps fixed.
Each pair of nullhomotopies of the adjacent composites gives a loop of based maps at
the constant map. The bracket consists of all the resulting loop classes; it is empty
when one composite has no null path in its based mapping space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, for dependence on the two nullhomotopies. This
set-valued formulation uses based compact-open mapping spaces. -/
def values : Set (LoopGroup w (h (g (f w)))) :=
  {a | ∃ (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g)), a = value w f g h A B}

-- Curry a jointly continuous based nullhomotopy. This direction needs no compactness.
def pathOfNull (w : W) (f : C(W, X)) (H : (ContinuousMap.const W (f w)).HomotopyRel f {w}) :
    Null w f where
  toFun t := ⟨H.toHomotopy.curry t, H.eq_fst t rfl⟩
  continuous_toFun := H.toHomotopy.curry.continuous.subtype_mk _
  source' := Subtype.ext H.toHomotopy.curry_zero
  target' := Subtype.ext H.toHomotopy.curry_one

private def nullOfPath (w : W) (f : C(W, X)) [LocallyCompactPair W X] (p : Null w f) :
    (ContinuousMap.const W (f w)).HomotopyRel f {w} where
  toFun u := (p u.1).val u.2
  continuous_toFun := continuous_eval.comp
    (((continuous_subtype_val.comp p.continuous).comp continuous_fst).prodMk continuous_snd)
  map_zero_left a := congrArg (fun b : Based w (f w) ↦ b.val a) p.source
  map_one_left a := congrArg (fun b : Based w (f w) ↦ b.val a) p.target
  prop' := by rintro t _ rfl; exact (p t).property

theorem values_nonempty_of_nullhomotopies
    (A : (ContinuousMap.const W (g (f w))).HomotopyRel (g.comp f) {w})
    (B : (ContinuousMap.const X (h (g (f w)))).HomotopyRel (h.comp g) {f w}) :
    (values w f g h).Nonempty :=
  ⟨_, .mk (pathOfNull w _ A), .mk (pathOfNull (f w) _ B), rfl⟩

/-- **When is the based triple Toda bracket defined?** The bracket of a fixed triple
is nonempty exactly when both successive composites admit nullhomotopies fixing the
marked source point. Ordinary jointly continuous nullhomotopies always suffice. For the
converse, arbitrary paths of maps must be evaluated. For $W \to X \to Y \to Z$, local
compactness of $W$ and $X$ suffices; only the pairs $(W,Y)$ and $(X,Z)$ are needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, introduces the construction for null composites.
The based nonemptiness criterion for ordinary mapping spaces is derived here. -/
theorem values_nonempty_iff [LocallyCompactPair W Y] [LocallyCompactPair X Z] :
    (values w f g h).Nonempty ↔ (ContinuousMap.const W (g (f w))).HomotopicRel (g.comp f) {w} ∧
      (ContinuousMap.const X (h (g (f w)))).HomotopicRel (h.comp g) {f w} := by
  constructor
  · rintro ⟨_, A, B, rfl⟩
    obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective A
    obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective B
    exact ⟨⟨nullOfPath w _ a⟩, ⟨nullOfPath (f w) _ b⟩⟩
  · rintro ⟨⟨A⟩, ⟨B⟩⟩
    exact values_nonempty_of_nullhomotopies w f g h A B

-- The codomains explicitly name the constant based map.

abbrev preLoops (w : W) (f : C(W, X)) (z : Z) : LoopGroup (f w) z →* LoopGroup w z :=
  FundamentalGroup.map (pre w f z) (base (f w) z)

abbrev postLoops (w : W) (y : Y) (h : C(Y, Z)) : LoopGroup w y →* LoopGroup w (h y) :=
  FundamentalGroup.map (post w y h) (base w y)

private lemma mapTrans {x₀ x₁ x₂ : X} (a : Path.Homotopic.Quotient x₀ x₁)
    (b : Path.Homotopic.Quotient x₁ x₂) (k : C(X, Y)) :
    (a.trans b).map k = (a.map k).trans (b.map k) :=
  (FundamentalGroupoid.map k).map_comp (FundamentalGroupoid.fromPath a)
    (FundamentalGroupoid.fromPath b)

private lemma revTrans {x₀ x₁ x₂ : X} (a : Path.Homotopic.Quotient x₀ x₁)
    (b : Path.Homotopic.Quotient x₁ x₂) : (a.trans b).symm = b.symm.trans a.symm := by
  let p := FundamentalGroupoid.fromPath a
  let q := FundamentalGroupoid.fromPath b
  change Groupoid.inv (p ≫ q) = Groupoid.inv q ≫ Groupoid.inv p
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]

private lemma vary (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g))
    (u : LoopGroup w (g (f w))) (v : LoopGroup (f w) (h (g (f w)))) :
    value w f g h (u.toPath.trans A) (v.toPath.trans B) =
      (preLoops w f (h (g (f w))) v)⁻¹ * value w f g h A B *
        postLoops w (g (f w)) h u := by
  let F := pre w f (h (g (f w)))
  let H := post w (g (f w)) h
  apply End.ext
  change ((u.toPath.trans A).map H).trans ((v.toPath.trans B).map F).symm =
    (u.toPath.map H).trans (((A.map H).trans (B.map F).symm).trans (v.toPath.map F).symm)
  simp only [mapTrans, revTrans]
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    (congrArg (Path.Homotopic.Quotient.trans _) (Path.Homotopic.Quotient.trans_assoc _ _ _).symm)

/-- **The unstable Toda bracket is a double coset.** Once two based nullhomotopies of
the adjacent composites have been chosen, every other bracket value is obtained by
multiplying their value on the left by a loop class induced by precomposition with the
first map and on the right by a loop class induced by postcomposition with the last
map. Every such pair of multipliers occurs. No commutativity is assumed.

Source: Derived here from the nullhomotopy choices in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.2, p. 387. Exercise 39, p. 392, poses the stable indeterminacy question. -/
theorem double_coset (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g)) :
    values w f g h = DoubleCoset.doubleCoset (value w f g h A B)
      (preLoops w f (h (g (f w)))).range
      (postLoops w (g (f w)) h).range := by
  ext a; rw [DoubleCoset.mem_doubleCoset]; constructor
  · rintro ⟨A', B', rfl⟩
    let u : LoopGroup w (g (f w)) := .fromPath (A'.trans A.symm)
    let v : LoopGroup (f w) (h (g (f w))) := .fromPath (B'.trans B.symm)
    refine ⟨_, ⟨v⁻¹, map_inv ..⟩, _, ⟨u, rfl⟩, ?_⟩
    convert vary w f g h A B u v using 1
    congr 1
    · change A' = (A'.trans A.symm).trans A; simp
    · change B' = (B'.trans B.symm).trans B; simp
  · rintro ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
    refine ⟨u.toPath.trans A, (v⁻¹).toPath.trans B, ?_⟩
    rw [vary, map_inv, inv_inv]

-- Representatives and homotopies on the actual reduced suspension. Evaluation is
-- continuous for locally compact W; the descent of a homotopy uses I × proj.

section Suspension
variable (w : W) (z : Z) [LocallyCompactPair W Z]

private abbrev cyl : C(I × W, ReducedSuspension w) :=
  ⟨ReducedSuspension.proj w, (ReducedSuspension.isQuotientMap_proj w).continuous⟩

omit [LocallyCompactPair W Z] in
private theorem on_rim (p : Path (base w z) (base w z)) (u : I × W)
    (hu : u.1 = 0 ∨ u.1 = 1 ∨ u.2 = w) : (p u.1).val u.2 = z := by
  rcases hu with h | h | h
  · rw [h, p.source]; rfl
  · rw [h, p.target]; rfl
  · rw [h]; exact (p u.1).property

private def evaluate (p : Path (base w z) (base w z)) : C(I × W, Z) where
  toFun u := (p u.1).val u.2
  continuous_toFun := continuous_eval.comp
    (((continuous_subtype_val.comp p.continuous).comp continuous_fst).prodMk continuous_snd)

private lemma same_fiber (p : Path (base w z) (base w z)) :
    FactorsThrough (evaluate w z p) (cyl w) := by
  intro a b eq
  rcases (ReducedSuspension.proj_eq_iff w a b).mp eq with rfl | ⟨ha, hb⟩
  · rfl
  · exact (on_rim w z p a ha).trans (on_rim w z p b hb).symm

/-- **A loop of based maps gives a map of the reduced suspension.** Evaluate a loop
of maps $W\to Z$ based at the constant map on the interval times $W$. Its value at
both ends and along the marked line is the basepoint of $Z$, so evaluation descends
to the reduced suspension. For the ordinary quotient and compact-open topologies,
the locally compact pair hypothesis ensures evaluation is continuous; local compactness
of $W$ suffices.

Source: This based mapping-space model is derived from the two-cone construction in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387. -/
def realize (p : Path (base w z) (base w z)) : C(ReducedSuspension w, Z) :=
  (show IsQuotientMap (cyl w) from ReducedSuspension.isQuotientMap_proj w).lift
    (evaluate w z p) (same_fiber w z p)

theorem realize_proj (p : Path (base w z) (base w z)) (t : I) (a : W) :
    realize w z p (ReducedSuspension.proj w (t, a)) = (p t).val a :=
  DFunLike.congr_fun
    ((show IsQuotientMap (cyl w) from ReducedSuspension.isQuotientMap_proj w).lift_comp
      (evaluate w z p) (same_fiber w z p)) (t, a)

@[simp] theorem realize_point (p : Path (base w z) (base w z)) :
    realize w z p (ReducedSuspension.point w) = z := by
  rw [← (ReducedSuspension.proj_eq_point_iff w 0 w).mpr (Or.inl rfl), realize_proj, p.source]; rfl

private abbrev Q (w : W) : C(I × (I × W), I × ReducedSuspension w) :=
  ContinuousMap.prodMap (.id I) (cyl w)

omit [LocallyCompactPair W Z] in
private lemma quot (w : W) : IsQuotientMap (Q w) :=
  (ReducedSuspension.isQuotientMap_proj w).prodMap_right

private def homEval {p q : Path (base w z) (base w z)} (H : p.Homotopy q) : C(I × (I × W), Z) where
  toFun u := (H (u.1, u.2.1)).val u.2.2
  continuous_toFun := continuous_eval.comp ((continuous_subtype_val.comp
    (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))

private theorem homFactors {p q : Path (base w z) (base w z)} (H : p.Homotopy q) :
    FactorsThrough (homEval w z H) (Q w) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ he
  obtain rfl : s = t := congrArg Prod.fst he
  exact same_fiber w z (Path.Homotopy.eval H s) (congrArg Prod.snd he)

private def onHomotopy {p q : Path (base w z) (base w z)} (H : p.Homotopy q) :
    (realize w z p).HomotopyRel (realize w z q) {ReducedSuspension.point w} := by
  let F := (quot w).lift (homEval w z H) (homFactors w z H)
  have formula (s : I) (u : I × W) : F (s, (cyl w) u) = (H (s, u.1)).val u.2 :=
    DFunLike.congr_fun ((quot w).lift_comp (homEval w z H) (homFactors w z H)) (s, u)
  refine { toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · intro a; obtain ⟨u, rfl⟩ := (ReducedSuspension.isQuotientMap_proj w).surjective a
    exact (formula 0 u).trans ((congrArg (fun b : Based w z ↦ b.val u.2) (H.apply_zero u.1)).trans
      (realize_proj w z p u.1 u.2).symm)
  · intro a; obtain ⟨u, rfl⟩ := (ReducedSuspension.isQuotientMap_proj w).surjective a
    exact (formula 1 u).trans ((congrArg (fun b : Based w z ↦ b.val u.2) (H.apply_one u.1)).trans
      (realize_proj w z q u.1 u.2).symm)
  · rintro s _ rfl; change F (s, ReducedSuspension.point w) = _
    rw [realize_point, ← (ReducedSuspension.proj_eq_point_iff w 0 w).mpr (Or.inl rfl)]
    exact (formula s (0, w)).trans (H (s, 0)).property

-- Pull back a based homotopy to the interval-time cylinder and curry in W.

private def pullHomotopy {p q : Path (base w z) (base w z)}
    (H : (realize w z p).HomotopyRel (realize w z q) {ReducedSuspension.point w}) :
    p.Homotopy q := by
  let θ : C((I × I) × W, I × (I × W)) := ⟨_, (Homeomorph.prodAssoc I I W).continuous⟩
  let F := (H.toHomotopy.toContinuousMap.comp ((Q w).comp θ)).curry
  have fix (s : I) : H (s, ReducedSuspension.point w) = z :=
    (H.eq_fst s rfl).trans (realize_point ..)
  let G (u : I × I) : Based w z := ⟨F u, by
    change H (u.1, ReducedSuspension.proj w (u.2, w)) = z
    rw [(ReducedSuspension.proj_eq_point_iff ..).mpr (Or.inr (Or.inr rfl))]; exact fix _⟩
  refine { toFun := G, continuous_toFun := F.continuous.subtype_mk _, map_zero_left := ?_,
           map_one_left := ?_, prop' := ?_ }
  · intro t; apply Subtype.ext; apply ContinuousMap.ext; intro a
    exact (H.apply_zero _).trans (realize_proj w z p t a)
  · intro t; apply Subtype.ext; apply ContinuousMap.ext; intro a
    exact (H.apply_one _).trans (realize_proj w z q t a)
  · rintro s t (ht | ht) <;> change G (s, t) = p t
    · subst t; rw [p.source]; apply Subtype.ext; apply ContinuousMap.ext; intro a
      change H (s, ReducedSuspension.proj w (0, a)) = z
      rw [(ReducedSuspension.proj_eq_point_iff ..).mpr (Or.inl rfl)]; exact fix _
    · change t = 1 at ht; subst t; rw [p.target]
      apply Subtype.ext; apply ContinuousMap.ext; intro a
      change H (s, ReducedSuspension.proj w (1, a)) = z
      rw [(ReducedSuspension.proj_eq_point_iff ..).mpr (Or.inr (Or.inl rfl))]; exact fix _

/-- **The loop class detects based homotopy of suspension representatives.** Two loops
of based maps at the constant map have the same fundamental-group class exactly when
their maps out of the reduced suspension are homotopic fixing its marked point. Thus
the loop classes distinguish exactly the based homotopy classes of the realized
Toda representatives.

Source: This comparison is derived here for the model of the two-cone construction
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, assuming a locally compact pair for evaluation. -/
theorem realize_homotopicRel_iff (p q : Path (base w z) (base w z)) :
    (realize w z p).HomotopicRel (realize w z q) {ReducedSuspension.point w} ↔
      Path.Homotopic.Quotient.mk p = .mk q :=
  ⟨fun ⟨H⟩ ↦ Path.Homotopic.Quotient.eq.mpr ⟨pullHomotopy w z H⟩,
    fun e ↦ ⟨onHomotopy w z (Path.Homotopic.Quotient.exact e).some⟩⟩
end Suspension

section Ordinary
variable (A : (ContinuousMap.const W (g (f w))).HomotopyRel (g.comp f) {w})
  (B : (ContinuousMap.const X (h (g (f w)))).HomotopyRel (h.comp g) {f w})

-- This track is jointly continuous on the cylinder, not just a compact-open path.
private abbrev track :=
  (A.compContinuousMap h).toHomotopy.trans (B.toHomotopy.compContinuousMap f).symm

private lemma track_eval (t : I) (x : W) : track w f g h A B (t, x) =
    (pasted w f g h (pathOfNull w _ A) (pathOfNull (f w) _ B) t).val x := by
  let p : Null w (h.comp (g.comp f)) :=
    (pathOfNull w (g.comp f) A).map (post w (g (f w)) h).continuous
  let q : Null w (h.comp (g.comp f)) :=
    (pathOfNull (f w) (h.comp g) B).map (pre w f (h (g (f w)))).continuous
  change _ = ((p.trans q.symm) t).val x
  rw [track, Homotopy.trans_apply, Path.trans_apply p q.symm t]; split_ifs <;> rfl

private lemma track_factors : FactorsThrough (track w f g h A B).toContinuousMap (cyl w) := by
  let l := pasted w f g h (pathOfNull w _ A) (pathOfNull (f w) _ B)
  have rim (u : I × W) (hu : u.1 = 0 ∨ u.1 = 1 ∨ u.2 = w) :
      track w f g h A B u = h (g (f w)) :=
    (track_eval w f g h A B u.1 u.2).trans (on_rim w (h (g (f w))) l u hu)
  intro u v e; rcases (ReducedSuspension.proj_eq_iff w u v).mp e with rfl | ⟨hu, hv⟩
  · rfl
  · exact (rim u hu).trans (rim v hv).symm

/-- **Two ordinary nullhomotopies give a based Toda map on the reduced suspension.**
For three based maps $W\to X\to Y\to Z$, take jointly continuous based nullhomotopies
of the two adjacent composites, directed from constant to composite. On the first cone
use the first nullhomotopy followed by the last map; on the second cone use the second
nullhomotopy backwards after the first map. Their common equator is the triple composite.
The collapsed ends and basepoint line map to the marked point. No local compactness is
needed: the supplied homotopies are already continuous on the cylinders.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, for the two-cone formula. The based reduced-suspension
model and its comparison with the compact-open loop are given here. -/
def ofNullhomotopies : C(ReducedSuspension w, Z) :=
  (show IsQuotientMap (cyl w) from ReducedSuspension.isQuotientMap_proj w).lift
    (track w f g h A B).toContinuousMap (track_factors w f g h A B)

-- Read the geometric construction on every cylinder point, without uncurry hypotheses.
theorem ofNullhomotopies_proj (t : I) (x : W) :
    ofNullhomotopies w f g h A B (ReducedSuspension.proj w (t, x)) =
      ((A.compContinuousMap h).toHomotopy.trans (B.toHomotopy.compContinuousMap f).symm) (t, x) :=
  DFunLike.congr_fun
    ((show IsQuotientMap (cyl w) from ReducedSuspension.isQuotientMap_proj w).lift_comp
      (track w f g h A B).toContinuousMap (track_factors w f g h A B)) (t, x)

@[simp] theorem ofNullhomotopies_point :
    ofNullhomotopies w f g h A B (ReducedSuspension.point w) = h (g (f w)) := by
  rw [← (ReducedSuspension.proj_eq_point_iff w 0 w).mpr (Or.inl rfl), ofNullhomotopies_proj]
  exact ((track w f g h A B).apply_zero w)

theorem ofNullhomotopies_equator (x : W) :
    ofNullhomotopies w f g h A B
      (ReducedSuspension.proj w (⟨1 / 2, by constructor <;> norm_num⟩, x)) = h (g (f x)) := by
  rw [ofNullhomotopies_proj, Homotopy.trans_apply]; split_ifs with hle
  · change h (A (⟨2 * (1 / 2 : ℝ), _⟩, x)) = _
    rw [show (⟨2 * (1 / 2 : ℝ), _⟩ : I) = 1 from Subtype.ext (by norm_num), A.apply_one]; rfl
  · exact (hle (by norm_num)).elim

theorem ofNullhomotopies_eq_pasted (t : I) (x : W) :
    ofNullhomotopies w f g h A B (ReducedSuspension.proj w (t, x)) =
      (pasted w f g h (pathOfNull w _ A) (pathOfNull (f w) _ B) t).val x :=
  (ofNullhomotopies_proj w f g h A B t x).trans (track_eval w f g h A B t x)

theorem ofNullhomotopies_eq_realize [LocallyCompactPair W Z] :
    ofNullhomotopies w f g h A B =
      realize w (h (g (f w))) (pasted w f g h (pathOfNull w _ A) (pathOfNull (f w) _ B)) := by
  apply ContinuousMap.ext; intro z
  obtain ⟨⟨t, x⟩, rfl⟩ := (ReducedSuspension.isQuotientMap_proj w).surjective z
  exact (ofNullhomotopies_eq_pasted w f g h A B t x).trans (realize_proj ..).symm
end Ordinary


/-- **When can the Toda construction give a null representative?** The identity is a
bracket value exactly when the two adjacent nullhomotopies can be chosen so that, after
postcomposition and precomposition respectively, their paths to the triple composite
are homotopic with endpoints fixed. This is an existence condition on coherent choices,
not a claim that every pair of nullhomotopies gives a null map.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, for the two nullhomotopies in the bracket. -/
theorem contains_one_iff : (1 : LoopGroup w (h (g (f w)))) ∈ values w f g h ↔
    ∃ (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g)),
      A.map (post w (g (f w)) h) = B.map (pre w f (h (g (f w)))) := by
  change (∃ A B, _) ↔ _
  refine exists_congr fun A ↦ exists_congr fun B ↦ ?_
  let b : FundamentalGroupoid.mk (base w (h (g (f w)))) ⟶
      FundamentalGroupoid.mk (asBased w (h.comp (g.comp f))) :=
    FundamentalGroupoid.fromPath (B.map (pre w f (h (g (f w)))))
  let a : FundamentalGroupoid.mk (base w (h (g (f w)))) ⟶
      FundamentalGroupoid.mk (asBased w (h.comp (g.comp f))) :=
    FundamentalGroupoid.fromPath (A.map (post w (g (f w)) h))
  rw [End.ext_iff, eq_comm]
  change a ≫ Groupoid.inv b = 𝟙 _ ↔ a = b
  rw [Groupoid.inv_eq_inv, comp_inv_eq_id]

private lemma abelian_shift {G : Type*} [Group G] [IsMulCommutative G] (P H : Subgroup G)
    (a b : G) : b ∈ DoubleCoset.doubleCoset a P H ↔ a⁻¹ * b ∈ P ⊔ H := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  rw [DoubleCoset.mem_doubleCoset]
  change _ ↔ a⁻¹ * b ∈ ((P ⊔ H : Subgroup G) : Set G)
  rw [Subgroup.mul_normal]; constructor
  · rintro ⟨l, hl, r, hr, rfl⟩
    exact ⟨l, hl, r, hr, by rw [mul_comm l a, mul_assoc, inv_mul_cancel_left]⟩
  · rintro ⟨l, hl, r, hr, eq⟩; refine ⟨l, hl, r, hr, ?_⟩
    calc b = a * (a⁻¹ * b) := (mul_inv_cancel_left ..).symm
         _ = l * a * r := by rw [← eq, ← mul_assoc, mul_comm a l]

/-- **Abelian Toda indeterminacy is one subgroup translate.** When the fundamental
group of the based mapping space at the constant map is abelian, subtracting a fixed
bracket value identifies all possible values with the sum of the two image subgroups.
Equivalently, a candidate belongs exactly when its difference with the fixed value
is in that subgroup sum. Neither source loop group needs to be abelian.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 39, p. 392, poses the sum formula for stable
sphere brackets. The abelian mapping-space criterion here is derived from the
construction on p. 387; it does not compute any stable stem. -/
theorem abelian_indeterminacy [IsMulCommutative (LoopGroup w (h (g (f w))))]
    (A : NullClass w (g.comp f)) (B : NullClass (f w) (h.comp g)) (b : LoopGroup w (h (g (f w)))) :
    b ∈ values w f g h ↔ (value w f g h A B)⁻¹ * b ∈
      (preLoops w f (h (g (f w)))).range ⊔ (postLoops w (g (f w)) h).range := by
  rw [double_coset w f g h A B]; exact abelian_shift ..

/-- **The Toda map on the two suspension halves.** For a locally compact pair $(W,Z)$
and chosen null paths in the based mapping spaces, the lower half runs through the first
nullhomotopy followed by the last map. The upper half runs through the second
nullhomotopy backwards after the first map. At the equator the two values agree at
the triple composite. The reduced-suspension basepoint maps to the target basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, p. 387, for the two-cone formula. The based reduced
suspension and the half-interval parametrizations are used here. -/
theorem on_halves [LocallyCompactPair W Z] (A : Null w (g.comp f)) (B : Null (f w) (h.comp g))
    (s : I) (a : W) :
    let F := realize w (h (g (f w))) (pasted w f g h A B)
    let lo : I := ⟨s.val / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
    let hi : I := ⟨1 - s.val / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
    F (ReducedSuspension.proj w (lo, a)) = h ((A s).val a) ∧
    F (ReducedSuspension.proj w (hi, a)) = (B s).val (f a) ∧
    F (ReducedSuspension.point w) = h (g (f w)) := by
  intro F lo hi
  let p : Null w (h.comp (g.comp f)) := A.map (post w (g (f w)) h).continuous
  let q : Null w (h.comp (g.comp f)) := B.map (pre w f (h (g (f w)))).continuous
  have e₀ : (p.trans q.symm) lo = p s := by
    rw [← Path.extend_apply, Path.extend_trans_of_le_half _ _ (by linarith [s.2.2])]
    rw [show 2 * (lo : ℝ) = s from by dsimp [lo]; ring, Path.extend_apply]
  have e₁ : (p.trans q.symm) hi = q s := by
    rw [← Path.extend_apply, Path.extend_trans_of_half_le _ _ (by linarith [s.2.2]),
      Path.extend_symm_apply, show 1 - (2 * (hi : ℝ) - 1) = s from by dsimp [hi]; ring,
      Path.extend_apply]
  exact ⟨(realize_proj ..).trans (congrArg (fun m : Based w (h (g (f w))) ↦ m.val a) e₀),
    (realize_proj ..).trans (congrArg (fun m : Based w (h (g (f w))) ↦ m.val a) e₁),
    realize_point ..⟩
end TodaBracket
