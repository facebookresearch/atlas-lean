/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.MappingCylinder
public import MathlibExt.Topology.Homotopy.DiskCylinderRetraction

/-!
# Homotopy extension from a mapping-cylinder neighborhood

The strip has a free end at height zero. Its height-one end is attached to the target.
Extend independently prescribed motions at those ends, then keep the complement of the
open neighborhood stationary.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Example 0.15, printed p. 15; Corollary 0.21 and
  its proof, pp. 16–17.
-/

public noncomputable section
open Set Topology ContinuousMap Metric
open scoped unitInterval
universe u v w
namespace MappingCylinder
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y))

-- Extend across a strip with an arbitrary parameter space. Use the existing disk-cylinder
-- retraction for the real one-ball; do not uncurry a map out of the parameter space.
private abbrev D := ↥(closedBall (0 : ℝ) 1)
private def coord : D ≃ₜ I := (Homeomorph.setCongr (show closedBall (0 : ℝ) 1 = Icc (-1) 1 by
  rw [Real.closedBall_eq_Icc]; norm_num)).trans (iccHomeoI _ _ (by norm_num))
private theorem co (d : D) : (coord d).val = (d.val + 1) / 2 := by
  change (d.val - (-1 : ℝ)) / (1 - (-1)) = _; ring
private theorem invco (s : I) : (coord.symm s).val = 2 * s.val - 1 := by
  change (1 - (-1)) * s.val + (-1) = _; ring

private theorem stripExtend (g : C(X × I, Z)) (l r : C(I × X, Z))
    (hl : ∀ x, l (0, x) = g (x, 0)) (hr : ∀ x, r (0, x) = g (x, 1)) :
    ∃ G : C(I × (X × I), Z), (∀ x s, G (0, x, s) = g (x, s)) ∧
      (∀ t x, G (t, x, 0) = l (t, x)) ∧ ∀ t x, G (t, x, 1) = r (t, x) := by
  classical
  let U : Set (I × D) := {z | z.1 = 0 ∨ ‖z.2.val‖ = 1}
  obtain ⟨R, hR, _⟩ := Metric.UnitBallCylinder.exists_deformationRetraction ℝ
  let d (b : U × X) := coord b.1.val.2
  let t (b : U × X) := b.1.val.1
  have cd : Continuous d := coord.continuous.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_fst))
  have ct : Continuous t := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  let h (b : U × X) :=
    if d b = 0 then l (t b, b.2) else if d b = 1 then r (t b, b.2) else g (b.2, d b)
  have bot (b : U × X) (hb : t b = 0) : h b = g (b.2, d b) := by
    dsimp only [h]; split
    · rename_i he; rw [hb, he, hl]
    · split
      · rename_i he; rw [hb, he, hr]
      · rfl
  have left (b : U × X) (hb : d b = 0) : h b = l (t b, b.2) := by simp [h, hb]
  have right (b : U × X) (hb : d b = 1) : h b = r (t b, b.2) := by simp [h, hb]
  have cover : {z | t z = 0} ∪ {z | d z = 0} ∪ {z | d z = 1} = univ := by
    apply eq_univ_of_forall; intro z; obtain hz | hz := z.1.2
    · exact Or.inl (Or.inl hz)
    · change |z.1.val.2.val| = 1 at hz; rcases (abs_eq zero_le_one).mp hz with he|he
      · right; apply Subtype.ext; change (coord _).val = 1; rw [co, he]; norm_num
      · left; right; apply Subtype.ext; change (coord _).val = 0; rw [co, he]; norm_num
  have ch : Continuous h := by
    rw [← continuousOn_univ, ← cover]
    apply ContinuousOn.union_of_isClosed _ _ ((isClosed_eq ct continuous_const).union
      (isClosed_eq cd continuous_const)) (isClosed_eq cd continuous_const)
    · apply ContinuousOn.union_of_isClosed _ _ (isClosed_eq ct continuous_const)
        (isClosed_eq cd continuous_const)
      · exact (g.continuous.comp (continuous_snd.prodMk cd)).continuousOn.congr bot
      · exact (l.continuous.comp (ct.prodMk continuous_snd)).continuousOn.congr left
    · exact (r.continuous.comp (ct.prodMk continuous_snd)).continuousOn.congr right
  let P (z : I × (X × I)) : U × X := (R (z.1, coord.symm z.2.2), z.2.1)
  let G : C(I × (X × I), Z) := ⟨h ∘ P, ch.comp ((R.continuous.comp (continuous_fst.prodMk
    (coord.symm.continuous.comp continuous_snd.snd))).prodMk continuous_snd.fst)⟩
  have fix (a s : I) (x : X) (mem : (a, coord.symm s) ∈ U) :
      P (a, x, s) = (⟨(a, coord.symm s), mem⟩, x) := Prod.ext (hR ⟨_, mem⟩) rfl
  refine ⟨G, fun x s ↦ ?_, fun a x ↦ ?_, fun a x ↦ ?_⟩
  · change h (P (0, x, s)) = _; rw [fix _ _ _ (Or.inl rfl), bot _ rfl]; simp [d]
  · have m : (a, coord.symm 0) ∈ U := Or.inr (by rw [Real.norm_eq_abs, invco]; norm_num)
    change h (P (a, x, 0)) = _; rw [fix _ _ _ m]; exact left _ (coord.apply_symm_apply _)
  · have m : (a, coord.symm 1) ∈ U := Or.inr (by rw [Real.norm_eq_abs, invco]; norm_num)
    change h (P (a, x, 1)) = _; rw [fix _ _ _ m]; exact right _ (coord.apply_symm_apply _)

/-- **Simultaneous homotopy extension at both ends of a mapping cylinder.** For a map
$f:X\to Y$, give a map $g:M_f\to Z$, a homotopy on the free end $X$, and another on
the target end $Y$. If each starts at the restriction of $g$ to its end, they extend
to a homotopy on $M_f$ starting at $g$ and agreeing with both prescribed families at
every time. No embedding or surjectivity of $f$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.15, p. 15, the homotopy extension step for the union
of the ends of a mapping cylinder. -/
theorem extends_ends (g : C(MappingCylinder f, Z)) (l : C(I × X, Z)) (r : C(I × Y, Z))
    (hl : ∀ x, l (0, x) = g (source f x)) (hr : ∀ y, r (0, y) = g (target f y)) :
    ∃ G : C(I × MappingCylinder f, Z), (∀ z, G (0, z) = g z) ∧
      (∀ t x, G (t, source f x) = l (t, x)) ∧ ∀ t y, G (t, target f y) = r (t, y) := by
  let top : C(I × X, Z) := r.comp ((ContinuousMap.id I).prodMap f)
  obtain ⟨K, h₀, hL, hR⟩ := stripExtend (g.comp (cylinder f)) l top hl (fun x ↦ by
    change r (0, f x) = g (cylinder f (x, 1)); rw [hr, cylinder_one])
  let liftAt (t : I) : MappingCylinder f → Z := Quot.lift
    (Sum.elim (fun z ↦ K (t, z)) (fun y ↦ r (t, y))) (by rintro _ _ ⟨x, rfl, rfl⟩; exact hR t x)
  have cont : Continuous (fun z : I × MappingCylinder f ↦ liftAt z.1 z.2) := by
    apply ((isQuotientMap_quot_mk (r := _) |>.prodMap_right (K := I)).continuous_iff).mpr
    convert (K.continuous.sumElim r.continuous).comp Homeomorph.prodSumDistrib.continuous using 1
    funext ⟨t, z⟩; cases z <;> rfl
  refine ⟨⟨_, cont⟩, ?_, hL, fun _ _ ↦ rfl⟩
  rintro ⟨z | y⟩; exacts [h₀ z.1 z.2, hr y]

private def bottomTag : MappingCylinder f → Option X := Quot.lift
  (Sum.elim (fun z : X × I ↦ if z.2 = 0 then some z.1 else none) (fun _ ↦ none))
  (by rintro _ _ ⟨x, rfl, rfl⟩; simp)

private theorem tag_source (x : X) : bottomTag f (source f x) = some x := by
  change (if (0 : I) = 0 then some x else none) = _; simp
private theorem tag_strip (z : X × I) : bottomTag f (cylinder f z) =
    if z.2 = 0 then some z.1 else none := rfl

/-- **The free end of a mapping cylinder is closed and embedded.** For any continuous
$f:X\to Y$, the inclusion $X\to M_f$ at height zero is a closed embedding. This does
not require $f$ itself to be closed or injective, or either space to be Hausdorff.

Source: This embedding statement is derived here from the quotient construction in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, p. 2, and the free end in Example 0.15, p. 15. -/
theorem isClosedEmbedding_source : IsClosedEmbedding (source f) := by
  classical
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨(source f).continuous, fun x y e ↦ Option.some.inj ((tag_source f x).symm.trans
    ((congrArg (bottomTag f) e).trans (tag_source f y))), ?_⟩
  intro C hC
  apply (isQuotientMap_quot_mk.isCoinducing.isClosed_preimage).mp
  apply isClosed_sum_iff.mpr; constructor
  · have h : Sum.inl ⁻¹' (Quot.mk _ ⁻¹' (source f '' C)) = C ×ˢ {0} := by
      ext z; constructor
      · rintro ⟨x, hx, e⟩
        have eq : some x = (if z.2 = 0 then some z.1 else none) :=
          (tag_source f x).symm.trans ((congrArg (bottomTag f) e).trans (tag_strip f z))
        split at eq
        · rename_i h; exact ⟨Option.some.inj eq ▸ hx, h⟩
        · cases eq
      · rintro ⟨hz, hs⟩; exact ⟨z.1, hz, congrArg (cylinder f) (Prod.ext rfl hs.symm)⟩
    rw [h]; exact hC.prod isClosed_singleton
  · have h : Sum.inr ⁻¹' (Quot.mk _ ⁻¹' (source f '' C)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; rintro y ⟨x, _, e⟩
      have q : some x = none := (tag_source f x).symm.trans (congrArg (bottomTag f) e); cases q
    rw [h]; exact isClosed_empty

/-- **Homotopy extension from the two ends together.** For a continuous map $f:X\to Y$,
the union of the free copy of $X$ and the target copy of $Y$ has the homotopy extension
property in $M_f$. Thus a homotopy specified on that entire subspace extends from any
compatible initial map, for an arbitrary target space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.15, printed p. 15. -/
theorem ends_hasHEP :
    (range (source f) ∪ range (target f)).HasHomotopyExtensionProperty.{_, w} := by
  intro T _ g h h₀
  let ends := range (source f) ∪ range (target f)
  let i : C(X, ends) := ⟨fun x ↦ ⟨source f x, Or.inl (mem_range_self x)⟩,
    (source f).continuous.subtype_mk _⟩
  let j : C(Y, ends) := ⟨fun y ↦ ⟨target f y, Or.inr (mem_range_self y)⟩,
    (target f).continuous.subtype_mk _⟩
  obtain ⟨G, hg, hX, hY⟩ := extends_ends f g (h.comp ((ContinuousMap.id I).prodMap i))
    (h.comp ((ContinuousMap.id I).prodMap j)) (fun x ↦ h₀ (i x)) (fun y ↦ h₀ (j y))
  refine ⟨G, hg, ?_⟩; rintro t ⟨z, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩; exacts [hX t x, hY t y]

/-- **The free end of a mapping cylinder is a cofibration.** For every continuous map
$f:X\to Y$, the height-zero copy of $X$ in $M_f$ has the homotopy extension property.
There is no requirement on the attachment fibers or a separation axiom on either space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Corollary 0.21, p. 17, applying Example 0.15, p. 15. -/
theorem source_hasHEP : (range (source f)).HasHomotopyExtensionProperty.{_, w} := by
  intro T _ g h h₀
  let i : C(X, range (source f)) := ⟨_, (source f).continuous.rangeFactorization⟩
  obtain ⟨G, hg, hX, _⟩ := extends_ends f g (h.comp ((ContinuousMap.id I).prodMap i))
    ((g.comp (target f)).comp .snd) (fun x ↦ h₀ (i x)) (fun _ ↦ rfl)
  refine ⟨G, hg, ?_⟩; rintro t ⟨z, x, rfl⟩; exact hX t x

variable {W : Type*} [TopologicalSpace W]

/-- **Homotopy extension with prescribed motion outside a cylinder neighborhood.**
Let $j:M_f\to W$ embed a mapping cylinder as a closed subspace. Suppose removing the
image of its free end from $j(M_f)$ leaves an open set $U$ in $W$. For any map $g:W\to Z$,
a homotopy on the target end and a homotopy on $W\setminus U$, each starting at the
restriction of $g$, extend together to a homotopy on $W$ starting at $g$. The motion on
the whole exterior, including the free end, is preserved at every time.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.15, p. 15, uses stationary exterior data. The
version with any prescribed exterior homotopy is derived here. -/
theorem extends_neighborhood (j : C(MappingCylinder f, W)) (hj : IsClosedEmbedding j)
    (ho : IsOpen (range j \ range (j.comp (source f)))) (g : C(W, Z))
    (h : C(I × Y, Z)) (k : C(I × ↥((range j \ range (j.comp (source f)))ᶜ : Set W), Z))
    (h₀ : ∀ y, h (0, y) = g (j (target f y)))
    (k₀ : ∀ (v : ↥((range j \ range (j.comp (source f)))ᶜ : Set W)), k (0, v) = g v.val) :
    ∃ G : C(I × W, Z), (∀ x, G (0, x) = g x) ∧ (∀ t y, G (t, j (target f y)) = h (t, y)) ∧
      ∀ t (v : ↥((range j \ range (j.comp (source f)))ᶜ : Set W)), G (t, v.val) = k (t, v) := by
  classical
  let U : Set W := range j \ range (j.comp (source f))
  let i : C(X, ↥(Uᶜ : Set W)) := ⟨fun x ↦ ⟨j (source f x), fun h ↦ h.2 (mem_range_self x)⟩,
    (j.continuous.comp (source f).continuous).subtype_mk _⟩
  obtain ⟨H, hi, hS, hT⟩ := extends_ends f (g.comp j) (k.comp ((ContinuousMap.id I).prodMap i)) h
    (fun x ↦ k₀ (i x)) h₀
  let e := hj.isEmbedding.toHomeomorph
  let G (z : I × W) := if hz : z.2 ∈ range j then H (z.1, e.symm ⟨z.2, hz⟩)
    else k (z.1, ⟨z.2, fun m ↦ hz m.1⟩)
  have inside (t : I) (v : MappingCylinder f) : G (t, j v) = H (t, v) := by
    rw [show G (t, j v) = H (t, e.symm (e v)) from dite_eq_left (mem_range_self v),
      e.symm_apply_apply]
  have outside (t : I) (v : ↥(Uᶜ : Set W)) : G (t, v.val) = k (t, v) := by
    by_cases hv : v.val ∈ range j
    · have hx : v.val ∈ range (j.comp (source f)) := by by_contra h; exact v.2 ⟨hv, h⟩
      obtain ⟨x, hx⟩ := hx; obtain ⟨v, hv'⟩ := v; change j (source f x) = v at hx; subst v
      exact (inside _ _).trans (hS _ _)
    · exact dite_eq_right hv
  have cov : (Prod.snd ⁻¹' range j : Set (I × W)) ∪ (Prod.snd ⁻¹' Uᶜ) = univ :=
    eq_univ_of_forall fun z ↦ by
      by_cases h : z.2 ∈ range j
      · exact Or.inl h
      · exact Or.inr (fun m ↦ h m.1)
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← cov]
    apply ContinuousOn.union_of_isClosed _ _ (hj.isClosed_range.preimage continuous_snd)
      (ho.isClosed_compl.preimage continuous_snd)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let arg : C((Prod.snd ⁻¹' range j : Set (I × W)), I × MappingCylinder f) :=
        ⟨fun z ↦ (z.val.1, e.symm ⟨z.val.2, z.2⟩),
          (continuous_fst.comp continuous_subtype_val).prodMk (e.symm.continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩
      exact (H.continuous.comp arg.continuous).congr (fun z ↦ by
        change H _ = G _; dsimp only [G]; rw [dite_eq_left (show z.val.2 ∈ range j from z.2)]; rfl)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let arg : C((Prod.snd ⁻¹' Uᶜ : Set (I × W)), I × ↥(Uᶜ : Set W)) :=
        ⟨fun z ↦ (z.val.1, ⟨z.val.2, z.2⟩), (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
      exact (k.continuous.comp arg.continuous).congr (fun z ↦ (outside _ ⟨_, z.2⟩).symm)
  refine ⟨⟨_, hG⟩, fun x ↦ ?_, fun t y ↦ (inside _ _).trans (hT t y), outside⟩
  by_cases hx : x ∈ range j
  · obtain ⟨v, rfl⟩ := hx; exact (inside _ _).trans (hi v)
  · let v : ↥(Uᶜ : Set W) := ⟨x, fun m ↦ hx m.1⟩; exact (outside 0 v).trans (k₀ v)

/-- **A mapping-cylinder neighborhood gives the homotopy extension property.** Suppose
$N$ is closed in $W$, $N\setminus B$ is open, and there is a homeomorphism $M_f\cong N$
for a map $f:B\to A$ taking the free end to $B$ and the target end to $A$ by their given
inclusions in $W$. Then $A$ has the homotopy extension property in $W$. No separation
assumption is made on $W$ or on the target of the homotopy.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.15, printed p. 15. -/
theorem hasHEP_of_neighborhood {A B N : Set W} (hN : IsClosed N) (ho : IsOpen (N \ B))
    (p : C(B, A)) (e : MappingCylinder p ≃ₜ N)
    (hs : ∀ b : B, (e (source p b)).val = b.val) (ht : ∀ a : A, (e (target p a)).val = a.val) :
    A.HasHomotopyExtensionProperty.{_, w} := by
  intro T _ g h hi
  let j : C(MappingCylinder p, W) := (subtypeVal N).comp ⟨e, e.continuous⟩
  have hj : IsClosedEmbedding j := hN.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  have rn : range j = N := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact (e x).2
    · intro hz; exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have rb : range (j.comp (source p)) = B := by
    ext z; constructor
    · rintro ⟨b, rfl⟩; change (e (source p b)).val ∈ B; rw [hs]; exact b.2
    · intro hz; exact ⟨⟨z, hz⟩, hs _⟩
  let V := (range j \ range (j.comp (source p)))ᶜ
  let k : C(I × V, T) := (g.comp (subtypeVal V)).comp .snd
  obtain ⟨G, hG, hA, _⟩ := extends_neighborhood p j hj (by rw [rn, rb]; exact ho) g h k
    (fun a ↦ (hi a).trans (congrArg g (ht a)).symm) (fun _ ↦ rfl)
  exact ⟨G, hG, fun t a ↦ (congrArg (fun z ↦ G (t, z)) (ht a)).symm.trans (hA t a)⟩

/-- **Retraction to the free end is equivalent to a left homotopy inverse.** For a map
$f:X\to Y$, a map $R:M_f\to X$ restricting to the identity on the free end exists if
and only if some $g:Y\to X$ has $gf$ homotopic to the identity of $X$. This is a
strict retraction, not necessarily a deformation retraction.

Source: This one-sided criterion is derived here from the mapping cylinder in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, p. 2 and Corollary 0.21, pp. 16–17, which concerns deformation
retractions and two-sided homotopy equivalences. -/
theorem source_retract_iff :
    (∃ r : C(MappingCylinder f, X), r.comp (source f) = ContinuousMap.id X) ↔
    ∃ g : C(Y, X), (g.comp f).Homotopic (ContinuousMap.id X) := by
  have h : (source f).Homotopic ((target f).comp f) :=
    ⟨(deformation f).toHomotopy.compContinuousMap (source f)⟩
  constructor
  · rintro ⟨r, hr⟩; refine ⟨r.comp (target f), ?_⟩
    rw [← hr]; exact (Homotopic.refl r).comp h.symm
  · rintro ⟨g, ⟨G⟩⟩
    let H := G.symm
    let k : C(X × I, X) := H.toContinuousMap.comp prodSwap
    let r : C(MappingCylinder f, X) :=
      ⟨Quot.lift (Sum.elim k g) (by rintro _ _ ⟨x, rfl, rfl⟩; exact H.apply_one x),
        continuous_quot_lift _ (k.continuous.sumElim g.continuous)⟩
    exact ⟨r, ContinuousMap.ext fun x ↦ H.apply_zero x⟩

/-- **The free-end inclusion detects a homotopy equivalence.** A map $f:X\to Y$ is a
homotopy equivalence if and only if the particular inclusion $X\to M_f$ at height
zero is a homotopy equivalence. Both assertions concern these maps, not just the
existence of an unspecified equivalence between their spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Corollary 0.21, pp. 16–17, specifically the equivalence of
these two conditions in the proof on p. 17. -/
theorem source_equivalence_iff :
    (∃ e : HomotopyEquiv X (MappingCylinder f), e.toFun = source f) ↔
      ∃ e : HomotopyEquiv X Y, e.toFun = f := by
  constructor
  · rintro ⟨e, he⟩; refine ⟨e.trans (homotopyEquiv f), ?_⟩
    change (retract f).comp e.toFun = f; rw [he]; rfl
  · rintro ⟨e, he⟩; let v := e.trans (homotopyEquiv f).symm
    have h : (source f).Homotopic v.toFun := by
      change (source f).Homotopic ((target f).comp e.toFun); rw [he]
      exact ⟨(deformation f).toHomotopy.compContinuousMap (source f)⟩
    exact ⟨⟨source f, v.invFun, ((Homotopic.refl _).comp h).trans v.left_inv,
      (h.comp (Homotopic.refl _)).trans v.right_inv⟩, rfl⟩

end MappingCylinder
