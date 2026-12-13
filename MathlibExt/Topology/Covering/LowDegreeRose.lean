/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.CyclicWedge
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Perm.Fin
import MathlibExt.Topology.Convenient.QuotientProduct
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

/-! # Connected double and triple covers of the figure eight

The base is the union of the two circle axes. A model has a labelled vertex for each sheet
and one interval for each pair of a sheet and an oriented petal. The quotient topology glues
the end of each interval to the vertex prescribed by its permutation.

The unmarked enumeration is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 10, printed p. 79.
-/

public section
noncomputable section
open Function Set Topology Equiv
open scoped unitInterval

namespace RoseCover

local notation "B" => Set.Elem (CyclicWedgeCover.base (0 : UnitAddCircle))
local notation "R" => Bool × unitInterval
local notation:max "Steps" n:arg => Bool → Equiv.Perm (Fin n)

def origin : B :=
  ⟨(0, 0), Or.inl rfl⟩

private def axis : Bool → C(UnitAddCircle, B)
  | false =>
    ⟨CyclicWedgeCover.baseCircle 0, by
      exact (continuous_id.prodMk continuous_const).subtype_mk _⟩
  | true =>
    ⟨CyclicWedgeCover.baseAttachment 0, by
      exact (continuous_const.prodMk continuous_id).subtype_mk _⟩

def petal (k : Bool) : Path origin origin where
  toFun t := axis k (t.val : UnitAddCircle)
  continuous_toFun :=
    (axis k).continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by
    cases k <;> apply Subtype.ext <;>
      simp [axis, origin, CyclicWedgeCover.baseCircle, CyclicWedgeCover.baseAttachment]
  target' := by
    cases k <;> apply Subtype.ext <;>
      simp [axis, origin, CyclicWedgeCover.baseCircle, CyclicWedgeCover.baseAttachment,
        AddCircle.coe_period]

private def pos (r : R) : B :=
  petal r.1 r.2

private lemma cp : Continuous pos :=
  continuous_prod_of_discrete_left.mpr fun k ↦ (petal k).continuous

private lemma onto : Surjective pos := by
  rintro ⟨⟨x, y⟩, h⟩; rcases h with h | h
  · change x = 0 at h; subst x; let t := AddCircle.equivIco 1 0 y
    refine
      ⟨(true, ⟨t.val, t.property.1, by simpa using t.property.2.le⟩),
        Subtype.ext (Prod.ext rfl ?_)⟩
    exact AddCircle.coe_equivIco
  · change y = 0 at h; subst y; let t := AddCircle.equivIco 1 0 x
    refine
      ⟨(false, ⟨t.val, t.property.1, by simpa using t.property.2.le⟩),
        Subtype.ext (Prod.ext ?_ rfl)⟩
    exact AddCircle.coe_equivIco

private theorem base_q : IsQuotientMap pos :=
  cp.isClosedMap.isQuotientMap cp onto

private lemma mod_inj {s t : unitInterval} (hs : s ≠ 1) (ht : t ≠ 1)
    (h : ((s.val : ℝ) : UnitAddCircle) = (t.val : UnitAddCircle)) : s = t := by
  apply Subtype.ext
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := s.val) (y := t.val)
          ⟨s.2.1, by simpa using lt_of_le_of_ne s.2.2 (fun e ↦ hs (Subtype.ext e))⟩
          ⟨t.2.1, by simpa using lt_of_le_of_ne t.2.2 (fun e ↦ ht (Subtype.ext e))⟩).mp
      h

private lemma ends (r : R) : pos r = origin ↔ r.2 = 0 ∨ r.2 = 1 := by
  rcases r with ⟨k, t⟩; change petal k t = origin ↔ t = 0 ∨ t = 1; constructor
  · intro e; by_cases h : t = 1
    · exact Or.inr h
    · left; apply mod_inj h zero_ne_one; cases k
      · exact congrArg (fun a : B ↦ a.val.1) e
      · exact congrArg (fun a : B ↦ a.val.2) e
  · rintro (rfl | rfl)
    · exact (petal k).source
    · exact (petal k).target

private lemma only_glue {r s : R} (e : pos r = pos s) : r = s ∨ pos r = origin := by
  by_cases h : pos r = origin
  · exact Or.inr h
  · left
    have hr : r.2 ≠ 1 := fun H ↦ h ((ends r).mpr (Or.inr H))
    have hs : s.2 ≠ 1 := fun H ↦ h (e.trans ((ends s).mpr (Or.inr H)))
    rcases r with ⟨i, t⟩; rcases s with ⟨j, u⟩; cases i <;> cases j
    · exact Prod.ext rfl (mod_inj hr hs (congrArg (fun a : B ↦ a.val.1) e))
    · exfalso; apply h; have w := congrArg (fun a : B ↦ a.val.1) e
      exact Subtype.ext (Prod.ext w rfl)
    · exfalso; apply h; have w := congrArg (fun a : B ↦ a.val.2) e
      exact Subtype.ext (Prod.ext rfl w)
    · exact Prod.ext rfl (mod_inj hr hs (congrArg (fun a : B ↦ a.val.2) e))

variable {d : ℕ} (a : Steps d)
private def endLabel (r : R) : Equiv.Perm (Fin d) :=
  if r.2 = 1 then a r.1 else 1

private def key (z : R × Fin d) :=
  (pos z.1, endLabel a z.1 z.2)

private lemma key_onto : Surjective (key a) := by
  rintro ⟨b, i⟩; obtain ⟨r, rfl⟩ := onto b
  exact ⟨(r, (endLabel a r).symm i), Prod.ext rfl ((endLabel a r).apply_symm_apply _)⟩

abbrev Model :=
  Quotient
    (Setoid.ker
      (fun z : R × Fin d ↦ (petal z.1.1 z.1.2, (if z.1.2 = 1 then a z.1.1 else 1) z.2)))

private def readKey : Model a ≃ B × Fin d :=
  Setoid.quotientKerEquivOfSurjective _ (key_onto a)

def edgePoint (k : Bool) (i : Fin d) (t : unitInterval) : Model a :=
  Quotient.mk (Setoid.ker (key a)) ((k, t), i)

def projection : C(Model a, B) :=
  ⟨fun x ↦ (readKey a x).1,
    isQuotientMap_quotient_mk'.continuous_iff.mpr (cp.comp continuous_fst)⟩

lemma project_edge (k : Bool) (i : Fin d) (t : unitInterval) :
    projection a (edgePoint a k i t) = petal k t := by rfl

def vertex (i : Fin d) : Model a :=
  (readKey a).symm (origin, i)

lemma edge_zero (k : Bool) (i : Fin d) : edgePoint a k i 0 = vertex a i := by
  apply (readKey a).injective; rw [vertex, Equiv.apply_symm_apply]
  change (pos (k, 0), endLabel a (k, 0) i) = (origin, i)
  exact Prod.ext (petal k).source (by simp [endLabel])

lemma edge_one (k : Bool) (i : Fin d) : edgePoint a k i 1 = vertex a (a k i) := by
  apply (readKey a).injective; rw [vertex, Equiv.apply_symm_apply]
  exact Prod.ext (petal k).target (by change endLabel a (k, 1) i = a k i; simp [endLabel])

def edge (k : Bool) (i : Fin d) : Path (vertex a i) (vertex a (a k i)) :=
  ⟨⟨edgePoint a k i,
      (continuous_quotient_mk' (s := Setoid.ker (key a))).comp
        (((continuous_const (y := k)).prodMk continuous_id).prodMk
          (continuous_const (y := i)))⟩,
    edge_zero .., edge_one ..⟩

lemma projection_vertex (i : Fin d) : projection a (vertex a i) = origin :=
  congrArg Prod.fst ((readKey a).apply_symm_apply (origin, i))

def labels : Fin d ≃ (projection a) ⁻¹' {origin} where
  toFun i := ⟨vertex a i, projection_vertex ..⟩
  invFun x := (readKey a x.val).2
  left_inv i := congrArg Prod.snd ((readKey a).apply_symm_apply (origin, i))
  right_inv
    x :=
    Subtype.ext
      ((readKey a).injective
        (((readKey a).apply_symm_apply _).trans (Prod.ext x.property.symm rfl)))

lemma label_point (i : Fin d) : (labels a i).val = vertex a i := by rfl

lemma fiber_count (b : B) : Nat.card ((projection a) ⁻¹' {b}) = d := by
  let e : ((projection a) ⁻¹' {b}) ≃ Fin d :=
    { toFun x := (readKey a x.val).2
      invFun
        i := ⟨(readKey a).symm (b, i), congrArg Prod.fst ((readKey a).apply_symm_apply _)⟩
      left_inv
        x :=
        Subtype.ext
          ((readKey a).injective
            (((readKey a).apply_symm_apply _).trans (Prod.ext x.property.symm rfl)))
      right_inv i := congrArg Prod.snd ((readKey a).apply_symm_apply _) }
  exact (Nat.card_congr e).trans (Nat.card_fin d)

/-! ## Charts from cuts in the two petals -/
private abbrev raw (a : Steps d) : R × Fin d → Model a :=
  Quotient.mk (Setoid.ker (key a))

private abbrev rawQ (a : Steps d) : IsQuotientMap (raw a) :=
  isQuotientMap_quotient_mk'

private local instance permTopology : TopologicalSpace (Equiv.Perm (Fin d)) :=
  ⊥

private local instance permDiscrete : DiscreteTopology (Equiv.Perm (Fin d)) :=
  ⟨rfl⟩

private def coordMap {V : Set B} (g : pos ⁻¹' V → Equiv.Perm (Fin d)) :
    (pos ⁻¹' V) × Fin d → V × Fin d := fun z ↦ (⟨pos z.1.val, z.1.property⟩, g z.1 z.2)

private lemma coords_q {V : Set B} (hV : IsOpen V) (g : pos ⁻¹' V → Equiv.Perm (Fin d))
    (cg : Continuous g) : IsQuotientMap (coordMap g) := by
  let P := pos ⁻¹' V
  let h : P × Fin d ≃ₜ P × Fin d :=
    { toFun z := (z.1, g z.1 z.2)
      invFun z := (z.1, (g z.1).symm z.2)
      left_inv z := Prod.ext rfl ((g z.1).symm_apply_apply _)
      right_inv z := Prod.ext rfl ((g z.1).apply_symm_apply _)
      continuous_toFun :=
        continuous_fst.prodMk
          ((continuous_of_discreteTopology :
                Continuous (fun q : Equiv.Perm (Fin d) × Fin d ↦ q.1 q.2)).comp
            ((cg.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun :=
        continuous_fst.prodMk
          ((continuous_of_discreteTopology :
                Continuous (fun q : Equiv.Perm (Fin d) × Fin d ↦ q.1.symm q.2)).comp
            ((cg.comp continuous_fst).prodMk continuous_snd)) }
  exact ((base_q.restrictPreimage_isOpen hV).prodMap_left (K := Fin d)).comp h.isQuotientMap

private def parametrization (V : Set B) : (pos ⁻¹' V) × Fin d → (projection a) ⁻¹' V :=
  fun z ↦ ⟨raw a (z.1.val, z.2), z.1.property⟩

private lemma param_q {V : Set B} (hV : IsOpen V) : IsQuotientMap (parametrization a V) := by
  let h : (pos ⁻¹' V) × Fin d ≃ₜ raw a ⁻¹' ((projection a) ⁻¹' V) :=
    { toFun z := ⟨(z.1.val, z.2), z.1.property⟩
      invFun z := (⟨z.val.1, z.property⟩, z.val.2)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val) }
  exact
    ((rawQ a).restrictPreimage_isOpen (hV.preimage (projection a).continuous)).comp
      h.isQuotientMap

-- On the raw edges the chart and projection have the same fibres after local relabelling.
private lemma evenly {V : Set B} (hV : IsOpen V) (g : pos ⁻¹' V → Equiv.Perm (Fin d))
    (cg : Continuous g)
    (eg : ∀ (x : pos ⁻¹' V), pos x.val = origin → g x = endLabel a x.val) {b : B}
    (hb : b ∈ V) : IsEvenlyCovered (projection a) b (Fin d) := by
  let F := parametrization a V; let G := coordMap g
  have same (x y : (pos ⁻¹' V) × Fin d) : F x = F y ↔ G x = G y := by
    have pF : F x = F y ↔ key a (x.1.val, x.2) = key a (y.1.val, y.2) :=
      ⟨fun e ↦ Quotient.exact (congrArg Subtype.val e), fun e ↦
        Subtype.ext (Quotient.sound e)⟩
    have pG : G x = G y ↔ pos x.1.val = pos y.1.val ∧ g x.1 x.2 = g y.1 y.2 :=
      ⟨fun e ↦ ⟨congrArg (fun z : V × Fin d ↦ z.1.val) e, congrArg Prod.snd e⟩, fun e ↦
        Prod.ext (Subtype.ext e.1) e.2⟩
    rw [pF, pG]; change (_, _) = (_, _) ↔ _; rw [Prod.mk.injEq]; apply and_congr_right
    intro e
    rcases only_glue e with eq | hp
    · have ex : x.1 = y.1 := Subtype.ext eq; rw [ex]; simp
    · rw [eg x.1 hp, eg y.1 (e ▸ hp)]
  let f : C((pos ⁻¹' V) × Fin d, (projection a) ⁻¹' V) := ⟨F, (param_q a hV).continuous⟩
  let t : C((pos ⁻¹' V) × Fin d, V × Fin d) := ⟨G, (coords_q hV g cg).continuous⟩
  have q : IsQuotientMap f := param_q a hV
  have r : IsQuotientMap t := coords_q hV g cg
  let H :=
    (q.homeomorph.symm.trans (Homeomorph.Quotient.congrRight same)).trans r.homeomorph
  refine ⟨inferInstance, V, hb, hV, hV.preimage (projection a).continuous, H, ?_⟩
  intro y; obtain ⟨x, rfl⟩ := q.surjective y
  have h : H (F x) = G x := by
    change
      r.homeomorph
          ((Homeomorph.Quotient.congrRight (r := Setoid.ker f) (r' := Setoid.ker t) same)
            (q.homeomorph.symm (F x))) =
        G x
    rw [show q.homeomorph.symm (F x) = Quotient.mk _ x from
        q.homeomorph.symm_apply_eq.mpr rfl]
    rfl
  exact congrArg (fun z : V × Fin d ↦ z.1.val) h

theorem covering : IsCoveringMap (projection a) := by
  classical
  intro b
  suffices h : IsEvenlyCovered (projection a) b (Fin d) from h.to_isEvenlyCovered_preimage
  -- Away from the vertex keep all labels. Around the vertex cut both petals at their
  -- midpoints and use the terminal label on each incoming half-edge.
  by_cases hb : b = origin
  · subst b; let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let V : Set B := {pos (false, mid), pos (true, mid)}ᶜ
    have op : IsOpen V := ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
    have inn (k : Bool) : pos (k, mid) ≠ origin := fun e ↦ by
      rcases (ends _).mp e with e | e <;> have w := congrArg Subtype.val e <;>
        norm_num [mid] at w
    have atO : origin ∈ V := by simp [V, Ne.symm (inn false), Ne.symm (inn true)]
    let g (z : pos ⁻¹' V) : Equiv.Perm (Fin d) :=
      if z.val.2.val < 1 / 2 then 1 else a z.val.1
    apply evenly a op g _ _ atO
    · rw [continuous_iff_continuousAt]; intro z
      have cn : Continuous (fun x : pos ⁻¹' V ↦ x.val.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have no : z.val.2.val ≠ 1 / 2 := by
        intro e; rcases z with ⟨⟨k, t⟩, h⟩
        have eq : t = mid := Subtype.ext e; subst t; cases k <;> exact h (by simp)
      rcases lt_or_gt_of_ne no with h | h
      · apply
          continuousAt_const.congr_of_eventuallyEq (f := fun _ ↦ (1 : Equiv.Perm (Fin d)))
        filter_upwards [(isOpen_lt cn (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds h] with x hx
        exact ite_eq_left hx
      · have c : Continuous (fun x : pos ⁻¹' V ↦ a x.val.1) :=
          continuous_of_discreteTopology.comp (continuous_fst.comp continuous_subtype_val)
        apply c.continuousAt.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) cn).mem_nhds h] with x hx
        exact ite_eq_right (not_lt.mpr hx.le)
    · rintro ⟨⟨k, t⟩, h⟩ eq
      rcases (ends _).mp eq with e | e <;> change t = _ at e <;> subst t <;>
        norm_num [g, endLabel]
  · let V : Set B := {origin}ᶜ
    apply evenly a isClosed_singleton.isOpen_compl (fun _ ↦ 1) continuous_const _ hb
    intro x e; exact False.elim (x.property e)

/-! ## Reading and reconstructing arbitrary covers -/

variable {E : Type*} [TopologicalSpace E] {p : E → B} (hp : IsCoveringMap p)
variable (l : Fin d ≃ p ⁻¹' {origin})
private def endpoint (k : Bool) :=
  hp.monodromyPerm origin (.of (.mk (petal k)))

def steps (k : Bool) : Equiv.Perm (Fin d) :=
  l.symm.permCongr (endpoint hp k)

lemma step_at (k : Bool) (i : Fin d) :
    l (steps hp l k i) = hp.monodromy (.mk (petal k)) (l i) := by
  change l (l.symm _) = _
  rw [l.apply_symm_apply]; rfl

private def lifted (k : Bool) (i : Fin d) : C(unitInterval, E) :=
  hp.liftPath (petal k).toContinuousMap (l i).val
    ((petal k).source.trans (l i).property.symm)

private lemma lifted_proj (k : Bool) (i : Fin d) (t : unitInterval) :
    p (lifted hp l k i t) = pos (k, t) :=
  congrFun
    (hp.liftPath_lifts (petal k).toContinuousMap (l i).val
      ((petal k).source.trans (l i).property.symm))
    t

private lemma lifted_zero (k : Bool) (i : Fin d) : lifted hp l k i 0 = (l i).val :=
  hp.liftPath_zero ..

private lemma lifted_one (k : Bool) (i : Fin d) :
    lifted hp l k i 1 = (l (steps hp l k i)).val :=
  congrArg Subtype.val (step_at hp l k i).symm

private def part (k : Bool) (t : unitInterval) : Path origin (pos (k, t)) :=
  ((petal k).subpath 0 t).cast (petal k).source.symm rfl

private lemma part_at (k : Bool) (t s : unitInterval) : part k t s = petal k (s * t) := by
  change petal k (Icc.convexComb 0 t s) = _
  congr 1; apply Subtype.ext; simp [Icc.convexComb]

private def along (k : Bool) (t : unitInterval) : Fin d ≃ p ⁻¹' {pos (k, t)} :=
  l.trans (Equiv.ofBijective _ (hp.monodromy_bijective (.mk (part k t))))

private lemma along_at (k : Bool) (t : unitInterval) (i : Fin d) :
    (along hp l k t i).val = lifted hp l k i t := by
  let h : C(unitInterval, E) :=
    ⟨fun s ↦ lifted hp l k i (s * t),
      (lifted hp l k i).continuous.comp (continuous_id.mul continuous_const)⟩
  exact
    (hp.monodromy_eq_apply_one (γ := part k t) (e := l i) (Γ := h)
          (funext fun s ↦ (lifted_proj hp l k i (s * t)).trans (part_at k t s).symm)
          (by change lifted hp l k i (0 * t) = _; rw [zero_mul, lifted_zero])).trans
      (by change lifted hp l k i (1 * t) = _; rw [one_mul])

private def evalRaw : C(R × Fin d, E) := by
  refine ⟨fun z ↦ lifted hp l z.1.1 z.2 z.1.2, ?_⟩
  apply (Homeomorph.prodComm (Fin d) R).isQuotientMap.continuous_iff.mpr
  apply continuous_prod_of_discrete_left.mpr; intro i
  apply continuous_prod_of_discrete_left.mpr; intro k; exact (lifted hp l k i).continuous

private lemma endpoint_value (r : R) (i : Fin d) (h : pos r = origin) :
    evalRaw hp l (r, i) = (l (endLabel (steps hp l) r i)).val := by
  rcases r with ⟨k, t⟩; rcases (ends _).mp h with h | h <;> change t = _ at h <;> subst t
  · simpa [endLabel, evalRaw] using lifted_zero hp l k i
  · simpa [endLabel, evalRaw] using lifted_one hp l k i

-- A lift along a petal gives a bijection at every time. Distinct interval parameters can
-- represent the same point below only at the common vertex.
private lemma eval_factors (x y : R × Fin d) :
    evalRaw hp l x = evalRaw hp l y ↔ key (steps hp l) x = key (steps hp l) y := by
  rcases x with ⟨r, i⟩; rcases y with ⟨s, j⟩
  by_cases he : pos r = pos s
  · rcases only_glue he with same | atO
    · subst s; rcases r with ⟨k, t⟩
      have inj : Injective (fun i ↦ lifted hp l k i t) := by
        intro i j w
        apply (along hp l k t).injective
        exact Subtype.ext ((along_at hp l k t i).trans (w.trans (along_at hp l k t j).symm))
      change lifted hp l k i t = lifted hp l k j t ↔ (_, _) = (_, _)
      rw [inj.eq_iff, Prod.mk.injEq]; simp
    · rw [endpoint_value hp l r i atO, endpoint_value hp l s j (he ▸ atO)]
      change _ ↔ (_, _) = (_, _); rw [Prod.mk.injEq]; simp only [he, true_and]
      exact (Subtype.val_injective.comp l.injective).eq_iff
  · constructor
    · intro e
      exact
        False.elim
          (he
            ((lifted_proj hp l r.1 i r.2).symm.trans
              ((congrArg p e).trans (lifted_proj hp l s.1 j s.2))))
    · intro e; exact False.elim (he (congrArg Prod.fst e))

private lemma eval_onto : Surjective (evalRaw hp l) := by
  intro e; obtain ⟨⟨k, t⟩, he⟩ := onto (p e); let e' : p ⁻¹' {pos (k, t)} := ⟨e, he.symm⟩
  obtain ⟨i, hi⟩ := (along hp l k t).surjective e'
  exact ⟨((k, t), i), (along_at hp l k t i).symm.trans (congrArg Subtype.val hi)⟩

/-- **The two lifted petal permutations reconstruct a finite cover of the figure eight.**

Let $p:E\to B$ be a covering of the figure eight with its two oriented petals fixed, and label
the fibre over their common vertex by $\{0,\ldots,d-1\}$. For each positive petal take the
permutation carrying a starting label to the endpoint of the lift. The graph made from these
labels by attaching one interval from $i$ to its image for each petal and label is
homeomorphic to $E$. Neither connectedness nor a numbering of the fibres away from the vertex
is required.

Source: The two-petal classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, p. 79. Pages 68–69 describe the permutation of sheets by forward endpoints. The
finite-degree statement here is derived. -/
def reconstruction : Model (steps hp l) ≃ₜ E := by
  let _ := hp.t2Space
  have q : IsQuotientMap (evalRaw hp l) :=
    (evalRaw hp l).continuous.isClosedMap.isQuotientMap (evalRaw hp l).continuous
      (eval_onto hp l)
  exact
    (Homeomorph.Quotient.congrRight (r := Setoid.ker (key (steps hp l))) (r' :=
          Setoid.ker (evalRaw hp l)) (fun x y ↦ (eval_factors hp l x y).symm)).trans
      q.homeomorph

lemma reconstruct_edge (k : Bool) (i : Fin d) (t : unitInterval) :
    reconstruction hp l (edgePoint (steps hp l) k i t) =
      hp.liftPath (petal k).toContinuousMap (l i).val
        ((petal k).source.trans (l i).property.symm) t :=
  by rfl

lemma reconstruct_vertex (i : Fin d) :
    reconstruction hp l (vertex (steps hp l) i) = (l i).val := by
  rw [← edge_zero _ false i]; exact lifted_zero hp l false i

lemma reconstruct_over (x : Model (steps hp l)) :
    p (reconstruction hp l x) = projection (steps hp l) x := by
  rcases x with ⟨⟨⟨k, t⟩, i⟩⟩
  exact lifted_proj hp l k i t

lemma edge_transport (k : Bool) (i : Fin d) :
    (covering a).monodromy (.mk (petal k)) (labels a i) = labels a (a k i) := by
  apply Subtype.ext
  refine
    ((covering a).monodromy_eq_apply_one (e := labels a i) (Γ :=
          (edge a k i).toContinuousMap) (funext (project_edge a k i))
          (edge_zero a k i)).trans
      (edge_one a k i)

variable {b : Steps d}
abbrev Respects (a b : Steps d) (u : Equiv.Perm (Fin d)) :=
  ∀ k i, u (a k i) = b k (u i)

private lemma rename_eq (u : Equiv.Perm (Fin d)) (h : Respects a b u) (x y : R × Fin d)
    (e : key a x = key a y) : key b (x.1, u x.2) = key b (y.1, u y.2) := by
  have comm (z : R × Fin d) : endLabel b z.1 (u z.2) = u (endLabel a z.1 z.2) := by
    simp only [endLabel]; split_ifs with hn
    · exact (h _ _).symm
    · rfl
  have eq := congrArg Prod.fst e
  exact
    Prod.ext eq
      ((comm x).trans ((congrArg (fun z : B × Fin d ↦ u z.2) e).trans (comm y).symm))

private def rename (u : Equiv.Perm (Fin d)) (h : Respects a b u) : C(Model a, Model b) :=
  ⟨Quotient.map (fun z ↦ (z.1, u z.2)) (fun {x y} ↦ rename_eq a u h x y),
    (rawQ a).continuous_iff.mpr
      ((rawQ b).continuous.comp
        (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)))⟩

private lemma rename_at (u : Equiv.Perm (Fin d)) (h : Respects a b u) (k : Bool) (i : Fin d)
    (t : unitInterval) : rename a u h (edgePoint a k i t) = edgePoint b k (u i) t := by rfl

private lemma respects_symm (u : Equiv.Perm (Fin d)) (h : Respects a b u) :
    Respects b a u.symm := by
  intro k i; apply u.injective
  rw [u.apply_symm_apply, h, u.apply_symm_apply]

def relabel (u : Equiv.Perm (Fin d)) (h : Respects a b u) : Model a ≃ₜ Model b where
  toFun := rename a u h
  invFun := rename b u.symm (respects_symm a u h)
  left_inv := by
    rintro ⟨⟨⟨k, t⟩, i⟩⟩
    change rename b _ _ (rename a _ _ (edgePoint a k i t)) = _
    rw [rename_at, rename_at, u.symm_apply_apply]; rfl
  right_inv := by
    rintro ⟨⟨⟨k, t⟩, i⟩⟩
    change rename a _ _ (rename b _ _ (edgePoint b k i t)) = _
    rw [rename_at, rename_at, u.apply_symm_apply]; rfl
  continuous_toFun := (rename ..).continuous
  continuous_invFun := (rename ..).continuous

lemma relabel_edge (u : Equiv.Perm (Fin d)) (h : Respects a b u) (k : Bool) (i : Fin d)
    (t : unitInterval) : relabel a u h (edgePoint a k i t) = edgePoint b k (u i) t :=
  rename_at a u h k i t

lemma relabel_vertex (u : Equiv.Perm (Fin d)) (h : Respects a b u) (i : Fin d) :
    relabel a u h (vertex a i) = vertex b (u i) := by
  rw [← edge_zero _ false i, relabel_edge, edge_zero]

lemma relabel_over (u : Equiv.Perm (Fin d)) (h : Respects a b u) (x : Model a) :
    projection b (relabel a u h x) = projection a x := by
  rcases x with ⟨⟨⟨k, t⟩, i⟩⟩
  exact (congrArg (projection b) (relabel_edge a u h k i t)).trans (project_edge ..)

/-! ## Isomorphisms and connectedness -/

variable {F : Type*} [TopologicalSpace F] {q : F → B}
private def onFiber (H : E ≃ₜ F) (h : ∀ e, q (H e) = p e) :
    (p ⁻¹' {origin}) ≃ (q ⁻¹' {origin}) :=
  H.toEquiv.subtypeEquiv fun x ↦ (show p x = origin ↔ q (H x) = origin by rw [h])

private def induced (H : Model a ≃ₜ Model b)
    (h : ∀ x, projection b (H x) = projection a x) : Equiv.Perm (Fin d) :=
  ((labels a).trans (onFiber H h)).trans (labels b).symm

private lemma induced_at (H : Model a ≃ₜ Model b)
    (h : ∀ x, projection b (H x) = projection a x) (i : Fin d) :
    H (vertex a i) = vertex b (induced a H h i) :=
  (congrArg Subtype.val ((labels b).apply_symm_apply ((onFiber H h) (labels a i)))).symm

private lemma intertwines (H : Model a ≃ₜ Model b)
    (h : ∀ x, projection b (H x) = projection a x) (k : Bool) (i : Fin d) :
    (fun t ↦ H (edgePoint a k i t)) = edgePoint b k (induced a H h i) := by
  apply
    (covering b).eq_of_comp_eq (H.continuous.comp (edge a k i).continuous)
      (edge b k _).continuous ?_ 0 ?_
  · funext t; exact (h _).trans ((project_edge a k i t).trans (project_edge b k _ t).symm)
  · change H (edgePoint a k i 0) = edgePoint b k _ 0; rw [edge_zero, edge_zero]
    exact induced_at ..

private lemma induced_respects (H : Model a ≃ₜ Model b)
    (h : ∀ x, projection b (H x) = projection a x) : Respects a b (induced a H h) := by
  intro k i; apply (labels b).injective; apply Subtype.ext; change vertex b _ = vertex b _
  rw [← induced_at, ← edge_one a k i, ← edge_one b k (induced a H h i)]
  exact congrFun (intertwines a H h k i) 1

def isoEquiv :
    { H : Model a ≃ₜ Model b // ∀ x, projection b (H x) = projection a x } ≃
      { u : Equiv.Perm (Fin d) // Respects a b u } where
  toFun H := ⟨induced a H.val H.property, induced_respects a H.val H.property⟩
  invFun u := ⟨relabel a u.val u.property, relabel_over a u.val u.property⟩
  left_inv
    H := by
    apply Subtype.ext; apply Homeomorph.ext; rintro ⟨⟨⟨k, t⟩, i⟩⟩
    exact
      (relabel_edge a _ (induced_respects a H.val H.property) k i t).trans
        (congrFun (intertwines a H.val H.property k i) t).symm
  right_inv
    u := by
    apply Subtype.ext; apply Equiv.ext; intro i; apply (labels b).injective
    apply Subtype.ext
    exact
      (induced_at a _ (relabel_over a u.val u.property) i).symm.trans (relabel_vertex ..)

lemma iso_at (H : { H : Model a ≃ₜ Model b // ∀ x, projection b (H x) = projection a x })
    (i : Fin d) : H.val (vertex a i) = vertex b ((isoEquiv a H).val i) :=
  induced_at ..

/-- **Two labelled rose models give the same unmarked cover exactly by simultaneous conjugacy.**

Fix the two oriented circles in a figure eight. From each ordered pair $(A,B)$ of permutations
of a $d$-element set, make the covering by attaching edges $i\to Ai$ and $i\to Bi$ with their
respective petal labels. Two such coverings, with no distinguished starting sheet, are
homeomorphic over the identity on the figure eight if and only if a single sheet permutation
intertwines both first steps and both second steps. The two base petals are not exchanged or
reversed.

Source: The two-petal classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, p. 79. Pages 68–69 describe the permutation of sheets by forward endpoints. The
finite-degree statement here is derived. -/
lemma iso_iff :
    (∃ H : Model a ≃ₜ Model b, ∀ x, projection b (H x) = projection a x) ↔
      ∃ u : Equiv.Perm (Fin d), Respects a b u := by
  constructor
  · rintro ⟨H, h⟩; exact ⟨_, induced_respects a H h⟩
  · rintro ⟨u, h⟩; exact ⟨_, relabel_over a u h⟩

lemma based_iso_iff (i j : Fin d) :
    (∃ H : Model a ≃ₜ Model b,
        (∀ x, projection b (H x) = projection a x) ∧ H (vertex a i) = vertex b j) ↔
      ∃ u : Equiv.Perm (Fin d), Respects a b u ∧ u i = j := by
  constructor
  · rintro ⟨H, h, e⟩; refine ⟨_, induced_respects a H h, ?_⟩; apply (labels b).injective
    exact Subtype.ext ((induced_at a H h i).symm.trans e)
  · rintro ⟨u, h, e⟩
    exact ⟨_, relabel_over a u h, (relabel_vertex a u h i).trans (congrArg (vertex b) e)⟩

private lemma centralizer_mem (u : Equiv.Perm (Fin d)) :
    Respects a a u ↔ u ∈ Subgroup.centralizer (range a) := by
  constructor
  · intro h; apply Subgroup.mem_centralizer_iff.mpr; rintro _ ⟨k, rfl⟩
    exact Equiv.ext fun i ↦ (h k i).symm
  · intro h k i
    exact
      (congrArg (fun g : Equiv.Perm (Fin d) ↦ g i)
          (Subgroup.mem_centralizer_iff.mp h _ ⟨k, rfl⟩)).symm

/-- **The deck group of a finite rose model is the common centralizer of its two steps.**

On a figure eight with fixed oriented petals, take the covering specified by permutations
$A,B$ of $d$ sheets. Its group of homeomorphisms preserving the projection is isomorphic to
the subgroup of sheet permutations commuting with both $A$ and $B$. No connectivity hypothesis
is imposed on the total space.

Source: The two-petal classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, p. 79. Pages 68–69 describe the permutation of sheets by forward endpoints. The
finite-degree statement here is derived. -/
def deckEquiv : deck (projection a) ≃* Subgroup.centralizer (range a) := by
  let e :
    deck (projection a) ≃
      { H : Model a ≃ₜ Model a // ∀ x, projection a (H x) = projection a x } :=
    { toFun g := ⟨g.val, congrFun g.property⟩
      invFun H := ⟨H.val, funext H.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let v := (e.trans (isoEquiv a)).trans (Equiv.subtypeEquivRight (centralizer_mem a))
  refine { toEquiv := v, map_mul' := ?_ }
  intro g h; apply Subtype.ext; apply Equiv.ext; intro i; apply (labels a).injective
  apply Subtype.ext
  change
    vertex a (induced a (g * h).val (congrFun (g * h).property) i) =
      vertex a
        (induced a g.val (congrFun g.property) (induced a h.val (congrFun h.property) i))
  rw [← induced_at, ← induced_at, ← induced_at]; rfl

lemma deck_at (g : deck (projection a)) (i : Fin d) :
    g • vertex a i = vertex a ((deckEquiv a g).val i) :=
  induced_at a g.val (congrFun g.property) i

private lemma deck_card :
    Nat.card (deck (projection a)) = Nat.card { u : Equiv.Perm (Fin d) // Respects a a u } :=
  Nat.card_congr ((deckEquiv a).toEquiv.trans
    (Equiv.subtypeEquivRight (fun u ↦ (centralizer_mem a u).symm)))

-- Invariant two-colourings detect whether the two steps generate a single orbit.

-- Invariant two-colourings detect whether the two steps generate a single orbit.
private abbrev TransitivePair (a : Steps d) :=
  ∀ f : Fin d → Bool, (∀ k i, f (a k i) = f i) → ∀ i j, f i = f j

private def color (f : Fin d → Bool) (h : ∀ k i, f (a k i) = f i) : C(Model a, Bool) := by
  have eq (z : R × Fin d) : f (endLabel a z.1 z.2) = f z.2 := by
    simp only [endLabel]
    split_ifs
    · exact h _ _
    · rfl
  refine
    ⟨Quotient.lift (fun z : R × Fin d ↦ f z.2)
        (fun x y e ↦
          (eq x).symm.trans ((congrArg (fun z : B × Fin d ↦ f z.2) e).trans (eq y))),
      (rawQ a).continuous_iff.mpr
        (show Continuous (fun z : R × Fin d ↦ f z.2) from
          (continuous_of_discreteTopology : Continuous f).comp continuous_snd)⟩

private lemma vertex_color (f : Fin d → Bool) (h : ∀ k i, f (a k i) = f i) (i : Fin d) :
    color a f h (vertex a i) = f i := by rw [← edge_zero a false i]; rfl

private lemma transitive_of_connected [PreconnectedSpace (Model a)] : TransitivePair a := by
  intro f h i j; let g := color a f h
  exact
    (vertex_color a f h i).symm.trans
      ((isPreconnected_univ.constant g.continuous.continuousOn (x := vertex a i) (y :=
            vertex a j) trivial trivial).trans
        (vertex_color a f h j))

private lemma vertex_join (h : TransitivePair a) (i j : Fin d) :
    Joined (vertex a i) (vertex a j) := by
  classical
  let f (j : Fin d) := decide (Joined (vertex a i) (vertex a j))
  have inv (k : Bool) (s : Fin d) : f (a k s) = f s := by
    change decide _ = decide _
    apply congrArg (fun P : Prop ↦ decide P); apply propext
    have e : Joined (vertex a s) (vertex a (a k s)) := ⟨edge a k s⟩
    exact ⟨fun p ↦ p.trans e.symm, fun p ↦ p.trans e⟩
  have eq := h f inv i j
  have t : f i = true := by apply decide_eq_true; exact Joined.refl _
  exact of_decide_eq_true (eq.symm.trans t)

private lemma path_connected (h : TransitivePair a) [Nonempty (Fin d)] :
    PathConnectedSpace (Model a) := by
  refine ⟨⟨vertex a (Classical.choice inferInstance)⟩, ?_⟩
  rintro ⟨⟨⟨k, t⟩, i⟩⟩ ⟨⟨⟨s, v⟩, j⟩⟩
  have J (k : Bool) (i : Fin d) (t : unitInterval) :
    Joined (vertex a i) (edgePoint a k i t) := by
    refine
      ⟨{ toFun := fun s ↦ edge a k i (s * t),
          continuous_toFun :=
            (edge a k i).continuous.comp (continuous_id.mul continuous_const),
          source' := by simp, target' := by simp; rfl }⟩
  exact (J k i t).symm.trans ((vertex_join a h i j).trans (J s j v))

private lemma connected_iff [Nonempty (Fin d)] :
    PreconnectedSpace (Model a) ↔ TransitivePair a := by
  constructor
  · intro h; exact transitive_of_connected a
  · intro h; let _ := path_connected a h; infer_instance

/-! ## Small transitive permutation pairs -/

private lemma pair_eta {α : Type*} (f : Bool → α) : Bool.rec (f false) (f true) = f := by
  funext k; cases k <;> rfl

abbrev double (j : Fin 3) : Steps 2 :=
  let s : Equiv.Perm (Fin 2) := swap 0 1
  ![Bool.rec s 1, Bool.rec 1 s, Bool.rec s s] j

abbrev triple (j : Fin 7) : Steps 3 :=
  let r := finRotate 3
  let s : Equiv.Perm (Fin 3) := swap 0 1
  let t : Equiv.Perm (Fin 3) := swap 1 2
  ![Bool.rec r 1, Bool.rec 1 r, Bool.rec r r, Bool.rec r r⁻¹,
    Bool.rec s t, Bool.rec s r, Bool.rec r s] j

private def list₂ : Fin 2 → Equiv.Perm (Fin 2) :=
  ![1, swap 0 1]

private def list₃ : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, finRotate 3, (finRotate 3)⁻¹, swap 0 1, swap 1 2, swap 0 2]

private lemma full_list {m n : ℕ} (D : Fin m → Equiv.Perm (Fin n))
    (inj : ∀ i j, (∀ k, D i k = D j k) → i = j) (sz : m = n.factorial) : Bijective D := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact
    ⟨fun i j eq ↦ inj i j (fun k ↦ congrArg (· k) eq), by
      simpa [Fintype.card_perm] using sz⟩

private lemma full₂ : Bijective list₂ :=
  full_list _ (by decide) (by decide)

private lemma full₃ : Bijective list₃ :=
  full_list _ (by decide) (by decide)

private abbrev Short (a : Steps d) :=
  ∀ i j, i = j ∨ (∃ k, a k i = j) ∨ ∃ k l, a l (a k i) = j

private lemma short_trans {a : Steps d} (h : Short a) : TransitivePair a := by
  intro f hf i j; rcases h i j with rfl | ⟨k, rfl⟩ | ⟨k, l, rfl⟩
  · rfl
  · exact (hf k i).symm
  · rw [hf, hf]

private lemma sqshort₂ : ∀ k, Short (double k) := by decide

private lemma sqshort₃ : ∀ k, Short (triple k) := by decide

lemma connected_double (k : Fin 3) : PathConnectedSpace (Model (double k)) :=
  path_connected _ (short_trans (sqshort₂ k))

lemma connected_triple (k : Fin 7) : PathConnectedSpace (Model (triple k)) :=
  path_connected _ (short_trans (sqshort₃ k))

private lemma not_fixed {a : Steps d} (h : TransitivePair a) (i j : Fin d) (ne : i ≠ j)
    (hi : ∀ k, a k i = i) : False := by
  classical
  let f (v : Fin d) := decide (v = i)
  have hf (k : Bool) (v : Fin d) : f (a k v) = f v := by
    have eq : a k v = i ↔ v = i := by
      calc
        _ ↔ a k v = a k i := by rw [hi k]
        _ ↔ _ := (a k).injective.eq_iff
    simp [f, eq]
  have := h f hf i j; simp [f, Ne.symm ne] at this

-- Every pair either fixes a common sheet or has an explicit conjugator to the table.
-- The finite tests below use kernel reduction on the two or six listed permutations.
private abbrev CompleteTest {m n k : ℕ} (D : Fin m → Equiv.Perm (Fin n))
    (M : Fin k → Steps n) :=
  ∀ i j : Fin m,
    (∃ v w : Fin n, v ≠ w ∧ D i v = v ∧ D j v = v) ∨
      ∃ b u, Respects (Bool.rec (D i) (D j)) (M b) (D u)

private abbrev UniqueTest {m n k : ℕ} (D : Fin m → Equiv.Perm (Fin n))
    (M : Fin k → Steps n) :=
  ∀ i j u, Respects (M i) (M j) (D u) → i = j

set_option maxRecDepth 10000 in
private lemma complete₃ : CompleteTest list₃ triple := by decide

private lemma complete₂ : CompleteTest list₂ double := by decide

set_option maxRecDepth 10000 in
private lemma unique₃ : UniqueTest list₃ triple := by decide

private lemma unique₂ : UniqueTest list₂ double := by decide

private lemma rep_exists {m n k : ℕ} {D : Fin m → Equiv.Perm (Fin n)}
    {M : Fin k → Steps n} (sur : Surjective D) (hc : CompleteTest D M)
    (a : Steps n) (ha : TransitivePair a) : ∃ j u, Respects a (M j) u := by
  obtain ⟨x, hx⟩ := sur (a false); obtain ⟨y, hy⟩ := sur (a true)
  have e : Bool.rec (D x) (D y) = a := by rw [hx, hy, pair_eta]
  rcases hc x y with ⟨i, j, ne, fi, fj⟩ | ⟨z, u, h⟩
  · apply (not_fixed ha i j ne ?_).elim
    intro k; cases k
    · exact hx ▸ fi
    · exact hy ▸ fj
  · exact ⟨z, D u, e ▸ h⟩

private lemma rep_distinct {m n k : ℕ} {D : Fin m → Equiv.Perm (Fin n)}
    {M : Fin k → Steps n} (sur : Surjective D) (hc : UniqueTest D M) (i j : Fin k)
    (h : ∃ u, Respects (M i) (M j) u) : i = j := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, rfl⟩ := sur u; exact hc i j v hu

private abbrev ConnectedTest {m n : ℕ} (D : Fin m → Equiv.Perm (Fin n))
    (p : Fin m × Fin m) :=
  Short (Bool.rec (D p.1) (D p.2))

private lemma labelled₃ :
    Fintype.card { p : Fin 6 × Fin 6 // ConnectedTest list₃ p } = 26 := by decide

private lemma short_iff {m n k : ℕ} {D : Fin m → Equiv.Perm (Fin n)}
    {M : Fin k → Steps n} (sur : Surjective D) (h : CompleteTest D M)
    (sh : ∀ j, Short (M j)) (a : Steps n) : TransitivePair a ↔ Short a := by
  refine ⟨?_, short_trans⟩; intro ha; obtain ⟨j, u, hu⟩ := rep_exists sur h a ha; intro i v
  rcases sh j (u i) (u v) with eq | ⟨k, eq⟩ | ⟨k, l, eq⟩
  · exact Or.inl (u.injective eq)
  · exact Or.inr (Or.inl ⟨k, u.injective ((hu k i).trans eq)⟩)
  · exact
      Or.inr
        (Or.inr ⟨k, l, u.injective ((hu l _).trans ((congrArg (M j l) (hu k i)).trans eq))⟩)

private lemma labelled_color_count :
    Nat.card { a : Steps 3 // TransitivePair a } = 26 := by
  let e := Equiv.ofBijective list₃ full₃
  let pairEquiv : Fin 6 × Fin 6 ≃ Steps 3 :=
    { toFun x := Bool.rec (e x.1) (e x.2)
      invFun f := (e.symm (f false), e.symm (f true))
      left_inv x := Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
      right_inv f := by funext k; cases k <;> exact e.apply_symm_apply _ }
  have sub :=
    pairEquiv.subtypeEquiv (p := ConnectedTest list₃) (q := TransitivePair)
      (fun x ↦ (short_iff full₃.surjective complete₃ sqshort₃ _).symm)
  rw [← Nat.card_congr sub, Nat.card_eq_fintype_card]; exact labelled₃

/-! ## Classification over the identity of the figure eight -/
abbrev Over {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X → B)
    (q : Y → B) :=
  ∃ H : X ≃ₜ Y, ∀ x, q (H x) = p x

abbrev Marked {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : X → B)
    (q : Y → B) (x : X) (y : Y) :=
  ∃ H : X ≃ₜ Y, (∀ z, q (H z) = p z) ∧ H x = y

private lemma pre_of_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] (H : X ≃ₜ Y) : PreconnectedSpace X :=
  preconnectedSpace_iff_univ.mpr
    ((H.isPreconnected_image).mp (by simp [H.surjective.range_eq, isPreconnected_univ]))

private def numbering (n : ℕ) [NeZero n] (p : E → B)
    (hn : Nat.card (p ⁻¹' {origin}) = n) : Fin n ≃ p ⁻¹' {origin} :=
  let _ := Nat.finite_of_card_ne_zero (hn.trans_ne (NeZero.ne n))
  let _ := Fintype.ofFinite (p ⁻¹' {origin})
  (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm

private lemma iso_models {m n k : ℕ} {D : Fin m → Equiv.Perm (Fin n)}
    {M : Fin k → Steps n} (sur : Surjective D) (uc : UniqueTest D M) (i j : Fin k)
    (h : Over (projection (M i)) (projection (M j))) : i = j :=
  rep_distinct sur uc _ _ ((iso_iff (M i)).mp h)

include hp in
private lemma over_choice {m n k : ℕ} [NeZero n] {D : Fin m → Equiv.Perm (Fin n)}
    {M : Fin k → Steps n} (sur : Surjective D) (ec : CompleteTest D M)
    (uc : UniqueTest D M) [PreconnectedSpace E] (hn : Nat.card (p ⁻¹' {origin}) = n) :
    ∃! j, Over (projection (M j)) p := by
  let l := numbering n p hn; let a := steps hp l; let H := reconstruction hp l
  let _ : PreconnectedSpace (Model a) := pre_of_equiv H
  obtain ⟨j, u, hu⟩ := rep_exists sur ec a (transitive_of_connected a)
  let reindex := relabel a u hu
  let J := reindex.symm.trans H
  have hj (x : Model (M j)) : p (J x) = projection (M j) x :=
    (reconstruct_over hp l _).trans
      ((relabel_over a u hu (reindex.symm x)).symm.trans
        (congrArg (projection (M j)) (reindex.apply_symm_apply x)))
  refine ⟨j, ⟨J, hj⟩, ?_⟩; rintro i ⟨G, hg⟩; apply iso_models sur uc i j
  exact
    ⟨G.trans J.symm, fun x ↦
      (hj _).symm.trans ((congrArg p (J.apply_symm_apply _)).trans (hg x))⟩

include hp in
/-- **The figure eight has exactly three connected unmarked double covers.**

Keep the two positive petals of a figure eight fixed and let $s=(0\,1)$. Every connected
covering with two sheets over the common vertex is isomorphic over the identity of the base to
exactly one of the permutation models $(s,1),(1,s),(s,s)$. An entry records which sheet the
positive lift along the corresponding petal reaches. The isomorphism is not required to
preserve any chosen sheet.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, printed p. 79; pp. 68–69 describe the monodromy permutations. The stated list
records the forward orientation of each petal. -/
theorem classify_double [PreconnectedSpace E] (hn : Nat.card (p ⁻¹' {origin}) = 2) :
    ∃! j : Fin 3, Over (projection (double j)) p :=
  over_choice hp full₂.surjective complete₂ unique₂ hn

include hp in
/-- **The figure eight has exactly seven connected unmarked triple covers.**

Fix the two oriented petals of a figure eight. Write $r=(0\,1\,2)$, $s=(0\,1)$ and $t=(1\,2)$.
Every connected three-sheeted cover is isomorphic over the identity of the base to exactly one
of the seven models $(r,1),(1,r),(r,r),(r,r^{-1}),(s,t),(s,r),(r,s)$. The ordered pair
prescribes the forward endpoints of the two lifts from each sheet, not an ordering of the
sheets that an isomorphism must preserve.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, printed p. 79; pp. 68–69 describe the monodromy permutations. The stated list
records the forward orientation of each petal. -/
theorem classify_triple [PreconnectedSpace E] (hn : Nat.card (p ⁻¹' {origin}) = 3) :
    ∃! j : Fin 7, Over (projection (triple j)) p :=
  over_choice hp full₃.surjective complete₃ unique₃ hn

lemma double_iso_iff (i j : Fin 3) :
    Over (projection (double i)) (projection (double j)) ↔ i = j :=
  ⟨iso_models full₂.surjective unique₂ i j, fun e ↦ e ▸ ⟨Homeomorph.refl _, fun _ ↦ rfl⟩⟩

lemma triple_iso_iff (i j : Fin 7) :
    Over (projection (triple i)) (projection (triple j)) ↔ i = j :=
  ⟨iso_models full₃.surjective unique₃ i j, fun e ↦ e ▸ ⟨Homeomorph.refl _, fun _ ↦ rfl⟩⟩

private lemma deck_count {m n : ℕ} {D : Fin m → Equiv.Perm (Fin n)} (f : Bijective D)
    (a : Steps n) :
    Nat.card (deck (projection a)) = Fintype.card { j : Fin m // Respects a a (D j) } := by
  rw [deck_card]
  let e := (Equiv.ofBijective D f).subtypeEquivOfSubtype (p := fun u ↦ Respects a a u)
  exact (Nat.card_congr e.symm).trans Nat.card_eq_fintype_card

lemma deck_double (j : Fin 3) : Nat.card (deck (projection (double j))) = 2 := by
  rw [deck_count full₂]
  exact
    (by decide :
        ∀ j : Fin 3,
          Fintype.card { i : Fin 2 // Respects (double j) (double j) (list₂ i) } = 2)
      j

lemma deck_triple (j : Fin 7) :
    Nat.card (deck (projection (triple j))) = (if j.val < 4 then 3 else 1) := by
  rw [deck_count full₃]
  exact
    (by decide :
        ∀ j : Fin 7,
          Fintype.card { i : Fin 6 // Respects (triple j) (triple j) (list₃ i) } =
            (if j.val < 4 then 3 else 1))
      j

private abbrev TransitDeck (a : Steps d) :=
  ∀ i j, ∃ u, Respects a a u ∧ u i = j

private lemma regular (a : Steps d) :
    (∀ x y : Model a,
        projection a x = projection a y → ∃ g : deck (projection a), g • x = y) ↔
      TransitDeck a := by
  constructor
  · intro h i j
    obtain ⟨g, e⟩ :=
      h (vertex a i) (vertex a j)
        ((projection_vertex a i).trans (projection_vertex a j).symm)
    exact (based_iso_iff a i j).mp ⟨g.val, congrFun g.property, e⟩
  · intro h x y eq; rcases x with ⟨⟨⟨k, t⟩, i⟩⟩
    let e := endLabel a (k, t); let j := e.symm ((readKey a y).2)
    have hy : edgePoint a k j t = y :=
      (readKey a).injective (Prod.ext eq (e.apply_symm_apply _))
    obtain ⟨u, hu, ui⟩ := h i j
    let g : deck (projection a) := ⟨relabel a u hu, funext (relabel_over a u hu)⟩
    exact
      ⟨g,
        (relabel_edge a u hu k i t).trans
          ((congrArg (fun j ↦ edgePoint a k j t) ui).trans hy)⟩

private lemma normal_iff (a : Steps d) [PathConnectedSpace (Model a)] (i : Fin d) :
    (FundamentalGroup.mapOfEq (projection a) (projection_vertex a i)).range.Normal ↔
      TransitDeck a := by
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (Model a) := (rawQ a).locallyPathConnectedSpace
  exact
    ((covering a).forall_exists_deck_smul_eq_iff_normal (labels a i)).symm.trans (regular a)

private lemma transit_test {m n : ℕ} {D : Fin m → Equiv.Perm (Fin n)} (sur : Surjective D)
    (a : Steps n) : TransitDeck a ↔ ∀ i j, ∃ b, Respects a a (D b) ∧ D b i = j := by
  constructor
  · intro h i j; obtain ⟨u, hu, e⟩ := h i j; obtain ⟨b, rfl⟩ := sur u; exact ⟨b, hu, e⟩
  · intro h i j; obtain ⟨b, hu, e⟩ := h i j; exact ⟨D b, hu, e⟩

lemma double_normal (j : Fin 3) (i : Fin 2) :
    (FundamentalGroup.mapOfEq (projection (double j))
        (projection_vertex (double j) i)).range.Normal := by
  let _ := connected_double j; rw [normal_iff, transit_test full₂.surjective]
  exact
    (by decide :
        ∀ j : Fin 3, ∀ i v, ∃ b, Respects (double j) (double j) (list₂ b) ∧ list₂ b i = v)
      j

/-- **Exactly the first four of the seven connected triple covers are normal.**

Let $r=(0\,1\,2)$, $s=(0\,1)$ and $t=(1\,2)$ act on the three sheets of a figure-eight cover.
In the order $(r,1),(1,r),(r,r),(r,r^{-1}),(s,t),(s,r),(r,s)$, the image of the fundamental
group of the total space in the fundamental group of the base is a normal subgroup exactly for
the first four models. This holds with any vertex in the fibre chosen as basepoint.

Source: Derived here for the unmarked classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 10, p. 79, using the endpoint description on pp. 68–69. -/
lemma triple_normal_iff (j : Fin 7) (i : Fin 3) :
    (FundamentalGroup.mapOfEq (projection (triple j))
          (projection_vertex (triple j) i)).range.Normal ↔
      j.val < 4 := by
  let _ := connected_triple j; rw [normal_iff, transit_test full₃.surjective]
  exact
    (by decide :
        ∀ j : Fin 7,
          (∀ i v, ∃ b, Respects (triple j) (triple j) (list₃ b) ∧ list₃ b i = v) ↔
            j.val < 4)
      j

abbrev marks : Fin 13 → Fin 7 × Fin 3 :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0),
    (6, 1), (6, 2)]

private lemma mark_all :
    ∀ (j : Fin 7) (v : Fin 3),
      ∃ k : Fin 13,
        ∃ r : Fin 6,
          Respects (triple (marks k).1) (triple j) (list₃ r) ∧ list₃ r (marks k).2 = v :=
  by decide

private lemma mark_unique :
    ∀ (i j : Fin 13) (r : Fin 6),
      Respects (triple (marks i).1) (triple (marks j).1) (list₃ r) →
        list₃ r (marks i).2 = (marks j).2 → i = j :=
  by decide

lemma marked_triple_iff (i j : Fin 13) :
    Marked (projection (triple (marks i).1)) (projection (triple (marks j).1))
        (vertex (triple (marks i).1) (marks i).2)
        (vertex (triple (marks j).1) (marks j).2) ↔
      i = j := by
  constructor
  · intro h; obtain ⟨u, hu, e⟩ := (based_iso_iff _ _ _).mp h
    obtain ⟨r, hr⟩ := full₃.surjective u; subst u; exact mark_unique i j r hu e
  · rintro rfl; exact ⟨Homeomorph.refl _, fun _ ↦ rfl, rfl⟩

include hp in
/-- **Marking one sheet gives thirteen classes of connected triple covers of the figure eight.**

Fix two oriented petals of a figure eight and distinguish one point over their common vertex.
Every connected triple cover with this mark is isomorphic over the identity of the base,
preserving the mark, to exactly one of thirteen models. For $r=(0\,1\,2)$, $s=(0\,1)$ and
$t=(1\,2)$, take sheet zero in each of $(r,1),(1,r),(r,r),(r,r^{-1})$, and take each of the
three sheets separately in $(s,t),(s,r),(r,s)$.

Source: Derived here for the unmarked classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 10, p. 79, using the endpoint description on pp. 68–69. -/
theorem classify_marked_triple [PreconnectedSpace E] (hn : Nat.card (p ⁻¹' {origin}) = 3)
    (e : p ⁻¹' {origin}) :
    ∃! k : Fin 13,
      Marked (projection (triple (marks k).1)) p (vertex (triple (marks k).1) (marks k).2)
        e.val := by
  obtain ⟨j, ⟨H, hH⟩, _⟩ := classify_triple hp hn
  let a := triple j
  let w : (projection a) ⁻¹' {origin} :=
    ⟨H.symm e.val, (hH _).symm.trans ((congrArg p (H.apply_symm_apply _)).trans e.property)⟩
  obtain ⟨v, hv⟩ := (labels a).surjective w; obtain ⟨k, r, hu, hv'⟩ := mark_all j v
  obtain ⟨G, hG, eq⟩ := (based_iso_iff (triple (marks k).1) _ _).mpr ⟨list₃ r, hu, hv'⟩
  let J := G.trans H
  have Jp (x) : p (J x) = projection (triple (marks k).1) x := (hH _).trans (hG x)
  have J0 : J (vertex (triple (marks k).1) (marks k).2) = e.val :=
    (congrArg H eq).trans
      ((congrArg H (congrArg Subtype.val hv)).trans (H.apply_symm_apply _))
  refine ⟨k, ⟨J, Jp, J0⟩, ?_⟩; rintro l ⟨L, hL, L0⟩; apply (marked_triple_iff l k).mp
  exact
    ⟨L.trans J.symm, fun x ↦
      (Jp _).symm.trans ((congrArg p (J.apply_symm_apply _)).trans (hL x)),
      J.symm_apply_eq.mpr (L0.trans J0.symm)⟩

private lemma colored_orbit (a : Steps d) :
    TransitivePair a ↔ MulAction.IsPretransitive (Subgroup.closure (range a)) (Fin d) := by
  let G := Subgroup.closure (range a)
  constructor
  · intro h; constructor; intro i j
    classical
    let f (v : Fin d) := decide (v ∈ MulAction.orbit G i)
    have inv (k : Bool) (v : Fin d) : f (a k v) = f v := by
      let g : G := ⟨a k, Subgroup.subset_closure ⟨k, rfl⟩⟩
      have hv : (a k v ∈ MulAction.orbit G i) ↔ v ∈ MulAction.orbit G i := by
        change g • v ∈ _ ↔ _
        rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
      simp [f, hv]
    have hi : f i = true := by apply decide_eq_true; exact MulAction.mem_orbit_self _
    exact MulAction.mem_orbit_iff.mp (of_decide_eq_true ((h f inv i j).symm.trans hi))
  · intro h f inv i j; obtain ⟨⟨u, hu⟩, e⟩ := h.exists_smul_eq i j
    have H : ∀ x, f (u x) = f x := by
      clear e
      induction hu using Subgroup.closure_induction with
      | mem g hg => obtain ⟨k, rfl⟩ := hg; exact inv k
      | one => exact fun _ ↦ rfl
      | mul x y _ _ hx hy => exact fun v ↦ (hx (y v)).trans (hy v)
      | inv x _ hx =>
        intro v
        exact (hx (x.symm v)).symm.trans (congrArg f (x.apply_symm_apply v))
    exact (H i).symm.trans (congrArg f e)

/-- **A finite rose cover is connected exactly when its two steps act transitively.**

Let $A,B$ be permutations of the same finite nonempty set of sheets. Form the covering of the
figure eight with one directed edge out of each sheet for each petal, ending at the sheet
prescribed by its permutation. The total space is connected if and only if the permutation
group generated by $A$ and $B$ acts transitively on the sheets.

Source: The two-petal classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 10, p. 79. Pages 68–69 describe the permutation of sheets by forward endpoints. The
finite-degree statement here is derived. -/
theorem connected_iff_transitive (a : Steps d) [Nonempty (Fin d)] :
    PreconnectedSpace (Model a) ↔
      MulAction.IsPretransitive (Subgroup.closure (range a)) (Fin d) :=
  (connected_iff a).trans (colored_orbit a)

/-- **There are twenty-six transitive ordered pairs of permutations on three named sheets.**

On the fixed set $\{0,1,2\}$ there are twenty-six ordered pairs of permutations whose
generated subgroup acts transitively. All three sheet labels and both generator labels are
retained; pairs are not identified by conjugation. This counts the fully labelled monodromy
data, not the unmarked coverings.

Source: Derived here for the unmarked classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 10, p. 79, using the endpoint description on pp. 68–69. -/
theorem labelled_triples :
    Nat.card
        { a : Steps 3 //
          MulAction.IsPretransitive (Subgroup.closure (range a)) (Fin 3) } =
      26 := by
  rw [← labelled_color_count]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun a ↦ (colored_orbit a).symm))

theorem classify_marked_double [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hn : Nat.card (p ⁻¹' {origin}) = 2) (e : p ⁻¹' {origin}) :
    ∃! j : Fin 3, Marked (projection (double j)) p (vertex (double j) 0) e.val := by
  obtain ⟨j, ⟨H, hH⟩, uniq⟩ := classify_double hp hn
  let a := double j
  let w : (projection a) ⁻¹' {origin} :=
    ⟨H.symm e.val, (hH _).symm.trans ((congrArg p (H.apply_symm_apply _)).trans e.property)⟩
  obtain ⟨v, hv⟩ := (labels a).surjective w
  have h : TransitDeck a :=
    (transit_test full₂.surjective a).mpr
      ((by decide :
          ∀ j : Fin 3, ∀ i v, ∃ b, Respects (double j) (double j) (list₂ b) ∧ list₂ b i = v)
        j)
  obtain ⟨u, hu, eq⟩ := h 0 v
  refine
    ⟨j, ⟨(relabel a u hu).trans H, fun x ↦ (hH _).trans (relabel_over a u hu x), ?_⟩, ?_⟩
  · change H (relabel a u hu (vertex a 0)) = e.val; rw [relabel_vertex, eq]
    exact (congrArg H (congrArg Subtype.val hv)).trans (H.apply_symm_apply _)
  · rintro i ⟨G, hG, _⟩; exact uniq i ⟨G, hG⟩

/-! ## The cyclic cover on the first petal -/

namespace CyclicExample
local notation:max "π" n:arg => CyclicWedgeCover.projection (0 : UnitAddCircle) n
local notation:max "cov" n:arg => CyclicWedgeCover.covering (0 : UnitAddCircle) n
variable (n : ℕ) [NeZero n]
private lemma root_zero (z : ZMod n) : n • ZMod.toAddCircle z = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

private def physical (i : Fin n) : π n ⁻¹' {origin} :=
  ⟨CyclicWedgeCover.circlePoint (0 : UnitAddCircle) n
      (ZMod.toAddCircle (ZMod.finEquiv n i)),
    Subtype.ext (Prod.ext (root_zero n _) rfl)⟩

private def numbering : Fin n ≃ π n ⁻¹' {origin} := by
  have sz := CyclicWedgeCover.sheets (0 : UnitAddCircle) n origin
  let _ := Nat.finite_of_card_ne_zero (sz.trans_ne (NeZero.ne n))
  let _ := Fintype.ofFinite (π n ⁻¹' {origin})
  refine
    Equiv.ofBijective (physical n)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h; apply (ZMod.finEquiv n).injective
    exact
      ZMod.toAddCircle_injective n (congrArg (fun x : π n ⁻¹' {origin} ↦ x.val.val.1) h)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact sz.symm

private lemma first_step (i : Fin n) :
    steps (cov n) (numbering n) false i =
      (ZMod.finEquiv n).symm ((ZMod.finEquiv n) i + 1) := by
  apply (numbering n).injective; rw [step_at]; apply Subtype.ext
  let L := CyclicWedgeCover.edge (0 : UnitAddCircle) n (ZMod.finEquiv n i)
  have eq :=
    (cov n).monodromy_eq_apply_one (γ := petal false) (e := numbering n i) (Γ :=
      L.toContinuousMap)
      (funext fun t ↦ CyclicWedgeCover.projection_edge (0 : UnitAddCircle) n _ t) L.source
  refine eq.trans (L.target.trans ?_)
  change
    CyclicWedgeCover.circlePoint 0 n _ =
      CyclicWedgeCover.circlePoint 0 n (ZMod.toAddCircle ((ZMod.finEquiv n) _))
  rw [RingEquiv.apply_symm_apply]

private lemma second_step (i : Fin n) : steps (cov n) (numbering n) true i = i := by
  apply (numbering n).injective; rw [step_at]; apply Subtype.ext
  let z := (ZMod.finEquiv n) i
  let L : C(unitInterval, CyclicWedgeCover.total (0 : UnitAddCircle) n) :=
    ⟨fun t ↦ ⟨(ZMod.toAddCircle z, (t.val : UnitAddCircle)), Or.inl (root_zero n z)⟩,
      ((continuous_const (y := ZMod.toAddCircle z)).prodMk
            ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)).subtype_mk
        _⟩
  have h0 : L 0 = (numbering n i).val := by
    apply Subtype.ext
    exact Prod.ext rfl (by change ((0 : ℝ) : UnitAddCircle) = 0; simp)
  have h1 : L 1 = (numbering n i).val := by
    apply Subtype.ext
    exact Prod.ext rfl (AddCircle.coe_period (1 : ℝ))
  have hl (t : unitInterval) : π n (L t) = petal true t :=
    Subtype.ext (Prod.ext (root_zero n z) rfl)
  exact
    ((cov n).monodromy_eq_apply_one (γ := petal true) (e := numbering n i) (Γ := L)
          (funext hl) h0).trans
      h1

private lemma standard {a : Steps n} (h : steps (cov n) (numbering n) = a) :
    Over (projection a) (π n) := by
  subst a
  exact ⟨_, reconstruct_over (cov n) (numbering n)⟩

lemma double_model : Over (projection (double 0)) (π 2) := by
  apply standard 2; funext k; apply Equiv.ext; intro i; cases k
  · rw [first_step]
    exact
      (by decide :
          ∀ i : Fin 2, (ZMod.finEquiv 2).symm ((ZMod.finEquiv 2) i + 1) = double 0 false i)
        i
  · exact second_step 2 i

lemma triple_model : Over (projection (triple 0)) (π 3) := by
  apply standard 3; funext k; apply Equiv.ext; intro i; cases k
  · rw [first_step]
    exact
      (by decide :
          ∀ i : Fin 3, (ZMod.finEquiv 3).symm ((ZMod.finEquiv 3) i + 1) = triple 0 false i)
        i
  · exact second_step 3 i

end CyclicExample
lemma petal_left (t : unitInterval) : (petal false t).val = ((t.val : UnitAddCircle), 0) :=
  by rfl

lemma petal_right (t : unitInterval) : (petal true t).val = (0, (t.val : UnitAddCircle)) :=
  by rfl

lemma petal_turn (t : unitInterval) :
    (petal false t).val.1 = AddCircle.zsmulLoop 1 0 1 t ∧
      (petal true t).val.2 = AddCircle.zsmulLoop 1 0 1 t :=
  by rw [petal_left, petal_right]; simp [AddCircle.zsmulLoop]

end RoseCover
