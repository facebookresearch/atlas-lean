/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import MathlibExt.Topology.Homotopy.VanKampen
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible

/-!
# The fundamental group of a CW graph, with its edge-loop basis

Fix a simply connected spanning subcomplex of a CW graph. Each one-cell outside the subcomplex
is oriented by its characteristic map. Going to the start of that edge in the subcomplex,
traversing it, and returning in the subcomplex gives one free generator. Different paths to
and from its ends give the same generator. In particular this computes the group relative to
a maximal tree. The edges need not be finite in number; loops and parallel edges are allowed.

The proof presents the graph as its spanning subcomplex with the remaining intervals attached.
Apply the open-cover theorem for fundamental groupoids to the complement of the midpoints and
the union of the open edge interiors. The former retracts onto the spanning subcomplex; each
interval meets it in two components. The change from the first component to the second supplies
one free generator. This works with the weak CW topology even for vertices of infinite degree.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.A,
  Proposition 1A.2 and its proof, pp. 84–85; §1.2, Theorem 1.20 and Example 1.21, p. 43.
  Page numbers here are those of that edition.
-/

open Set Function CategoryTheory FundamentalGroupoid
open MathlibExt.Topology.Homotopy.VanKampenWanted

noncomputable section

namespace Topology.CWComplex.GraphBasis.TwoChart

variable {X : Type*} [TopologicalSpace X]

private abbrev Arr {S : Type*} [TopologicalSpace S] (a b : S) :=
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b

private abbrev inc {S : Set X} {a b : S} (f : Arr a b) : Arr a.val b.val :=
    (FundamentalGroupoid.map (inclusionSub S)).map f

private lemma inc_comp {S : Set X} {a b c : S} (d : Arr a b) (e : Arr b c) :
    inc (d ≫ e) = inc d ≫ inc e :=
    (FundamentalGroupoid.map (inclusionSub S)).map_comp d e

private lemma inc_id {S : Set X} (a : S) : inc (𝟙 (FundamentalGroupoid.mk a)) = 𝟙 _ :=
    (FundamentalGroupoid.map (inclusionSub S)).map_id _

private lemma inc_inv {S : Set X} {a b : S} (p : Arr a b) : inc (inv p) = inv (inc p) :=
    (FundamentalGroupoid.map (inclusionSub S)).map_inv p

private abbrev lu {U V : Set X} (w : (U ∩ V : Set X)) : U := ⟨w.val, w.2.1⟩

private abbrev rv {U V : Set X} (w : (U ∩ V : Set X)) : V := ⟨w.val, w.2.2⟩

private def basedFunctor (r : X) (F : ∀ x : X, Arr r x) :
    FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X r) where
  obj _ := ()
  map {a b} f := End.of (F a.as ≫ f ≫ inv (F b.as))
  map_id a := by apply End.ext; change F a.as ≫ 𝟙 _ ≫ inv _ = 𝟙 _; simp
  map_comp {a b c} f g := by
    apply End.ext
    change F _ ≫ (f ≫ g) ≫ _ = (_ ≫ f ≫ inv (F b.as)) ≫ F b.as ≫ g ≫ _
    simp

private def evalHom {M : Type*} [Group M] (r : X) (D : FundamentalGroupoid X ⥤ SingleObj M) :
    FundamentalGroup X r →* M where
  toFun γ := D.map γ.asHom
  map_one' := D.map_id _
  map_mul' a b := D.map_comp b.asHom a.asHom

private lemma sfun_ext {A G : Type*} [Category A] [Group G] {P Q : A ⥤ SingleObj G}
    (h : ∀ {a b : A} (f : a ⟶ b), (P.map f : G) = Q.map f) : P = Q := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  simpa [SingleObj.comp_as_mul] using h f

private lemma val_eq {A G : Type*} [Category A] [Group G] {P Q : A ⥤ SingleObj G} (h : P = Q)
    {a b : A} (f : a ⟶ b) : (P.map f : G) = Q.map f := by cases h; rfl

private theorem free_of_frame_formulas {ι : Type*} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (r : U) (F : ∀ x : X, Arr r.val x) (F0 : F r.val = 𝟙 _)
    (word : V → FreeGroup ι)
    (hW : ∀ {a b : (U ∩ V : Set X)}, Arr a b → word (rv a) = word (rv b))
    (L R : ι → (U ∩ V : Set X)) (left : ∀ i, Arr r (lu (L i)))
    (cross : ∀ i, Arr (rv (L i)) (rv (R i))) (right : ∀ i, Arr (lu (R i)) r)
    (wL : ∀ i, word (rv (L i)) = 1) (wR : ∀ i, word (rv (R i)) = FreeGroup.of i)
    (hFU : ∀ {u v : U} (a : Arr u v), F u.val ≫ inc a = F v.val)
    (hFV : let φ := FreeGroup.lift fun i ↦ (End.of
          (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫ inc (S := U) (right i)) :
          FundamentalGroup X r.val)
      ∀ {u v : V} (a : Arr u v), End.of (F u.val ≫ inc a ≫ inv (F v.val)) =
        φ (word v * (word u)⁻¹)) :
    ∃ E : FreeGroup ι ≃* FundamentalGroup X r.val, ∀ i,
      E (FreeGroup.of i) = End.of
        (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫ inc (S := U) (right i)) := by
  -- Glue a free-group-valued functor recording the change of side on each band.
  let loop (i : ι) : FundamentalGroup X r.val :=
    .of (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫ inc (S := U) (right i))
  let φ := FreeGroup.lift loop
  let A := SingleObj.differenceFunctor (fun _ : FundamentalGroupoid U ↦ (1 : FreeGroup ι))
  let B := SingleObj.differenceFunctor (fun a : FundamentalGroupoid V ↦ word a.as)
  have comp : FundamentalGroupoid.map (inclusionInterLeft U V) ⋙ A =
    FundamentalGroupoid.map (inclusionInterRight U V) ⋙ B := by
    apply sfun_ext
    intro a b f
    change 1 * (1 : FreeGroup ι)⁻¹ = word (rv b.as) * (word (rv a.as))⁻¹
    rw [hW (a := a.as) (b := b.as) f]
    simp
  obtain ⟨D, hD, _⟩ :=
    (seifert_vanKampen_fundamentalGroupoid_universalProperty hU hV hc A B comp).2
  let ψ := evalHom r.val D
  have hA {u v : U} (f : Arr u v) : (D.map (inc f) : FreeGroup ι) = (1 : FreeGroup ι) := by
    have h := val_eq hD.1 f
    change (D.map (inc f) : FreeGroup ι) = 1 * (1 : FreeGroup ι)⁻¹ at h
    simpa using h
  have hB {u v : V} (f : Arr u v) : (D.map (inc f) : FreeGroup ι) = word v * (word u)⁻¹ :=
    val_eq hD.2 f
  have hleft : ψ.comp φ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i ↦ by
    change ψ (φ (FreeGroup.of i)) = FreeGroup.of i
    rw [show φ (FreeGroup.of i) = loop i from FreeGroup.lift_apply_of]
    change D.map (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫
      inc (S := U) (right i)) = FreeGroup.of i
    erw [D.map_comp, D.map_comp]
    erw [hA (left i), hB (cross i), hA (right i)]
    change (1 : FreeGroup ι) * (word (rv (R i)) * (word (rv (L i)))⁻¹) * 1 = _
    rw [wR, wL]
    simp
  -- Uniqueness in van Kampen checks the other composite on all loops, not just generators.
  let P := basedFunctor r.val F
  let Q := D ⋙ φ.toFunctor
  have h2U : FundamentalGroupoid.map (inclusionSub U) ⋙ Q =
    FundamentalGroupoid.map (inclusionSub U) ⋙ P := by
    apply sfun_ext
    intro u v f
    change φ (D.map (inc f)) = End.of (F u.as.val ≫ inc f ≫ inv (F v.as.val))
    rw [hA, map_one, ← Category.assoc, hFU (u := u.as) (v := v.as)]
    apply End.ext
    simp
  have h2V : FundamentalGroupoid.map (inclusionSub V) ⋙ Q =
    FundamentalGroupoid.map (inclusionSub V) ⋙ P := by
    apply sfun_ext
    intro u v f
    change φ (D.map (inc f)) = End.of (F u.as.val ≫ inc f ≫ inv (F v.as.val))
    rw [hB]
    exact (hFV (u := u.as) (v := v.as) f).symm
  have hc' : FundamentalGroupoid.map (inclusionInterLeft U V) ⋙
    (FundamentalGroupoid.map (inclusionSub U) ⋙ P) =
      FundamentalGroupoid.map (inclusionInterRight U V) ⋙
        (FundamentalGroupoid.map (inclusionSub V) ⋙ P) := by
    rw [← Functor.assoc, ← Functor.assoc,
      ← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
    rfl
  have hPQ :=
    (seifert_vanKampen_fundamentalGroupoid_universalProperty hU hV hc _ _ hc').2.unique
    (y₁ := Q) (y₂ := P) ⟨h2U, h2V⟩ ⟨rfl, rfl⟩
  have hright (γ : FundamentalGroup X r.val) : φ (ψ γ) = γ := by
    have h := val_eq hPQ γ.asHom
    change φ (ψ γ) = End.of (F r.val ≫ γ.asHom ≫ inv (F r.val)) at h
    simpa [F0] using h
  have hinj : LeftInverse ψ φ := fun z ↦ DFunLike.congr_fun hleft z
  exact ⟨MulEquiv.ofBijective φ ⟨hinj.injective, fun γ ↦ ⟨ψ γ, hright γ⟩⟩,
    fun i ↦ FreeGroup.lift_apply_of⟩

private abbrev inArr {S : Type*} [TopologicalSpace S] {a b : S} (p : Path a b) : Arr a b := .mk p

set_option backward.isDefEq.respectTransparency false in
private theorem free_of_two_sided_intersection {ι : Type*} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) [SimplyConnectedSpace U] (r : U)
    (idx : V → ι) (side : (U ∩ V : Set X) → Bool) (L R : ι → (U ∩ V : Set X))
    (idxL : ∀ i, idx (rv (L i)) = i) (idxR : ∀ i, idx (rv (R i)) = i)
    (sideL : ∀ i, side (L i) = false) (sideR : ∀ i, side (R i) = true)
    (hidx : ∀ a b : V, Joined a b ↔ idx a = idx b)
    (hthin : ∀ a b : V, Subsingleton (Arr a b))
    (hsides : ∀ a b : (U ∩ V : Set X), Joined a b ↔ idx (rv a) = idx (rv b) ∧ side a = side b)
    (left : ∀ i, Arr r (lu (L i))) (cross : ∀ i, Arr (rv (L i)) (rv (R i)))
    (right : ∀ i, Arr (lu (R i)) r) :
    ∃ E : FreeGroup ι ≃* FundamentalGroup X r.val, ∀ i,
      E (FreeGroup.of i) = End.of
        (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫ inc (S := U) (right i)) := by
  classical
  let a (y : U) : Arr r y := inArr (PathConnectedSpace.somePath ..)
  have uniq {s t : U} (f g : Arr s t) : f = g := Subsingleton.elim (α :=
    Path.Homotopic.Quotient s t) ..
  let A (y : U) : Arr r.val y.val := inc (a y)
  have A_map {y z : U} (p : Arr y z) : A y ≫ inc p = A z := by
    change inc (a y) ≫ inc p = inc (a z)
    rw [← CategoryTheory.Functor.map_comp, uniq (a y ≫ p) (a z)]
  let step (j : ι) (y : V) (h : idx y = j) : Arr (rv (L j)) y :=
    inArr (((hidx ..).mpr ((idxL j).trans h.symm)).somePath)
  let B (y : V) : Arr r.val y.val := A (lu (L (idx y))) ≫ inc (S := V) (step (idx y) y rfl)
  have B_desc {j : ι} (y : V) (h : idx y = j) (d : Arr (rv (L j)) y) :
      B y = A (lu (L j)) ≫ inc (S := V) d := by
    subst j
    rw [show d = step (idx y) y rfl from (hthin ..).elim ..]
  have B_map {y z : V} (p : Arr y z) : B y ≫ inc p = B z := by
    obtain ⟨pp, hp⟩ := Path.Homotopic.Quotient.mk_surjective p
    have k : idx y = idx z := (hidx ..).mp ⟨pp⟩
    rw [B_desc z k.symm (step (idx y) y rfl ≫ p)]
    dsimp only [B]
    rw [Category.assoc, inc_comp]
  let loop (i : ι) : FundamentalGroup X r.val :=
    .of (inc (S := U) (left i) ≫ inc (S := V) (cross i) ≫ inc (S := U) (right i))
  let φ := FreeGroup.lift loop
  -- Compare the route in the core with the route via the left-hand end of the band.
  let diff (w : (U ∩ V : Set X)) : FundamentalGroup X r.val := .of (B (rv w) ≫ inv (A (lu w)))
  have diff_path {w z : (U ∩ V : Set X)} (h : Joined w z) : diff w = diff z := by
    let q := inArr h.somePath
    let pu := (FundamentalGroupoid.map (inclusionInterLeft U V)).map q
    let pv := (FundamentalGroupoid.map (inclusionInterRight U V)).map q
    have pq : inc (S := V) pv = inc (S := U) pu := by
      change (q.map (inclusionInterRight U V)).map (inclusionSub V) =
        (q.map (inclusionInterLeft U V)).map (inclusionSub U)
      rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
      rfl
    apply End.ext
    change B (rv w) ≫ inv (A (lu w)) = B (rv z) ≫ inv (A (lu z))
    have hv : B (rv w) ≫ inc (S := V) pv = B (rv z) := B_map pv
    have hu : A (lu w) ≫ inc (S := U) pu = A (lu z) := A_map pu
    have hv' : B (rv w) ≫ inc (S := U) pu = B (rv z) := pq ▸ hv
    calc
      _ = (B (rv w) ≫ inc (S := U) pu) ≫ inv (A (lu w) ≫ inc (S := U) pu) := by simp
      _ = _ := congrArg₂ (fun (f g : Arr r.val z.val) ↦ f ≫ inv g) hv' hu
  have diffL (i) : diff (L i) = 1 := by
    apply End.ext
    change B _ ≫ inv _ = 𝟙 _
    rw [B_desc _ (idxL i) (𝟙 _), inc_id]
    simp
  have diffR (i) : diff (R i) = loop i := by
    apply End.ext
    change B _ ≫ inv _ = _
    rw [B_desc _ (idxR i) (cross i)]
    change (inc (S := U) (a (lu (L i))) ≫ inc (S := V) (cross i)) ≫
      inv (inc (S := U) (a (lu (R i)))) = _
    rw [uniq (a _) (left i), ← inc_inv, uniq (inv (a _)) (right i), Category.assoc]
  let F (x : X) : Arr r.val x := if h : x ∈ U then A ⟨x, h⟩ else
    B ⟨x, (hc ▸ mem_univ x : x ∈ U ∪ V).resolve_left h⟩
  have FU (y : U) : F y.val = A y := dite_eq_left y.2
  let word (y : V) : FreeGroup ι := if hu : y.val ∈ U then
    if side ⟨y.val, hu, y.2⟩ then FreeGroup.of (idx y) else 1 else 1
  have wordW (w : (U ∩ V : Set X)) : word (rv w) =
    if side w then FreeGroup.of (idx (rv w)) else 1 :=
    dite_eq_left w.2.1
  have corr (y : V) : (End.of (B y ≫ inv (F y.val)) : FundamentalGroup X r.val) = φ (word y) := by
    by_cases h : y.val ∈ U
    · let w : (U ∩ V : Set X) := ⟨y.val, h, y.2⟩
      change End.of (B (rv w) ≫ inv (F (lu w).val)) = φ (word (rv w))
      rw [FU, wordW]
      change diff w = _
      cases hh : side w with
      | false =>
        have hx : Joined w (L (idx y)) := (hsides ..).mpr ⟨(idxL _).symm, hh.trans (sideL _).symm⟩
        rw [diff_path hx, diffL]
        simp
      | true =>
        have hx : Joined w (R (idx y)) := (hsides ..).mpr ⟨(idxR _).symm, hh.trans (sideR _).symm⟩
        rw [diff_path hx, diffR]
        simp [φ, w]
    · simp only [F, word, dite_eq_right h, map_one]
      apply End.ext
      simp
  apply free_of_frame_formulas hU hV hc r F ?_ word ?_ L R left cross right ?_ ?_ ?_ ?_
  · rw [FU]
    change inc (a r) = 𝟙 _
    rw [uniq (a r) (𝟙 _), inc_id]
  · intro w z p
    obtain ⟨q, _⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨hi, hs⟩ := (hsides w z).mp ⟨q⟩
    rw [wordW, wordW, hi, hs]
  · intro i
    rw [wordW, sideL]
    rfl
  · intro i
    rw [wordW, sideR, idxR]
    rfl
  · intro u v p
    rw [FU, FU, A_map p]
  · intro _ u v p
    change _ = φ (word v * (word u)⁻¹)
    rw [map_mul, map_inv, ← corr, ← corr]
    apply End.ext
    change F u.val ≫ inc p ≫ inv (F v.val) =
      Groupoid.inv (B u ≫ inv (F u.val)) ≫ B v ≫ inv (F v.val)
    rw [Groupoid.inv_eq_inv]
    rw [← B_map p]
    simp

end Topology.CWComplex.GraphBasis.TwoChart

end

open Set Function Topology unitInterval
noncomputable section

namespace Topology.CWComplex.GraphBasis.Attachment

private abbrev J := (Ioo (0 : ℝ) 1)

private def time (s : J) : I := ⟨s.val, s.2.1.le, s.2.2.le⟩

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
variable {A ι : Type*} [TopologicalSpace A]

private inductive Point (A ι : Type*)
  | core (a : A)
  | edge (i : ι) (s : J)

private abbrev Raw (A ι : Type*) := A ⊕ (Σ _ : ι, I)

private def param (l r : ι → A) (i : ι) (s : I) : Point A ι :=
  if h : (0 : ℝ) < s.val ∧ s.val < 1 then .edge i ⟨s.val, h⟩
    else if s.val = 0 then .core (l i) else .core (r i)

private def rawMap (l r : ι → A) : Raw A ι → Point A ι :=
    Sum.elim Point.core (fun e ↦ param l r e.1 e.2)
-- This type tag records the attaching maps, which determine the topology.

private def Attach (_l _r : ι → A) := Point A ι

private instance (l r : ι → A) : TopologicalSpace (Attach l r) :=
    .coinduced (rawMap l r) inferInstance

private abbrev quotient (l r : ι → A) : Raw A ι → Attach l r := rawMap l r

private abbrev base (l r : ι → A) : A → Attach l r := Point.core

private abbrev cellPt (l r : ι → A) (i : ι) (s : I) : Attach l r := param l r i s
variable (l r : ι → A)

omit [TopologicalSpace A] in
private lemma cellPt_zero (i) : cellPt l r i 0 = base l r (l i) := by
  simp [cellPt, param, base]
  rfl

omit [TopologicalSpace A] in
private lemma cellPt_one (i) : cellPt l r i 1 = base l r (r i) := by
  simp [cellPt, param, base]
  rfl

omit [TopologicalSpace A] in
private lemma cellPt_inside (i) (s : J) : cellPt l r i (time s) = Point.edge i s := by
  change param l r i (time s) = _
  unfold param
  rw [dite_eq_left (show 0 < (time s).val ∧ (time s).val < 1 from s.2)]
  rfl

private lemma quotientMap : IsQuotientMap (quotient l r) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro x
  cases x with
  | core a => exact ⟨.inl a, rfl⟩
  | edge i s => exact ⟨.inr ⟨i, time s⟩, cellPt_inside l r i s⟩

private def edgeMap (i : ι) : C(I, Attach l r) :=
  ⟨cellPt l r i, (quotientMap l r).continuous.comp
    (continuous_inr.comp (continuous_sigmaMk (i := i)))⟩

private def baseMap : C(A, Attach l r) :=
    ⟨base l r, (quotientMap l r).continuous.comp continuous_inl⟩

private def U : Set (Attach l r) :=
    {x | match x with | .core _ => True | .edge _ s => s.val ≠ 1 / 2}

private def V : Set (Attach l r) := {x | match x with | .core _ => False | .edge _ _ => True}

omit [TopologicalSpace A] in
private lemma edgeU (i) (s : I) : cellPt l r i s ∈ U l r ↔ s.val ≠ 1 / 2 := by
  unfold cellPt param; split <;> rename_i h
  · rfl
  · have : s.val ≠ 1 / 2 := by
      intro he
      apply h
      rw [he]
      norm_num
    split <;> exact ⟨fun _ ↦ this, fun _ ↦ trivial⟩

omit [TopologicalSpace A] in
private lemma edgeV (i) (s : I) : cellPt l r i s ∈ V l r ↔ (0 : ℝ) < s.val ∧ s.val < 1 := by
  unfold cellPt param; split <;> rename_i h
  · exact ⟨fun _ ↦ h, fun _ ↦ trivial⟩
  · split <;> exact ⟨False.elim, fun hh ↦ (h hh).elim⟩

private lemma openU : IsOpen (U l r) := by
  apply (quotientMap l r).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_univ
  · rw [isOpen_sigma_iff]
    intro i
    change IsOpen ((cellPt l r i) ⁻¹' U l r)
    simpa only [preimage, edgeU, mem_ofPred_eq] using
      (isOpen_ne (x := (1 / 2 : ℝ))).preimage (continuous_subtype_val (p := fun t : ℝ ↦ t ∈ I))

private lemma openV : IsOpen (V l r) := by
  apply (quotientMap l r).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_empty
  · rw [isOpen_sigma_iff]
    intro i
    change IsOpen ((cellPt l r i) ⁻¹' V l r)
    simpa only [preimage, edgeV, mem_Ioo] using
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_subtype_val (p := (· ∈ I)))

omit [TopologicalSpace A] in
private lemma cover : U l r ∪ V l r = univ := by
  apply eq_univ_of_forall
  intro x
  cases x with
  | core a => exact .inl trivial
  | edge i s => exact .inr trivial

private def rawCore (S : Set (Attach l r)) (x : (base l r) ⁻¹' S) : S := ⟨base l r x, x.2⟩

private def rawEdge (S : Set (Attach l r)) (i : ι) (s : (cellPt l r i) ⁻¹' S) : S :=
    ⟨cellPt l r i s.val, s.2⟩

private theorem chart_cont {Y : Type*} [TopologicalSpace Y] {S : Set (Attach l r)}
    (hS : IsOpen S) (f : S → Y)
    (hA : Continuous (f ∘ rawCore l r S)) (hI : ∀ i, Continuous (f ∘ rawEdge l r S i)) :
      Continuous f := by
  apply continuous_def.mpr
  intro O hO
  apply hS.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  apply (quotientMap l r).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · have ho := (hS.preimage (baseMap l r).continuous).isOpenMap_subtype_val _ (hO.preimage hA)
    convert ho using 1
    ext a
    constructor
    · rintro ⟨y, hy, hh⟩
      change y.val = base l r a at hh
      let z : (base l r) ⁻¹' S := ⟨a, show base l r a ∈ S from hh ▸ y.2⟩
      refine ⟨z, ?_, rfl⟩
      change f (rawCore l r S z) ∈ O
      rwa [show rawCore l r S z = y from Subtype.ext hh.symm]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rawCore l r S y, hy, rfl⟩
  · rw [isOpen_sigma_iff]
    intro i
    have ho := (hS.preimage (edgeMap l r i).continuous).isOpenMap_subtype_val _ (hO.preimage (hI i))
    convert ho using 1
    ext t
    constructor
    · rintro ⟨y, hy, hh⟩
      change y.val = cellPt l r i t at hh
      let z : (cellPt l r i) ⁻¹' S := ⟨t, show cellPt l r i t ∈ S from hh ▸ y.2⟩
      refine ⟨z, ?_, rfl⟩
      change f (rawEdge l r S i z) ∈ O
      rwa [show rawEdge l r S i z = y from Subtype.ext hh.symm]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rawEdge l r S i y, hy, rfl⟩

private abbrev cut := ({t : I | t.val ≠ 1 / 2} : Set I)

private def uBase (a : A) : U l r := ⟨base l r a, trivial⟩

private def uEdge (i : ι) (s : cut) : U l r := ⟨cellPt l r i s.val, (edgeU ..).mpr s.2⟩

omit [TopologicalSpace A] in
private lemma uEdge_zero (i) : uEdge l r i ⟨0, by norm_num⟩ = uBase l r (l i) :=
    Subtype.ext (cellPt_zero ..)

omit [TopologicalSpace A] in
private lemma uEdge_one (i) : uEdge l r i ⟨1, by norm_num⟩ = uBase l r (r i) :=
    Subtype.ext (cellPt_one ..)

private lemma uBase_cont : Continuous (uBase l r) := (baseMap l r).continuous.subtype_mk _

private lemma uEdge_cont (i) : Continuous (uEdge l r i) :=
    ((edgeMap l r i).continuous.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace A] in
private lemma uPresent (x : U l r) : (∃ a, x = uBase l r a) ∨ ∃ i s, x = uEdge l r i s := by
  rcases x with ⟨a | ⟨i, s⟩, hx⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨i, ⟨time s, hx⟩, Subtype.ext (cellPt_inside l r i s).symm⟩
-- Compatible maps on the core and the two collars descend to the punctured attachment.

private lemma uLift {Y : Type*} [TopologicalSpace Y] (a : C(A, Y)) (b : ∀ _ : ι, C(cut, Y))
    (h0 : ∀ i, b i ⟨0, by norm_num⟩ = a (l i)) (h1 : ∀ i, b i ⟨1, by norm_num⟩ = a (r i)) :
    ∃ f : C(U l r, Y), (∀ v, f (uBase l r v) = a v) ∧ (∀ i s, f (uEdge l r i s) = b i s) := by
  let f : U l r → Y := fun x ↦ match x with
    | ⟨.core v, _⟩ => a v
    | ⟨.edge i t, ht⟩ => b i ⟨time t, ht⟩
  have hv (v) : f (uBase l r v) = a v := rfl
  have he (i) (s : cut) : f (uEdge l r i s) = b i s := by
    by_cases h : s.val = 0
    · obtain ⟨t, ht⟩ := s
      change t = 0 at h
      subst t
      rw [uEdge_zero, hv, h0]
    by_cases h' : s.val = 1
    · obtain ⟨t, ht⟩ := s
      change t = 1 at h'
      subst t
      rw [uEdge_one, hv, h1]
    have hm : 0 < s.val.val ∧ s.val.val < 1 :=
      ⟨lt_of_le_of_ne s.val.2.1 (fun h₀ ↦ h (Subtype.ext h₀.symm)),
      lt_of_le_of_ne s.val.2.2 (fun h₁ ↦ h' (Subtype.ext h₁))⟩
    have hs : uEdge l r i s = ⟨Point.edge i ⟨s.val.val, hm⟩, s.2⟩ :=
      Subtype.ext (cellPt_inside l r i ⟨_, hm⟩)
    rw [hs]
    rfl
  refine ⟨⟨f, chart_cont l r (openU l r) f ?_ ?_⟩, hv, he⟩
  · exact a.continuous.comp continuous_subtype_val
  · intro i
    let g : ((cellPt l r i) ⁻¹' U l r) → cut := fun x ↦ ⟨x.val, (edgeU ..).mp x.2⟩
    apply ((b i).continuous.comp (continuous_subtype_val.subtype_mk (fun x ↦ (g x).2))).congr
    exact fun x ↦ (he i (g x)).symm

private def slide (s : cut) (t : I) : cut := by
  let x := s.val
  by_cases h : x.val ≤ 1 / 2
  · refine ⟨x * (σ t), ne_of_lt ?_⟩
    change x.val * (σ t).val < 1 / 2
    exact (mul_le_of_le_one_right x.2.1 (σ t).2.2).trans_lt (h.lt_of_ne s.2)
  · refine ⟨σ ((σ x) * (σ t)), ne_of_gt ?_⟩
    change 1 / 2 < 1 - (σ x).val * (σ t).val
    have h' := mul_le_of_le_one_right (σ x).2.1 (σ t).2.2
    have hh : (1 / 2 : ℝ) < x.val := lt_of_not_ge h
    change (σ x).val * (σ t).val ≤ (σ x).val at h'
    linarith only [h', hh, unitInterval.coe_symm_eq x]

private lemma slide_val (s : cut) (t : I) :
    (slide s t).val = if s.val.val ≤ 1 / 2 then s.val * σ t
    else σ ((σ s.val) * (σ t)) := by
  dsimp only [slide]; split <;> simp_all

private lemma slide_cont : Continuous (fun st : cut × I ↦ slide st.1 st.2) := by
  refine (show Continuous (fun st : cut × I ↦ (slide st.1 st.2).val) from ?_).subtype_mk _
  simp only [slide_val]
  apply Continuous.if_le
  · apply Continuous.subtype_mk
    change Continuous (fun st : cut × I ↦ st.1.val.val * (1 - st.2.val))
    fun_prop
  · apply Continuous.subtype_mk
    change Continuous (fun st : cut × I ↦ 1 - (1 - st.1.val.val) * (1 - st.2.val))
    fun_prop
  · fun_prop
  · exact continuous_const
  · exact fun st h ↦ (st.1.2 h).elim

private lemma slide_start (s : cut) : slide s 0 = s := by
  apply Subtype.ext; dsimp only [slide]; split <;> simp

private lemma slide_finish (s : cut) : (slide s 1).val = if s.val.val ≤ 1 / 2 then 0 else 1 := by
  dsimp only [slide]; split <;> simp_all

private lemma slide_at0 (t : I) : slide ⟨0, by norm_num⟩ t = ⟨0, by norm_num⟩ := by
  apply Subtype.ext
  simp [slide]

private lemma slide_at1 (t : I) : slide ⟨1, by norm_num⟩ t = ⟨1, by norm_num⟩ := by
  apply Subtype.ext
  norm_num [slide]

private lemma simplyU [SimplyConnectedSpace A] : SimplyConnectedSpace (U l r) := by
  let b (i : ι) : C(cut, A) := ⟨fun s ↦ if s.val.val ≤ 1 / 2 then l i else r i,
    Continuous.if_le continuous_const continuous_const (by fun_prop) continuous_const
      (fun s h ↦ (s.2 h).elim)⟩
  obtain ⟨ret, hretA, hretI⟩ := uLift l r (ContinuousMap.id A) b (fun i ↦ by simp [b])
    (fun i ↦ by norm_num [b])
  let inc : C(A, U l r) := ⟨_, uBase_cont l r⟩
  let a : C(A, C(I, U l r)) := ContinuousMap.curry
    ⟨fun s ↦ uBase l r s.1, (uBase_cont l r).comp continuous_fst⟩
  let e (i : ι) : C(cut, C(I, U l r)) := ContinuousMap.curry
    ⟨fun s ↦ uEdge l r i (slide s.1 s.2), (uEdge_cont l r i).comp slide_cont⟩
  obtain ⟨motion, ma, me⟩ := uLift l r a e (fun i ↦ by
    apply ContinuousMap.ext
    intro t
    change uEdge l r i (slide _ t) = _
    rw [slide_at0, uEdge_zero]
    rfl) (fun i ↦ by
    apply ContinuousMap.ext
    intro t
    change uEdge l r i (slide _ t) = _
    rw [slide_at1, uEdge_one]
    rfl)
  have H : (ContinuousMap.id (U l r)).Homotopic (inc.comp ret) := by
    refine ⟨⟨⟨fun z ↦ motion z.2 z.1, by fun_prop⟩, ?_, ?_⟩⟩
    · intro x
      rcases uPresent l r x with ⟨v, rfl⟩ | ⟨i, s, rfl⟩
      · change motion _ 0 = _
        rw [ma]
        rfl
      · change motion _ 0 = _
        rw [me]
        change uEdge l r i (slide s 0) = _
        rw [slide_start]
        rfl
    · intro x
      rcases uPresent l r x with ⟨v, rfl⟩ | ⟨i, s, rfl⟩
      · change motion _ 1 = inc (ret _)
        rw [ma, hretA]
        rfl
      · change motion _ 1 = inc (ret _)
        rw [me, hretI]
        change uEdge l r i (slide s 1) = uBase l r (if s.val.val ≤ 1 / 2 then l i else r i)
        apply Subtype.ext
        change cellPt l r i (slide s 1).val = _
        rw [slide_finish]; split <;> first | exact cellPt_zero .. | exact cellPt_one ..
  let eq : ContinuousMap.HomotopyEquiv (U l r) A := ⟨ret, inc, H.symm, by
    have hh : ret.comp inc = ContinuousMap.id A := ContinuousMap.ext hretA
    rw [hh]⟩
  exact eq.simplyConnectedSpace

private def index (v : V l r) : ι := match v with | ⟨.core _, h⟩ => h.elim | ⟨.edge i _, _⟩ => i

private def coord (v : V l r) : J := match v with | ⟨.core _, h⟩ => h.elim | ⟨.edge _ s, _⟩ => s

private def vPt (i : ι) (s : J) : V l r := ⟨Point.edge i s, trivial⟩

private lemma vPt_cont (i : ι) : Continuous (vPt l r i) := by
  apply Continuous.subtype_mk
  apply ((edgeMap l r i).continuous.comp
    (continuous_subtype_val.subtype_mk (fun s : J ↦ (time s).2))).congr
  exact fun s ↦ cellPt_inside l r i s

omit [TopologicalSpace A] in
private lemma v_desc (v : V l r) : vPt l r (index l r v) (coord l r v) = v := by
  rcases v with ⟨a | ⟨i, s⟩, h⟩
  · exact h.elim
  · rfl

private lemma v_cont {Y : Type*} [TopologicalSpace Y] (f : V l r → Y)
    (h : ∀ i, Continuous (f ∘ vPt l r i)) : Continuous f := by
  apply chart_cont l r (openV l r)
  · have : IsEmpty ((base l r) ⁻¹' V l r) := ⟨fun v ↦ v.2⟩
    exact continuous_of_const (fun a b ↦ isEmptyElim a)
  · intro i
    let g (s : (cellPt l r i) ⁻¹' V l r) : J := ⟨s.val.val, (edgeV ..).mp s.2⟩
    have hg : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((h i).comp hg).congr
    intro s
    apply congrArg f
    apply Subtype.ext
    exact (cellPt_inside l r i (g s)).symm

private lemma coord_cont : Continuous (coord l r) := v_cont l r _ (fun _ ↦ continuous_id)

private lemma index_const {a b : V l r} (p : Path a b) (t : I) : index l r (p t) = index l r a := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have h : Continuous (index l r) := v_cont l r _ (fun _ ↦ continuous_const)
  have hh :=
    (isPreconnected_range (h.comp p.continuous)).subsingleton (mem_range_self t) (mem_range_self 0)
  simpa using hh

private lemma joinedV (a b : V l r) : Joined a b ↔ index l r a = index l r b := by
  have : ContractibleSpace J :=
    (convex_Ioo (𝕜 := ℝ) 0 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  constructor
  · rintro ⟨p⟩
    simpa using (index_const l r p 1).symm
  · intro h
    have hh :=
      (PathConnectedSpace.joined (coord l r a) (coord l r b)).map (vPt_cont l r (index l r a))
    rwa [v_desc, h, v_desc] at hh

private lemma thinV (a b : V l r) : Subsingleton (Path.Homotopic.Quotient a b) := by
  have : ContractibleSpace J :=
    (convex_Ioo (𝕜 := ℝ) 0 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  constructor
  rintro ⟨p⟩ ⟨q⟩
  let i := index l r a
  let c : C(V l r, J) := ⟨_, coord_cont l r⟩
  let e : C(J, V l r) := ⟨_, vPt_cont l r i⟩
  have h (z : Path a b) (t : I) : e (c (z t)) = z t := by
    change vPt l r (index l r a) (coord l r (z t)) = _
    rw [← index_const l r z t, v_desc]
  have ha : a = e (c a) := (v_desc l r a).symm
  have hb : b = e (c b) := by simpa using (h p 1).symm
  have he (z : Path a b) : (((z.map c.continuous).map e.continuous).cast ha hb) = z :=
    Path.ext (funext (h z))
  have hh := (SimplyConnectedSpace.paths_homotopic (p.map c.continuous) (q.map c.continuous)).map e
  apply Path.Homotopic.Quotient.eq.mpr
  rw [← he p, ← he q]
  exact hh.pathCast ha hb

private abbrev W := (U l r ∩ V l r : Set (Attach l r))

private abbrev wr (w : W l r) : V l r := ⟨w.val, w.2.2⟩

private def side (w : W l r) : Bool := decide (1 / 2 < (coord l r (wr l r w)).val)

omit [TopologicalSpace A] in
private lemma not_half (w : W l r) : (coord l r (wr l r w)).val ≠ 1 / 2 := by
  rcases w with ⟨a | ⟨i, s⟩, h⟩
  · exact h.2.elim
  · exact h.1

private lemma w_joined (a b : W l r) : Joined a b ↔
    index l r (wr l r a) = index l r (wr l r b) ∧ side l r a = side l r b := by
  let z (w : W l r) := (coord l r (wr l r w)).val
  have hz : Continuous z := continuous_subtype_val.comp
    ((coord_cont l r).comp (continuous_subtype_val.subtype_mk (fun x : W l r ↦ x.2.2)))
  constructor
  · rintro ⟨p⟩
    have hside : Continuous (side l r) := by
      change Continuous (fun w : W l r ↦ decide (1 / 2 < z w))
      rw [continuous_bool_rng true]
      have hh : (fun w : W l r ↦ decide (1 / 2 < z w)) ⁻¹' {true} = {w | 1 / 2 < z w} := by
        ext
        simp
      rw [hh]
      refine ⟨?_, isOpen_lt continuous_const hz⟩
      convert isClosed_le (f := fun _ : W l r ↦ (1 / 2 : ℝ)) (g := z) continuous_const hz using 1
      ext w
      change ((1 / 2 : ℝ) < z w) ↔ (1 / 2 ≤ z w)
      exact ⟨le_of_lt, fun h ↦ h.lt_of_ne (not_half l r w).symm⟩
    have hconst := (isPreconnected_range (hside.comp p.continuous)).subsingleton
      (mem_range_self 0) (mem_range_self 1)
    exact ⟨(joinedV ..).mp (Joined.map ⟨p⟩
      (continuous_subtype_val.subtype_mk (fun w : W l r ↦ w.2.2))),
      by simpa using hconst⟩
  · rintro ⟨hi, hs⟩
    let lo := decide (1 / 2 < z a)
    let S : Set ℝ := if lo then Ioo (1 / 2) 1 else Ioo 0 (1 / 2)
    have inside (w : W l r) (hw : side l r w = side l r a) : z w ∈ S := by
      have h0 := (coord l r (wr l r w)).2.1
      have h1 := (coord l r (wr l r w)).2.2
      change 0 < z w at h0
      change z w < 1 at h1
      dsimp only [S, lo]
      change decide (1 / 2 < z w) = decide (1 / 2 < z a) at hw
      by_cases hh : 1 / 2 < z a
      · simp only [hh, decide_true, ite_true] at hw ⊢
        exact ⟨of_decide_eq_true hw, h1⟩
      · simp only [hh, decide_false, Bool.false_eq_true, ite_false] at hw ⊢
        exact ⟨h0, (le_of_not_gt (of_decide_eq_false hw)).lt_of_ne (not_half l r w)⟩
    have ht (s : S) : 0 < s.val ∧ s.val < 1 ∧ s.val ≠ 1 / 2 := by
      have hh := s.2
      dsimp only [S] at hh
      split at hh <;> obtain ⟨h₁, h₂⟩ := hh <;> constructor <;>
        first | linarith | exact ⟨by linarith, by linarith⟩
    let g (s : S) : W l r :=
      ⟨Point.edge (index l r (wr l r a)) ⟨s.val, (ht s).1, (ht s).2.1⟩, (ht s).2.2, trivial⟩
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp
        ((vPt_cont l r _).comp (continuous_subtype_val.subtype_mk _))
    have : ContractibleSpace S := by
      apply Convex.contractibleSpace _ ⟨_, inside a rfl⟩
      dsimp only [S]
      split <;> apply convex_Ioo
    have p := (PathConnectedSpace.joined (⟨_, inside a rfl⟩ : S) ⟨_, inside b hs.symm⟩).map hg
    convert p using 1
    · exact Subtype.ext (congrArg (fun v : V l r ↦ v.val) (v_desc l r (wr l r a)).symm)
    · apply Subtype.ext
      change b.val = Point.edge (index l r (wr l r a)) _
      rw [hi]
      exact congrArg (fun v : V l r ↦ v.val) (v_desc l r (wr l r b)).symm

open CategoryTheory FundamentalGroupoid Topology.CWComplex.GraphBasis.TwoChart

private def cellPath (i : ι) : Path (base l r (l i)) (base l r (r i)) :=
    ⟨edgeMap l r i, cellPt_zero .., cellPt_one ..⟩

private abbrev tL : I := ⟨1 / 4, by norm_num, by norm_num⟩

private abbrev tR : I := ⟨3 / 4, by norm_num, by norm_num⟩

private def mark (i : ι) (s : J) (hs : s.val ≠ 1 / 2) : W l r := ⟨Point.edge i s, hs, trivial⟩

private def leftMark (i : ι) := mark l r i ⟨1 / 4, by norm_num, by norm_num⟩ (by norm_num)

private def rightMark (i : ι) := mark l r i ⟨3 / 4, by norm_num, by norm_num⟩ (by norm_num)

private def seg {X : Type*} {S : Set X} [TopologicalSpace X] {p q : S} (c : Path p.val q.val)
    (hc : ∀ t, c t ∈ S) : Path p q :=
  ⟨⟨fun t ↦ ⟨c t, hc t⟩, c.continuous.subtype_mk _⟩, Subtype.ext c.source, Subtype.ext c.target⟩

private lemma inc_seg {X : Type*} [TopologicalSpace X] {S : Set X} {p q : S} (c : Path p.val q.val)
    (hc : ∀ t, c t ∈ S) :
    inc (S := S) (inArr (seg c hc)) = inArr c := by
  change (Path.Homotopic.Quotient.mk _).map _ = _
  rw [← Path.Homotopic.Quotient.mk_map]
  rfl

private lemma free_on_attached_intervals [SimplyConnectedSpace A] (root : A)
    (pre : ∀ i, Path root (l i)) (post : ∀ i, Path (r i) root) :
    ∃ e : FreeGroup ι ≃* FundamentalGroup (Attach l r) (base l r root), ∀ i,
      e (FreeGroup.of i) = FundamentalGroup.fromPath
        (.mk (((pre i).map (baseMap l r).continuous).trans
        ((cellPath l r i).trans ((post i).map (baseMap l r).continuous)))) := by
  let U' := U l r
  let V' := V l r
  have := simplyU l r
  let u : C(A, U') := ⟨_, uBase_cont l r⟩
  let L := leftMark l r
  let R := rightMark l r
  let c := cellPath l r
  have atL i : (L i).val = c i tL := (cellPt_inside l r i ⟨1 / 4, by norm_num, by norm_num⟩).symm
  have atR i : (R i).val = c i tR := (cellPt_inside l r i ⟨3 / 4, by norm_num, by norm_num⟩).symm
  let ca i := ((c i).subpath 0 tL).cast (c i).source.symm (atL i)
  let cb i := ((c i).subpath tL tR).cast (atL i) (atR i)
  let cc i := ((c i).subpath tR 1).cast (atR i) (c i).target.symm
  have aU i (t : I) : ca i t ∈ U' := by
    apply (edgeU l r i (Icc.convexComb 0 tL t)).mpr
    have h := Icc.convexComb_le (show (0 : I) ≤ tL by norm_num [tL]) t
    exact ne_of_lt (lt_of_le_of_lt h (show tL < half by norm_num [tL, half, Subtype.mk_lt_mk]))
  have bV i (t : I) : cb i t ∈ V' := by
    apply (edgeV l r i (Icc.convexComb tL tR t)).mpr
    have h : tL ≤ tR := by norm_num [tL, tR, Subtype.mk_le_mk]
    exact ⟨lt_of_lt_of_le (show (0 : ℝ) < tL.val by norm_num [tL]) (Icc.le_convexComb h t),
      lt_of_le_of_lt (Icc.convexComb_le h t) (show tR.val < 1 by norm_num [tR])⟩
  have cU i (t : I) : cc i t ∈ U' := by
    apply (edgeU l r i (Icc.convexComb tR 1 t)).mpr
    exact ne_of_gt (lt_of_lt_of_le (show half < tR by norm_num [half, tR, Subtype.mk_lt_mk])
      (Icc.le_convexComb (show tR ≤ (1 : I) from le_top) t))
  let a i : Arr (u root) (lu (L i)) :=
    inArr ((pre i).map u.continuous) ≫
    inArr (seg (p := u (l i)) (q := lu (L i)) (ca i) (aU i))
  let b i : Arr (rv (L i)) (rv (R i)) := inArr (seg (cb i) (bV i))
  let d i : Arr (lu (R i)) (u root) :=
    inArr (seg (p := lu (R i)) (q := u (r i)) (cc i) (cU i)) ≫
    inArr ((post i).map u.continuous)
  obtain ⟨e, he⟩ := free_of_two_sided_intersection (openU l r) (openV l r) (cover l r)
    (u root) (index l r) (side l r) L R
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by change decide ((1 / 2 : ℝ) < 1 / 4) = false; norm_num)
    (fun _ ↦ by change decide ((1 / 2 : ℝ) < 3 / 4) = true; norm_num)
    (joinedV l r) (thinV l r) (w_joined l r) a b d
  refine ⟨e, fun i ↦ (he i).trans ?_⟩
  have pieces : ((ca i).trans ((cb i).trans (cc i))).Homotopic (c i) := by
    apply Path.Homotopic.Quotient.eq.mp
    dsimp only [ca, cb, cc]
    rw [← Path.cast_trans, ← Path.cast_trans, Path.Homotopic.Quotient.mk_cast]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.mk_subpath_trans_mk_subpath,
      Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]
  apply End.ext
  change inc (S := U') (a i) ≫ inc (S := V') (b i) ≫ inc (S := U') (d i) = _
  dsimp only [a, b, d]
  erw [inc_comp, inc_comp, inc_seg, inc_seg, inc_seg]
  have hcomp {s t : A} (p : Path s t) :
    inc (S := U') (inArr (p.map u.continuous)) = inArr (p.map (baseMap l r).continuous) := by
    rw [show inc (S := U') (inArr (p.map u.continuous)) =
      inArr ((p.map u.continuous).map (inclusionSub U').continuous)
      from (Path.Homotopic.Quotient.mk_map ..).symm]
    rfl
  erw [hcomp, hcomp, Category.assoc]
  change _ = Path.Homotopic.Quotient.mk _
  erw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
  have hh := Path.Homotopic.Quotient.eq.mpr pieces
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hh
  change (inArr _).trans ((inArr (ca i)).trans ((inArr (cb i)).trans
    ((inArr (cc i)).trans (inArr _)))) = _
  rw [← Path.Homotopic.Quotient.trans_assoc (inArr (cb i)),
    ← Path.Homotopic.Quotient.trans_assoc (inArr (ca i)), hh]
  rfl

end Topology.CWComplex.GraphBasis.Attachment

open Topology.CWComplex Metric
namespace Topology.CWComplex.GraphBasis
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C] (T : Subcomplex C)

private abbrev Edges := {e : cell C 1 // e ∉ T.I 1}

private abbrev includeT : C(T, C) := ⟨Set.inclusion T.subset_complex, continuous_inclusion _⟩

private def z (s : I) : Fin 1 → ℝ := fun _ ↦ 2 * s.val - 1

private lemma z_mem (s : I) : z s ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  simp only [mem_closedBall_zero_iff, Pi.norm_def, Finset.univ_unique, Finset.sup_singleton,
    coe_nnNorm, Real.norm_eq_abs, z, abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

private def charMap (e : cell C 1) : C(I, C) where
  toFun s := ⟨RelCWComplex.map 1 e (z s), closedCell_subset_complex _ _ ⟨_, z_mem s, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk ((RelCWComplex.continuousOn 1 e).comp_continuous
    (show Continuous z by unfold z; fun_prop) z_mem) _

omit [T2Space X] in
private lemma char_range (e : cell C 1) :
    range (fun s : I ↦ (charMap e s).val) = closedCell 1 e := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, z_mem s, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have h : |v 0| ≤ 1 := by simpa [mem_closedBall_zero_iff, Pi.norm_def] using hv
    let s : I := ⟨(v 0 + 1) / 2, by obtain ⟨h₁, h₂⟩ := abs_le.mp h; constructor <;> linarith⟩
    refine ⟨s, congrArg (RelCWComplex.map 1 e) ?_⟩
    funext i
    fin_cases i
    dsimp [z, s]
    ring

private lemma z_int (s : Attachment.J) : z (Attachment.time s) ∈ ball (0 : Fin 1 → ℝ) 1 := by
  have h₁ := s.2.1
  have h₂ := s.2.2
  rw [mem_ball_zero_iff]
  simp [z, Attachment.time, Pi.norm_def, abs_lt]
  constructor <;> linarith

private lemma ends_mem (hv : T.I 0 = univ) (e : cell C 1) (s : I) (hs : s = 0 ∨ s = 1) :
    (charMap e s).val ∈ T := by
  obtain ⟨a, b, hab⟩ := exists_cellFrontier_one_eq e
  apply (union_subset (T.closedCell_subset_of_mem (show a ∈ T.I 0 by rw [hv]; trivial))
    (T.closedCell_subset_of_mem (show b ∈ T.I 0 by rw [hv]; trivial)))
  rw [← hab, cellFrontier_one_eq]
  refine ⟨z s, ?_, rfl⟩
  rcases hs with rfl | rfl
  · left
    funext i
    simp [z]
  · right
    funext i
    norm_num [z]

private def start (hv : T.I 0 = univ) (e : Edges T) : T := ⟨_, ends_mem T hv e.val 0 (.inl rfl)⟩

private def stop (hv : T.I 0 = univ) (e : Edges T) : T := ⟨_, ends_mem T hv e.val 1 (.inr rfl)⟩

private abbrev Model (hv : T.I 0 = univ) := Attachment.Attach (start T hv) (stop T hv)

private def glue (hv : T.I 0 = univ) : Model T hv → C
  | .core a => includeT T a
  | .edge i s => charMap i.val (Attachment.time s)

private lemma glue_param (hv : T.I 0 = univ) (e : Edges T) (s : I) :
    glue T hv (Attachment.cellPt (start T hv) (stop T hv) e s) = charMap e.val s := by
  by_cases ha : s = 0
  · subst s
    rw [Attachment.cellPt_zero]
    rfl
  by_cases hb : s = 1
  · subst s
    rw [Attachment.cellPt_one]
    rfl
  have hi : s.val ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.2.1 (fun h ↦ ha (Subtype.ext h.symm)),
    lt_of_le_of_ne s.2.2 (fun h ↦ hb (Subtype.ext h))⟩
  exact congrArg (glue T hv) (Attachment.cellPt_inside _ _ e ⟨s.val, hi⟩)

private lemma glue_inj (hv : T.I 0 = univ) : Injective (glue T hv) := by
  have hi (e : Edges T) (s : Attachment.J) : (charMap e.val (Attachment.time s)).val ∈
    openCell 1 e.val :=
    ⟨_, z_int s, rfl⟩
  have outside (e : Edges T) (s : Attachment.J) : (charMap e.val (Attachment.time s)).val ∉ T :=
    Set.disjoint_left.mp (T.disjoint_openCell_subcomplex_of_notMem e.2) (hi e s)
  rintro (a | ⟨e, s⟩) (b|⟨f, t⟩) h
  · exact congrArg Attachment.Point.core (Subtype.ext (congrArg (fun x : C ↦ x.val) h))
  · exact (outside f t ((congrArg Subtype.val h) ▸ a.2)).elim
  · exact (outside e s ((congrArg Subtype.val h).symm ▸ b.2)).elim
  · change charMap e.val (Attachment.time s) = charMap f.val (Attachment.time t) at h
    have ht := hi f t
    rw [← h] at ht
    have hcell := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨_, hi e s, ht⟩)
    obtain rfl : e = f := Subtype.ext (sigma_mk_injective hcell)
    have hi' (u : Attachment.J) : z (Attachment.time u) ∈ (RelCWComplex.map 1 e.val).source := by
      rw [source_eq]
      exact z_int u
    have hz := (RelCWComplex.map 1 e.val).injOn (hi' s) (hi' t) (congrArg Subtype.val h)
    have he := congrFun hz 0
    change 2 * s.val - 1 = 2 * t.val - 1 at he
    exact congrArg (Attachment.Point.edge e) (Subtype.ext (by linarith))

private lemma glue_homeo (hv : T.I 0 = univ) (hd : ∀ n, IsEmpty (cell C (n + 2))) :
    IsHomeomorph (glue T hv) := by
  let l := start T hv
  let r := stop T hv
  let q := Attachment.quotient l r
  let g := glue T hv
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨IsQuotientMap.of_comp_isQuotientMap (Attachment.quotientMap l r) ?_, glue_inj T hv⟩
  apply isQuotientMap_iff_isClosed.mpr
  have hc : Continuous (g ∘ q) := by
    rw [continuous_sum_dom]
    constructor
    · exact (includeT T).continuous
    · apply continuous_sigma
      intro i
      exact (charMap i.val).continuous.congr (fun s ↦ (glue_param T hv i s).symm)
  constructor
  · intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp ((CWComplex.union (C := C)).ge x.2)
    obtain ⟨e, he⟩ := mem_iUnion.mp hn
    by_cases hm : x.val ∈ T
    · exact ⟨.inl ⟨_, hm⟩, rfl⟩
    match n with
    | 0 => exact (hm (T.closedCell_subset_of_mem (hv ▸ mem_univ e) he)).elim
    | n + 2 => exact ((hd n).false e).elim
    | 1 =>
      have hne : e ∉ T.I 1 := fun h ↦ hm (T.closedCell_subset_of_mem h he)
      obtain ⟨s, hs⟩ := (char_range e).symm ▸ he
      exact ⟨.inr ⟨⟨e, hne⟩, s⟩, (glue_param T hv _ s).trans (Subtype.ext hs)⟩
  · intro S
    refine ⟨fun h ↦ h.preimage hc, fun h ↦ ?_⟩
    -- The CW weak topology recovers closed sets from the core and the remaining closed cells.
    let F := Subtype.val '' S
    have hF : IsClosed F := by
      apply (CWComplex.closed C F (by rintro _ ⟨x, hx, rfl⟩; exact x.2)).mpr
      intro n e
      by_cases he : e ∈ T.I n
      · have hin := T.closedCell_subset_of_mem he
        have hclosed := T.closed.isClosedMap_subtype_val _ (h.preimage continuous_inl)
        have hEq : F ∩ closedCell n e = (Subtype.val '' ((includeT T) ⁻¹' S)) ∩ closedCell n e := by
          ext x
          constructor
          · rintro ⟨⟨v, hs, rfl⟩, hx⟩
            exact ⟨⟨⟨_, hin hx⟩, hs, rfl⟩, hx⟩
          · rintro ⟨⟨v, hs, rfl⟩, hx⟩
            exact ⟨⟨includeT T v, hs, rfl⟩, hx⟩
        rw [hEq]
        exact hclosed.inter isClosed_closedCell
      match n with
      | 0 => exact (he (hv ▸ mem_univ e)).elim
      | n + 2 => exact ((hd n).false e).elim
      | 1 =>
        let i : Edges T := ⟨e, he⟩
        have hI : IsClosed ((charMap e) ⁻¹' S) := by
          have hh := h.preimage (continuous_inr.comp (continuous_sigmaMk (i := i)))
          convert hh using 1
          ext t
          change charMap e t ∈ S ↔ glue T hv (Attachment.cellPt l r i t) ∈ S
          rw [glue_param]
        have eqn : F ∩ closedCell 1 e = (fun s : I ↦ (charMap e s).val) '' ((charMap e) ⁻¹' S) := by
          ext x
          constructor
          · rintro ⟨⟨y, hs, rfl⟩, hc⟩
            obtain ⟨t, ht⟩ := (char_range e).symm ▸ hc
            exact ⟨t, show charMap e t ∈ S from (Subtype.ext ht : charMap e t = y).symm ▸ hs, ht⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨⟨_, ht, rfl⟩, (char_range e) ▸ mem_range_self t⟩
        rw [eqn]
        exact (continuous_subtype_val.comp (charMap e).continuous).isClosedMap _ hI
    simpa [F] using hF.preimage (continuous_subtype_val (p := fun x ↦ x ∈ C))

open FundamentalGroup CategoryTheory

/-- **The fundamental group of a CW graph is free on the edges outside a spanning tree.** Let
$C$ be a CW complex in a Hausdorff space with only vertices and one-cells, and let $T$ be a
simply connected subcomplex containing every vertex. Fix $x\in T$ and write $J$ for the set of
one-cells of $C$ not in $T$. There is an isomorphism from the free group on $J$ to $\pi_1(C,x)$.
For each $e\in J$, the characteristic map on $2s-1$, $0\le s\le1$, gives an oriented path
across $e$ from a point of $T$ to a point of $T$. The generator $e$ maps to the class obtained
by going from $x$ to its initial point in $T$, traversing that path, and returning to $x$ in
$T$. This formula holds for every choice of those two paths in $T$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93),
online edition, §1.A, Proposition 1A.2 and the preceding description of its generators,
pp. 84–85, for a connected graph with a maximal tree and a base vertex in that tree. The
formulation here uses simple connectivity of the spanning subcomplex and allows any basepoint
in it. -/
public theorem fundamentalGroup_free_on_complement (hd : ∀ n, IsEmpty (cell C (n + 2)))
    (hv : T.I 0 = univ) [SimplyConnectedSpace T] (root : T) :
    let ι := {e : cell C 1 // e ∉ T.I 1}
    let j : C(T, C) := ⟨Set.inclusion T.subset_complex, continuous_inclusion _⟩
    ∃ (a b : ι → T) (edge : ∀ i, Path (j (a i)) (j (b i)))
      (Φ : FreeGroup ι ≃* FundamentalGroup C (j root)),
      (∀ i (s : I), (edge i s).val = RelCWComplex.map 1 i.val (fun _ ↦ 2 * s.val - 1)) ∧
      ∀ (i : ι) (p : Path root (a i)) (q : Path (b i) root),
        Φ (FreeGroup.of i) = FundamentalGroup.fromPath
          (.mk ((p.map j.continuous).trans ((edge i).trans (q.map j.continuous)))) := by
  let l := start T hv
  let r := stop T hv
  let j := includeT T
  let E : Model T hv ≃ₜ C := (glue_homeo T hv hd).homeomorph _
  let edge (i : Edges T) : Path (j (l i)) (j (r i)) := ⟨charMap i.val, rfl, rfl⟩
  let p (i : Edges T) := PathConnectedSpace.somePath root (l i)
  let q (i : Edges T) := PathConnectedSpace.somePath (r i) root
  obtain ⟨e, he⟩ := Attachment.free_on_attached_intervals l r root p q
  let Φ := e.trans (mulEquivOfHomeomorphAt E (Attachment.base l r root) (j root) rfl)
  refine ⟨l, r, edge, Φ, fun _ _ ↦ rfl, fun i p' q' ↦ ?_⟩
  have transport (p₀ : Path root (l i)) (q₀ : Path (r i) root) :
      (((p₀.map (Attachment.baseMap l r).continuous).trans ((Attachment.cellPath l r i).trans
        (q₀.map (Attachment.baseMap l r).continuous))).map E.continuous) =
        (p₀.map j.continuous).trans ((edge i).trans (q₀.map j.continuous)) := by
    have hh : ((Attachment.cellPath l r i).map E.continuous) = edge i := by
      apply Path.ext
      funext s
      exact glue_param T hv i s
    erw [Path.map_trans, Path.map_trans, hh]
    rfl
  change mulEquivOfHomeomorphAt E (Attachment.base l r root) (j root) rfl (e (FreeGroup.of i)) = _
  erw [he, mulEquivOfHomeomorphAt_apply, mapOfEq_rfl]
  apply End.ext
  erw [map_apply_asHom]
  change (Path.Homotopic.Quotient.mk _).map _ = _
  erw [← Path.Homotopic.Quotient.mk_map]
  change Path.Homotopic.Quotient.mk ((_ : Path _ _).map E.continuous) = _
  erw [transport]
  apply Path.Homotopic.Quotient.eq.mpr
  exact ((SimplyConnectedSpace.paths_homotopic (p i) p').map j).hcomp <|
    (Path.Homotopic.refl (edge i)).hcomp ((SimplyConnectedSpace.paths_homotopic (q i) q').map j)

end Topology.CWComplex.GraphBasis

end
