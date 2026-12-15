/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.RedCount

/-!
# Images of cluster vertices

The median images of the vertices of a matching leaf set are at the same distances from one
another as the vertices themselves.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/- **A median lies between any vertex and one of its three points.** -/
theorem exists_btw_med {T : UTree X} (hpos : ∀ w ∈ utreeEdgeLengths T, 0 < w)
    {p b1 b2 b3 : List Bool} {tp : RTree X} (hp : usub T p = some tp) (h1 : (usub T b1).isSome)
    (h2 : (usub T b2).isSome) (h3 : (usub T b3).isSome) :
    btw p (med b1 b2 b3) b1 ∨ btw p (med b1 b2 b3) b2 ∨ btw p (med b1 b2 b3) b3 := by
  classical
  have n1 : b1 ≠ [] := by rintro rfl; simp [usub] at h1
  have n2 : b2 ≠ [] := by rintro rfl; simp [usub] at h2
  have n3 : b3 ≠ [] := by rintro rfl; simp [usub] at h3
  obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp (usub_med_isSome h1 h2 (c := b3) (T := T))
  set m := med b1 b2 b3
  have maj := mem_ancE_med n1 n2 n3
  by_contra hall
  simp only [not_or, btw, not_forall, not_not] at hall
  obtain ⟨⟨e1, he1, he1'⟩, ⟨e2, he2, he2'⟩, -⟩ := hall
  -- each such edge separates `p` from `m`, so it is an edge of `T` of positive length
  have edge : ∀ e, ¬(e ∈ ancE m ↔ e ∈ ancE p) → 0 < uw T e ∧ e ∈ edgesT T := by
    intro e he
    have hmem : e ∈ pathE p m := by
      unfold pathE; rw [Finset.mem_symmDiff]
      by_cases h : e ∈ ancE p
      · exact Or.inl ⟨h, fun h' => he ⟨fun _ => h, fun _ => h'⟩⟩
      · exact Or.inr
          ⟨by by_contra h'; exact he ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' h⟩, h⟩
    have := pathE_subset_uaddrs hp htm hmem
    exact ⟨hpos _ (uw_mem (List.mem_toFinset.mp this)), this⟩
  have q1 : qsplit p b1 b2 b3 e1 = 1 := by
    unfold qsplit; rw [ite_eq_left]; rw [maj] at he1'; tauto
  have q2 : qsplit p b2 b1 b3 e2 = 1 := by
    unfold qsplit; rw [ite_eq_left]; rw [maj] at he2'; tauto
  have pos : ∀ {a b c d e : List Bool}, qsplit a b c d e = 1 → 0 < uw T e → e ∈ edgesT T →
      0 < qW T a b c d := by
    intro a b c d e hq hw he
    have := Finset.single_le_sum (f := fun e => uw T e * qsplit a b c d e)
      (fun e he => mul_nonneg (hpos _ (uw_mem (List.mem_toFinset.mp he))).le
        (qsplit_nonneg _ _ _ _ _)) he
    rw [hq, mul_one] at this
    unfold qW
    exact lt_of_lt_of_le hw this
  obtain ⟨w1, m1⟩ := edge e1 he1'
  obtain ⟨w2, m2⟩ := edge e2 he2'
  have z : qW T p b2 b1 b3 = 0 := qW_eq_zero_of_pos (pos q1 w1 m1)
  have := pos q2 w2 m2
  linarith

/-! ### Parents -/

/- The parent vertex of the edge named `v`. -/
def par (v : List Bool) : List Bool := if v = [true] then [false] else v.dropLast

/- The names of edges: nonempty addresses other than `[false]` (the root vertex). -/
def IsEdgeName (v : List Bool) : Prop := v ≠ [] ∧ v ≠ [false]

theorem ancE_par {v : List Bool} (hv : IsEdgeName v) : ancE v = insert v (ancE (par v)) := by
  obtain ⟨h0, h1⟩ := hv
  ext e
  rw [Finset.mem_insert]
  by_cases hvt : v = [true]
  · subst hvt; simp [par, ancE]
  · have hpar : par v = v.dropLast := by simp [par, hvt]
    rw [hpar]
    have hvd : v = v.dropLast ++ [v.getLast h0] := (List.dropLast_append_getLast h0).symm
    rw [mem_ancE_iff h0]
    by_cases hd : v.dropLast = []
    · -- `v` has length one: it is `[true]` or `[false]`
      exfalso
      rw [hd, List.nil_append] at hvd
      rcases hb : v.getLast h0 with _ | _ <;> rw [hb] at hvd
      · exact h1 hvd
      · exact hvt hvd
    · rw [mem_ancE_iff hd]
      constructor
      · rintro ⟨hp, he0, he1⟩
        by_cases hev : e = v
        · exact Or.inl hev
        · right
          refine ⟨?_, he0, he1⟩
          have : e.length < v.length := lt_of_le_of_ne hp.length_le
            (fun h => hev (hp.eq_of_length h))
          rw [hvd] at hp
          exact List.prefix_of_prefix_length_le hp (List.prefix_append _ _)
            (by simp at this ⊢; omega) |>.trans (List.prefix_refl _)
      · rintro (rfl | ⟨hp, he0, he1⟩)
        · exact ⟨List.prefix_refl _, h0, h1⟩
        · exact ⟨hp.trans (List.dropLast_prefix _), he0, he1⟩

theorem not_mem_ancE_par {v : List Bool} (hv : IsEdgeName v) : v ∉ ancE (par v) := by
  intro h
  by_cases hvt : v = [true]
  · subst hvt; simp [par, ancE] at h
  · have hp0 : par v ≠ [] := by rintro h'; rw [h'] at h; simp [ancE] at h
    have := ((mem_ancE_iff hp0).mp h).1.length_le
    simp only [par, hvt, ↓reduceIte, List.length_dropLast] at this
    have := List.length_pos_of_ne_nil hv.1
    omega

theorem pathE_par {v : List Bool} (hv : IsEdgeName v) : pathE (par v) v = {v} := by
  unfold pathE
  rw [ancE_par hv]
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (Or.inr h1) h2
    · rcases h1 with rfl | h1
      · rfl
      · exact absurd h1 h2
  · rintro rfl; exact Or.inr ⟨Or.inl rfl, not_mem_ancE_par hv⟩

theorem btw_below_par {v a : List Bool} (hv : IsEdgeName v) (ha : v <+: a) : btw a v (par v) := by
  intro e ⟨h1, h2⟩
  have ha0 : a ≠ [] := by rintro rfl; exact hv.1 (List.prefix_nil.mp ha)
  have hsub : ancE v ⊆ ancE a := ancE_subset_of_prefix' ha
  rw [ancE_par hv] at h2 hsub
  rw [Finset.mem_insert] at h2
  by_cases hea : e ∈ ancE a
  · have : e ∈ ancE (par v) := h1.mp hea
    exact h2 ⟨fun _ => hea, fun _ => Or.inr this⟩
  · have : e ∉ ancE (par v) := fun h => hea (h1.mpr h)
    exact h2 ⟨fun h => absurd (h.elim (fun h => h ▸ hsub (Finset.mem_insert_self _ _))
      (fun h => absurd h this)) hea, fun h => absurd h hea⟩

theorem btw_par_out {v a : List Bool} (hv : IsEdgeName v) (ha : ¬v <+: a) : btw v (par v) a := by
  intro e ⟨h1, h2⟩
  rw [ancE_par hv, Finset.mem_insert] at h1 h2
  -- `v` and its parent differ only at `v`, where `a` does not have it
  by_cases hev : e = v
  · subst hev
    have : e ∈ ancE a := h1.mp (Or.inl rfl)
    have ha0 : a ≠ [] := by rintro rfl; simp [ancE] at this
    exact ha ((mem_ancE_iff ha0).mp this).1
  · exact h2 ⟨fun h => Or.inr h, fun h => h.resolve_left hev⟩

/-! ### Cluster vertices and their images -/

section clusterImages

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] (T₀ T₁ : UTree X)

/- A vertex of the cluster rooted at `c` with an image in `T#`: a leaf of the cluster, or a
vertex with leaves of the cluster below both children and outside it. -/
def VertC (c w : List Bool) : Prop := ∃ w₁, Cand T₀ T₁ (Scl ℓ M T₀ c) w w₁

/- The image in `T#` of a cluster vertex. -/
noncomputable def img (c w : List Bool) : List Bool := by
  classical
  exact if h : VertC ℓ M T₀ T₁ c w then h.choose else w

theorem img_spec {c w : List Bool} (h : VertC ℓ M T₀ T₁ c w) :
    Cand T₀ T₁ (Scl ℓ M T₀ c) w (img ℓ M T₀ T₁ c w) := by
  classical
  simp only [img, dite_eq_left h]
  exact h.choose_spec

/- A candidate edge: both its ends are vertices of one cluster with images. -/
def CandE (v : List Bool) : Prop :=
  ∃ c ∈ CR ℓ M T₀, VertC ℓ M T₀ T₁ c (par v) ∧ VertC ℓ M T₀ T₁ c v

/- The cluster of a candidate edge. -/
noncomputable def cl (v : List Bool) : List Bool := by
  classical
  exact if h : CandE ℓ M T₀ T₁ v then h.choose else []

/- The path in `T#` between the images of the ends of a candidate edge. -/
noncomputable def Pimg (v : List Bool) : Finset (List Bool) :=
  pathE (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) (par v)) (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) v)

theorem cl_spec {v : List Bool} (h : CandE ℓ M T₀ T₁ v) :
    cl ℓ M T₀ T₁ v ∈ CR ℓ M T₀ ∧ VertC ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) (par v) ∧
      VertC ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) v := by
  classical
  simp only [cl, dite_eq_left h]
  exact h.choose_spec

/- A kept edge: a candidate edge outside the overlap set whose image is a single edge. -/
def Kept (v : List Bool) : Prop :=
  CandE ℓ M T₀ T₁ v ∧ (cl ℓ M T₀ T₁ v, v) ∉ Opairs ℓ M T₀ T₁ ∧ (Pimg ℓ M T₀ T₁ v).card = 1

end clusterImages

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ in
/- One direction of the vertex isometry. -/
theorem Cand.vdist_le {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁') :
    edist T₁ y₁ y₁' ≤ edist T₀ y y' := by
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).1
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  obtain ⟨ty', hty'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).1
  obtain ⟨ty1', hty1'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).2
  have d := fun {x} (hx : x ∈ S) => h.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx
  have d' := fun {x} (hx : x ∈ S) => h'.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx
  -- a leaf `x` of `S` with the image of `y'` between the image of `y` and `x`
  have key : ∀ x ∈ S, btw y₁ y₁' (uaddr T₁ x) → edist T₁ y₁ y₁' ≤ edist T₀ y y' := by
    intro x hx hb
    have e1 := edist_btw hty1 hty1' (usub_uaddr (hL₁ x)) hb
    have t := edist_triangle hT₀ hty hty' (usub_uaddr (hL₀ x))
    rw [d hx, d' hx] at e1
    linarith
  rcases h' with ⟨x, hx, rfl, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, -, -, -, rfl⟩
  · exact key x hx (btw_right _ _)
  · rcases exists_btw_med hpos₁ hty1 (by rw [usub_uaddr (hL₁ a1)]; rfl)
      (by rw [usub_uaddr (hL₁ a2)]; rfl) (by rw [usub_uaddr (hL₁ w)]; rfl) with hb | hb | hb
    · exact key a1 ha1 hb
    · exact key a2 ha2 hb
    · exact key w hw hb

include hpos₀ hpos₁ hL₀ hL₁ in
/- The other direction of the vertex isometry. -/
theorem Cand.vdist_ge {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁') :
    edist T₀ y y' ≤ edist T₁ y₁ y₁' := by
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).1
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  obtain ⟨ty', hty'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).1
  obtain ⟨ty1', hty1'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).2
  have d := fun {x} (hx : x ∈ S) => h.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx
  have d' := fun {x} (hx : x ∈ S) => h'.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx
  have key : ∀ x ∈ S, btw y y' (uaddr T₀ x) → edist T₀ y y' ≤ edist T₁ y₁ y₁' := by
    intro x hx hb
    have e1 := edist_btw hty hty' (usub_uaddr (hL₀ x)) hb
    have t := edist_triangle hT₁ hty1 hty1' (usub_uaddr (hL₁ x))
    rw [d hx, d' hx] at t
    linarith
  rcases h' with ⟨x, hx, rfl, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, hw', rfl⟩
  · exact key x hx (btw_right _ _)
  · have hv : y' ≠ [] := by rintro rfl; exact hw' List.nil_prefix
    have e := med_of_branches hv h1 h2 hw' (ne_nil_of_usub (usub_uaddr (hL₀ w)))
    have hb := exists_btw_med hpos₀ hty (by rw [usub_uaddr (hL₀ a1)]; rfl)
      (by rw [usub_uaddr (hL₀ a2)]; rfl) (by rw [usub_uaddr (hL₀ w)]; rfl)
    rw [e] at hb
    rcases hb with hb | hb | hb
    · exact key a1 ha1 hb
    · exact key a2 ha2 hb
    · exact key w hw hb

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Vertex isometry**: the images of two vertices of a matching leaf set are at the distance of
the vertices. -/
theorem Cand.vdist {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁') :
    edist T₁ y₁ y₁' = edist T₀ y y' :=
  le_antisymm (h.vdist_le hpos₀ hpos₁ hL₀ hL₁ hM h') (h.vdist_ge hpos₀ hpos₁ hL₀ hL₁ hM h')

variable {ℓ : ℕ} {M : Finset X → Prop} [DecidablePred M]

include hpos₀ hpos₁ hL₀ hL₁ in
/- **The image path of a candidate edge realizes its split.** -/
theorem pimg_realizes (hnd₀ : T₀.labels.Nodup) (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v : List Bool} (hv : IsEdgeName v) (hc : CandE ℓ M T₀ T₁ v) {f : List Bool}
    (hf : f ∈ Pimg ℓ M T₀ T₁ v) :
    Realizes T₀ T₁ (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v)) v f := by
  obtain ⟨hcR, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hc
  set S := Scl ℓ M T₀ (cl ℓ M T₀ T₁ v)
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hcR
  have hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) =
      edist T₁ (uaddr T₁ y) (uaddr T₁ z) := by
    simp only [S]; rw [← ha]; exact scl_match ℓ M hL₀ hnd₀ hℓ hMM a
  have Cp := img_spec ℓ M T₀ T₁ hp
  have Cv := img_spec ℓ M T₀ T₁ hvv
  set p₁ := img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) (par v)
  set v₁ := img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) v
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (Cp.valid hL₀ hL₁).1
  obtain ⟨tp1, htp1⟩ := Option.isSome_iff_exists.mp (Cp.valid hL₀ hL₁).2
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Cv.valid hL₀ hL₁).1
  obtain ⟨tv1, htv1⟩ := Option.isSome_iff_exists.mp (Cv.valid hL₀ hL₁).2
  have iso := Cv.vdist hpos₀ hpos₁ hL₀ hL₁ hM Cp
  -- leaves below `v` are on the side of `v₁`, the others on the side of `p₁`
  have below : ∀ x ∈ S, v <+: uaddr T₀ x → btw (uaddr T₁ x) v₁ p₁ := by
    intro x hx hvx
    have e0 := edist_btw (usub_uaddr (hL₀ x)) htv htp (btw_below_par hv hvx)
    refine btw_of_edist hpos₁ (usub_uaddr (hL₁ x)) htv1 htp1 ?_
    rw [edist_comm T₁ (uaddr T₁ x) v₁, edist_comm T₁ (uaddr T₁ x) p₁,
      Cv.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx, Cp.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx, iso]
    have c1 := edist_comm T₀ v (uaddr T₀ x)
    have c2 := edist_comm T₀ (par v) (uaddr T₀ x)
    linarith
  have above : ∀ x ∈ S, ¬v <+: uaddr T₀ x → btw v₁ p₁ (uaddr T₁ x) := by
    intro x hx hvx
    have e0 := edist_btw htv htp (usub_uaddr (hL₀ x)) (btw_par_out hv hvx)
    refine btw_of_edist hpos₁ htv1 htp1 (usub_uaddr (hL₁ x)) ?_
    rw [Cv.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx, iso, Cp.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM hx, e0]
  -- `f` separates `v₁` from `p₁`
  have hf' : ¬(f ∈ ancE v₁ ↔ f ∈ ancE p₁) := by
    intro h
    have := hf
    unfold Pimg pathE at this
    rw [Finset.mem_symmDiff] at this
    tauto
  have side : ∀ x ∈ S, (v <+: uaddr T₀ x → (f ∈ ancE (uaddr T₁ x) ↔ f ∈ ancE v₁)) ∧
      (¬v <+: uaddr T₀ x → (f ∈ ancE (uaddr T₁ x) ↔ f ∈ ancE p₁)) := by
    intro x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hb := below x hx h
      by_contra hn
      exact hb f ⟨by tauto, by tauto⟩
    · have hb := above x hx h
      by_contra hn
      exact hb f ⟨by tauto, by tauto⟩
  intro x hx x' hx'
  by_cases h1 : v <+: uaddr T₀ x <;> by_cases h2 : v <+: uaddr T₀ x'
  · rw [(side x hx).1 h1, (side x' hx').1 h2]; tauto
  · rw [(side x hx).1 h1, (side x' hx').2 h2]; tauto
  · rw [(side x hx).2 h1, (side x' hx').1 h2]; tauto
  · rw [(side x hx).2 h1, (side x' hx').2 h2]; tauto

/- A cluster vertex has a leaf of the cluster below it. -/
theorem vertC_below {c w : List Bool} (h : VertC ℓ M T₀ T₁ c w) :
    ∃ x ∈ Scl ℓ M T₀ c, w <+: uaddr T₀ x := by
  obtain ⟨w₁, hw⟩ := h
  rcases hw with ⟨x, hx, rfl, -⟩ | ⟨a1, ha1, -, -, -, -, h1, -, -, -⟩
  · exact ⟨x, hx, List.prefix_refl _⟩
  · exact ⟨a1, ha1, (List.prefix_append _ _).trans h1⟩

/- The parent of a candidate edge has a leaf of the cluster not below the edge. -/
theorem vertC_par_out {c v : List Bool} (hv : IsEdgeName v) (h : VertC ℓ M T₀ T₁ c (par v)) :
    ∃ x ∈ Scl ℓ M T₀ c, ¬v <+: uaddr T₀ x := by
  obtain ⟨w₁, hw⟩ := h
  rcases hw with ⟨x, hx, hpx, -⟩ | ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, -⟩
  · -- the parent of an edge is not a leaf: `v` lies below it
    refine ⟨x, hx, fun hvx => ?_⟩
    have : v.length ≤ (par v).length := by rw [hpx]; exact hvx.length_le
    by_cases hvt : v = [true]
    · subst hvt; rw [show par [true] = [false] by simp [par]] at hpx
      exact absurd (hpx ▸ hvx : [true] <+: [false]) (by simp)
    · simp only [par, hvt, ↓reduceIte, List.length_dropLast] at this
      have := List.length_pos_of_ne_nil hv.1; omega
  · by_cases hvt : v = [true]
    · subst hvt
      refine ⟨a1, ha1, fun h => ?_⟩
      have := prefix_or_prefix h h1
      simp [par] at this
    · refine ⟨a3, ha3, fun h => h3 ((?_ : par v <+: v).trans h)⟩
      simp only [par, hvt, ↓reduceIte]; exact List.dropLast_prefix v

/- **Cluster vertices are canonical.** -/
theorem vertC_lcp {c w : List Bool} (h : VertC ℓ M T₀ T₁ c w) :
    w = lcpL ((cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀)) := by
  obtain ⟨x0, hx0, hwx0⟩ := vertC_below (T₁ := T₁) h
  have hne : ((cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀)) ≠ [] := by
    intro h'
    have : uaddr T₀ x0 ∈ (cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀) :=
      List.mem_map.mpr ⟨x0, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx0, hwx0⟩), rfl⟩
    rw [h'] at this; simp at this
  have hw : w <+: lcpL ((cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀)) :=
    (prefix_lcpL hne).mpr fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have mem : ∀ x ∈ Scl ℓ M T₀ c, w <+: uaddr T₀ x →
      lcpL ((cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀)) <+: uaddr T₀ x :=
    fun x hx hwx => (prefix_lcpL hne).mp (List.prefix_refl _) _
      (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, hwx⟩), rfl⟩)
  obtain ⟨w₁, hc⟩ := h
  rcases hc with ⟨x, hx, rfl, -⟩ | ⟨a1, ha1, a2, ha2, -, -, h1, h2, -, -⟩
  · -- a leaf: the clade is the leaf itself
    have := mem x hx (List.prefix_refl _)
    exact (hw.eq_of_length (le_antisymm hw.length_le this.length_le))
  · have k1 := mem a1 ha1 ((List.prefix_append _ _).trans h1)
    have k2 := mem a2 ha2 ((List.prefix_append _ _).trans h2)
    refine (hw.eq_of_length (le_antisymm hw.length_le ?_))
    by_contra hlt
    push Not at hlt
    -- the common prefix would extend `w` by the bits of both children
    obtain ⟨s, hs⟩ := hw
    rcases s with _ | ⟨b, s⟩
    · simp only [List.append_nil] at hs; rw [← hs] at hlt; simp at hlt
    · have pfx : w ++ [b] <+: lcpL ((cladeOf T₀ (Scl ℓ M T₀ c) w).toList.map (uaddr T₀)) :=
        ⟨s, by rw [← hs]; simp⟩
      have e1 : w ++ [b] <+: uaddr T₀ a1 := pfx.trans k1
      have e2 : w ++ [b] <+: uaddr T₀ a2 := pfx.trans k2
      have f1 := prefix_singleton_eq e1 h1
      have f2 := prefix_singleton_eq e2 h2
      cases b <;> simp at f1 f2

theorem vertC_canon {c v : List Bool} (hv : IsEdgeName v) (hp : VertC ℓ M T₀ T₁ c (par v))
    (h : VertC ℓ M T₀ T₁ c v) : Canon T₀ (Scl ℓ M T₀ c) v := by
  obtain ⟨x, hx, hvx⟩ := vertC_below (T₁ := T₁) h
  obtain ⟨y, hy, hvy⟩ := vertC_par_out hv hp
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, hvx⟩⟩, fun h' => ?_, vertC_lcp h⟩
  rw [← h'] at hy; exact hvy (Finset.mem_filter.mp hy).2

include hL₀ in
/- **A vertex belongs to at most one cluster.** -/
theorem vertC_unique (hnd₀ : T₀.labels.Nodup) (hℓ : 1 ≤ ℓ) {c c' w : List Bool}
    (hc : c ∈ CR ℓ M T₀) (hc' : c' ∈ CR ℓ M T₀) (h : VertC ℓ M T₀ T₁ c w)
    (h' : VertC ℓ M T₀ T₁ c' w) : c = c' := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨w₁, hw⟩ := h
  obtain ⟨w₁', hw'⟩ := h'
  have sclmem : ∀ {x : List Bool} {y : X}, y ∈ Scl ℓ M T₀ x → croot ℓ M T₀ y = x := by
    intro x y hy; exact (Finset.mem_filter.mp hy).2
  -- a leaf address has nothing below it
  have noleaf : ∀ {x : X} {a1 : X}, uaddr T₀ x ++ [false] <+: uaddr T₀ a1 → False := by
    intro x a1 h1
    have := usub_isSome_of_prefix h1 (by simp) (by rw [usub_uaddr (hL₀ a1)]; rfl)
    rw [usub_leaf_append (usub_uaddr (hL₀ x)) (by simp)] at this
    exact absurd this (by simp)
  rcases hw with ⟨x, hx, rfl, -⟩ | ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, -⟩ <;>
    rcases hw' with ⟨x', hx', hxx, -⟩ | ⟨b1, hb1, b2, hb2, b3, hb3, k1, k2, k3, -⟩
  · rw [uaddr_inj (hL₀ _) (hL₀ _) hxx] at hx
    exact (sclmem hx).symm.trans (sclmem hx')
  · exact (noleaf k1).elim
  · exact (noleaf (hxx ▸ h1)).elim
  · by_contra hne
    have hw0 : w ≠ [] := by rintro rfl; exact h3 List.nil_prefix
    have hSD := splitDisj_clusters ℓ M hL₀ hnd₀ hℓ hne
    rw [← scl_croot ℓ M hL₀ hnd₀ hℓ a, ← scl_croot ℓ M hL₀ hnd₀ hℓ b] at hSD
    have he : ∀ {y : X}, w ++ [false] <+: uaddr T₀ y → w ++ [false] ∈ ancE (uaddr T₀ y) :=
      fun hy => (mem_ancE_iff (ne_nil_of_usub (usub_uaddr (hL₀ _)))).mpr ⟨hy, by simp, by
        intro h; have := congrArg List.length h; simp only [List.length_append, List.length_cons,
            List.length_nil, zero_add, Nat.add_eq_right,
            List.length_eq_zero_iff] at this; exact hw0 this⟩
    have hne' : ∀ {y : X}, ¬w <+: uaddr T₀ y → w ++ [false] ∉ ancE (uaddr T₀ y) :=
      fun hy h => hy ((List.prefix_append _ _).trans
        ((mem_ancE_iff (ne_nil_of_usub (usub_uaddr (hL₀ _)))).mp h).1)
    rcases hSD (w ++ [false]) _ (Finset.mem_image_of_mem _ ha1) _ (Finset.mem_image_of_mem _ ha3)
      _ (Finset.mem_image_of_mem _ hb1) _ (Finset.mem_image_of_mem _ hb3) with k | k
    · exact hne' h3 (k.mp (he h1))
    · exact hne' k3 (k.mp (he k1))

include hpos₀ hpos₁ hL₀ hL₁ in
/- **The image path of a candidate edge is nonempty.** -/
theorem pimg_nonempty (hnd₀ : T₀.labels.Nodup) (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v : List Bool} (hv : IsEdgeName v) (hc : CandE ℓ M T₀ T₁ v) :
    (Pimg ℓ M T₀ T₁ v).Nonempty := by
  obtain ⟨hcR, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hc
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hcR
  have hM : ∀ y ∈ Scl ℓ M T₀ (cl ℓ M T₀ T₁ v), ∀ z ∈ Scl ℓ M T₀ (cl ℓ M T₀ T₁ v),
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z) := by
    have := scl_match ℓ M hL₀ hnd₀ hℓ hMM a
    rwa [ha] at this
  have Cp := img_spec ℓ M T₀ T₁ hp
  have Cv := img_spec ℓ M T₀ T₁ hvv
  have iso := Cv.vdist hpos₀ hpos₁ hL₀ hL₁ hM Cp
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (Cp.valid hL₀ hL₁).1
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Cv.valid hL₀ hL₁).1
  have hvU : v ∈ (uaddrs T₀).toFinset := pathE_subset_uaddrs htp htv
    (by rw [pathE_par hv]; exact Finset.mem_singleton_self v)
  have hw : 0 < uw T₀ v := hpos₀ _ (uw_mem (List.mem_toFinset.mp hvU))
  have hd : edist T₀ v (par v) = uw T₀ v := by
    rw [edist_comm]; unfold edist; rw [pathE_par hv, Finset.sum_singleton]
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  unfold Pimg at h0
  have : edist T₁ (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) v)
      (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) (par v)) = 0 := by
    rw [edist_comm]; unfold edist; rw [h0, Finset.sum_empty]
  linarith

include hL₀ in
/- The clade of a candidate edge has no complement that is the clade of another edge. -/
theorem no_complement {c v v' : List Bool} (hv : IsEdgeName v) (hv' : IsEdgeName v')
    (hp : VertC ℓ M T₀ T₁ c (par v)) (hvv : VertC ℓ M T₀ T₁ c v)
    (comp : ∀ z ∈ Scl ℓ M T₀ c, (v <+: uaddr T₀ z ↔ ¬v' <+: uaddr T₀ z)) : False := by
  obtain ⟨x, hx, hvx⟩ := vertC_below (T₁ := T₁) hvv
  have hvalid : (usub T₀ v).isSome := usub_isSome_of_prefix hvx hv.1
      (by rw [usub_uaddr (hL₀ x)]; rfl)
  -- `v'` is a prefix of every leaf of the cluster outside `v`
  have out : ∀ z ∈ Scl ℓ M T₀ c, ¬v <+: uaddr T₀ z → v' <+: uaddr T₀ z := fun z hz h => by
    by_contra h'; exact h ((comp z hz).mpr h')
  -- and no prefix of the root vertex is an edge name
  have root : ∀ {u : List Bool}, u <+: [false] → ¬IsEdgeName u := by
    intro u hu ⟨h0, h1⟩
    rcases u with _ | ⟨b, u⟩
    · exact h0 rfl
    · have := hu.length_le; simp only [List.length_cons, List.length_nil, zero_add,
        add_le_iff_nonpos_left, nonpos_iff_eq_zero, List.length_eq_zero_iff] at this
      subst this; simp only [List.cons_prefix_cons, List.prefix_rfl,
          and_true] at hu; exact h1 (by rw [hu])
  obtain ⟨w₁, hpc⟩ := hp
  by_cases hvt : v = [true]
  · subst hvt
    have hpar : par [true] = [false] := by simp [par]
    rw [hpar] at hpc
    rcases hpc with ⟨z, hz, hz1, -⟩ | ⟨a1, ha1, a2, ha2, -, -, h1, h2, -, -⟩
    · refine root (?_ : v' <+: [false]) hv'
      rw [hz1]; exact out z hz (by rw [← hz1]; simp)
    · have k1 := out a1 ha1 (fun h => by have := prefix_or_prefix h h1; simp at this)
      have k2 := out a2 ha2 (fun h => by have := prefix_or_prefix h h2; simp at this)
      refine root ?_ hv'
      obtain ⟨r1, hr1⟩ := h1
      obtain ⟨r2, hr2⟩ := h2
      rw [← hr1] at k1
      rw [← hr2] at k2
      have := prefix_lcp_iff.mpr ⟨k1, k2⟩
      simpa [lcp] using this
  · have hpv : par v <+: v := by simp only [par, hvt, ↓reduceIte]; exact List.dropLast_prefix v
    rcases hpc with ⟨z, hz, hz1, -⟩ | ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, -⟩
    · -- the parent of an edge is not a leaf
      have e := eq_of_leaf_prefix (hz1 ▸ usub_uaddr (hL₀ z)) hpv hvalid
      have k : (par v).length < v.length := by
        simp only [par, hvt, ↓reduceIte, List.length_dropLast]
        have := List.length_pos_of_ne_nil hv.1; omega
      have := congrArg List.length e; omega
    · obtain ⟨b, hb⟩ : ∃ b, v = par v ++ [b] := by
        refine ⟨v.getLast hv.1, ?_⟩
        simp only [par, hvt, ↓reduceIte]; exact (List.dropLast_append_getLast hv.1).symm
      -- the leaf in the other child of the parent and the leaf outside the parent
      obtain ⟨y, hy, hy1, hy2⟩ : ∃ y ∈ Scl ℓ M T₀ c, par v <+: uaddr T₀ y ∧ ¬v <+: uaddr T₀ y := by
        cases b
        · exact ⟨a2, ha2, (List.prefix_append _ _).trans h2, fun h => by
            rw [hb] at h; have := prefix_singleton_eq h h2; simp at this⟩
        · exact ⟨a1, ha1, (List.prefix_append _ _).trans h1, fun h => by
            rw [hb] at h; have := prefix_singleton_eq h h1; simp at this⟩
      have k1 := out y hy hy2
      have k3 := out a3 ha3 (fun h => h3 (hpv.trans h))
      have hv'p : v' <+: par v := by
        rcases prefix_or_prefix k1 hy1 with k | k
        · exact k
        · exact absurd (k.trans k3) h3
      exact (comp x hx).mp hvx (hv'p.trans (hpv.trans hvx))

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Image paths of distinct candidate edges outside the overlap set are disjoint.** -/
theorem pimg_disjoint (hnd₀ : T₀.labels.Nodup) (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v v' : List Bool} (hv : IsEdgeName v) (hv' : IsEdgeName v') (hne : v ≠ v')
    (hc : CandE ℓ M T₀ T₁ v) (hc' : CandE ℓ M T₀ T₁ v')
    (hO : (cl ℓ M T₀ T₁ v, v) ∉ Opairs ℓ M T₀ T₁) :
    Disjoint (Pimg ℓ M T₀ T₁ v) (Pimg ℓ M T₀ T₁ v') := by
  classical
  rw [Finset.disjoint_left]
  intro f hf hf'
  obtain ⟨hcR, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hc
  obtain ⟨hcR', hp', hvv'⟩ := cl_spec ℓ M T₀ T₁ hc'
  have R := pimg_realizes hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hMM hv hc hf
  have R' := pimg_realizes hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hMM hv' hc' hf'
  obtain ⟨x', hx', hvx'⟩ := vertC_below (T₁ := T₁) hvv'
  obtain ⟨y', hy', hvy'⟩ := vertC_par_out hv' hp'
  obtain ⟨x, hx, hvx⟩ := vertC_below (T₁ := T₁) hvv
  by_cases hcc : cl ℓ M T₀ T₁ v = cl ℓ M T₀ T₁ v'
  · -- one cluster: the two clades coincide or are complementary
    rw [← hcc] at R' hvv'
    have key : ∀ z ∈ Scl ℓ M T₀ (cl ℓ M T₀ T₁ v),
        (v <+: uaddr T₀ z ↔ (v' <+: uaddr T₀ z ↔ v' <+: uaddr T₀ x)) := by
      intro z hz
      have h1 := R z hz x hx
      have h2 := R' z hz x hx
      simp only [hvx, iff_true] at h1
      rw [h1, ← h2]
    by_cases hvx0 : v' <+: uaddr T₀ x
    · have hcl : cladeOf T₀ (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v)) v =
          cladeOf T₀ (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v)) v' := by
        ext z
        simp only [cladeOf, Finset.mem_filter]
        constructor
        · rintro ⟨hz, h⟩; exact ⟨hz, by have := (key z hz).mp h; tauto⟩
        · rintro ⟨hz, h⟩; exact ⟨hz, (key z hz).mpr (by tauto)⟩
      exact hne (by rw [vertC_lcp hvv, vertC_lcp hvv', hcl])
    · refine no_complement hL₀ hv hv' hp hvv ?_
      intro z hz
      rw [key z hz]
      constructor
      · intro h h'; exact hvx0 (h.mp h')
      · intro h; exact ⟨fun h' => absurd h' h, fun h' => absurd h' hvx0⟩
  · -- two clusters: `f` separates two leaves of the other cluster, so `v` is in the overlap set
    apply hO
    have hsep : Sep₁ T₁ f (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v')) := by
      have h := R' x' hx' y' hy'
      simp only [hvx', hvy', iff_false, not_true_eq_false, false_iff] at h
      by_cases hfx : f ∈ ancE (uaddr T₁ x')
      · exact ⟨x', hx', y', hy', hfx, fun h' => h ⟨fun _ => h', fun _ => hfx⟩⟩
      · exact ⟨y', hy', x', hx', by by_contra h'; exact h ⟨fun h'' => absurd h'' hfx,
          fun h'' => absurd h'' h'⟩, hfx⟩
    simp only [Opairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hcR, mem_vset (hL₀ x) hvx⟩, vertC_canon hv hp hvv, f, R, _, hcR', Ne.symm hcc,
      hsep⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
