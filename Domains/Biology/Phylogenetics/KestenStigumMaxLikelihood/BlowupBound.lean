/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.EdgeList

/-!
# The blow-up embedding

The kept edges of `T⁰` (candidate edges outside the overlap set whose image path is a single
edge) embed into `T#` by the median images of their ends; this bounds the blow-up distance by
the number of edges that are not kept.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

section geom

variable {X : Type*} [DecidableEq X]

/- **Adjacent vertices**: two vertices joined by a single edge are that edge and its parent. -/
theorem adjacent {a b f : List Bool} (ha : a ≠ []) (hb : b ≠ []) (h : pathE a b = {f}) :
    (a = par f ∧ b = f) ∨ (b = par f ∧ a = f) := by
  have hf : f ∈ pathE a b := by rw [h]; exact Finset.mem_singleton_self f
  have other : ∀ e, e ≠ f → (e ∈ ancE a ↔ e ∈ ancE b) := fun e he => by
    by_contra hn
    have : e ∈ pathE a b := by
      unfold pathE; rw [Finset.mem_symmDiff]
      by_cases h1 : e ∈ ancE a
      · exact Or.inl ⟨h1, fun h2 => hn ⟨fun _ => h2, fun _ => h1⟩⟩
      · exact Or.inr ⟨by by_contra h2; exact hn ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2⟩,
          h1⟩
    rw [h, Finset.mem_singleton] at this; exact he this
  -- the vertex holding `f` is `f` itself, and the other is its parent
  have key : ∀ {a b : List Bool}, a ≠ [] → b ≠ [] → (∀ e, e ≠ f → (e ∈ ancE a ↔ e ∈ ancE b)) →
      f ∉ ancE a → f ∈ ancE b → a = par f ∧ b = f := by
    intro a b ha hb oth hfa hfb
    obtain ⟨hfp, hf0, hf1⟩ := (mem_ancE_iff hb).mp hfb
    have hb1 : b ≠ [false] := fun h => by rw [h] at hfb; simp [ancE] at hfb
    have hbf : b = f := by
      by_contra hne
      have hbb : b ∈ ancE b := (mem_ancE_iff hb).mpr ⟨List.prefix_refl _, hb, hb1⟩
      have := (oth b hne).mpr hbb
      exact hfa ((mem_ancE_iff ha).mpr ⟨hfp.trans ((mem_ancE_iff ha).mp this).1, hf0, hf1⟩)
    subst hbf
    refine ⟨?_, rfl⟩
    have hE : IsEdgeName b := ⟨hb, hb1⟩
    have hp0 : par b ≠ [] := by
      by_cases hvt : b = [true]
      · subst hvt; simp [par]
      · intro h
        have : b.dropLast = [] := by simpa [par, hvt] using h
        have hl : b.length = 1 := by
          have := congrArg List.length this; simp at this
          have := List.length_pos_of_ne_nil hb; omega
        rcases b with _ | ⟨c, _ | ⟨d, b⟩⟩
        · exact hb rfl
        · cases c
          · exact hb1 rfl
          · exact hvt rfl
        · simp at hl
    refine eq_of_ancE_eq ha hp0 (Finset.ext fun e => ?_)
    rw [ancE_par hE] at oth
    by_cases heb : e = b
    · subst heb; exact ⟨fun h => absurd h hfa, fun h => absurd h (not_mem_ancE_par hE)⟩
    · have := oth e heb
      rw [Finset.mem_insert] at this
      rw [this]; exact ⟨fun h => h.resolve_left heb, Or.inr⟩
  rcases Finset.mem_symmDiff.mp hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (key hb ha (fun e he => (other e he).symm) h2 h1)
  · exact Or.inl (key ha hb other h2 h1)

theorem btw_med12 {b1 b2 b3 : List Bool} (h1 : b1 ≠ []) (h2 : b2 ≠ []) (h3 : b3 ≠ []) :
    btw b1 (med b1 b2 b3) b2 := by
  intro e ⟨k1, k2⟩
  rw [mem_ancE_med h1 h2 h3] at k2
  tauto

omit [DecidableEq X] in
/- A leaf lies on no path between two other leaves. -/
theorem not_btw_leaf {T : UTree X} {m b b' : List Bool} {x y y' : X}
    (hm : usub T m = some (.leaf x)) (hb : usub T b = some (.leaf y))
    (hb' : usub T b' = some (.leaf y')) (hne : b ≠ m) (hne' : b' ≠ m) (h : btw b m b') : False := by
  have hm0 := ne_nil_of_usub hm
  have notb : ∀ {c : List Bool} {z : X}, usub T c = some (.leaf z) → c ≠ m → ¬m <+: c :=
    fun hc hcm hmc => hcm (eq_of_leaf_prefix hm hmc (by rw [hc]; rfl))
  by_cases hm1 : m = [false]
  · subst hm1
    have side : ∀ {c : List Bool} {z : X}, usub T c = some (.leaf z) → c ≠ [false] →
        [true] ∈ ancE c := by
      intro c z hc hcm
      rcases c with _ | ⟨d, c⟩
      · exact absurd hc (by simp [usub])
      · cases d
        · exact absurd ⟨c, rfl⟩ (notb hc hcm)
        · simp [ancE]
    exact h [true] ⟨⟨fun _ => side hb' hne', fun _ => side hb hne⟩, fun h' => by
      have := h'.mpr (side hb hne); simp [ancE] at this⟩
  · have hmm : m ∈ ancE m := (mem_ancE_iff hm0).mpr ⟨List.prefix_refl _, hm0, hm1⟩
    have nb : ∀ {c : List Bool} {z : X}, usub T c = some (.leaf z) → c ≠ m → m ∉ ancE c :=
      fun hc hcm hmc => notb hc hcm ((mem_ancE_iff (ne_nil_of_usub hc)).mp hmc).1
    exact h m ⟨⟨fun h' => absurd h' (nb hb hne), fun h' => absurd h' (nb hb' hne')⟩,
      fun h' => nb hb hne (h'.mp hmm)⟩

omit [DecidableEq X] in
/- **The median of three distinct leaves is not a leaf.** -/
theorem med_not_leaf {T : UTree X} {b1 b2 b3 : List Bool} {x1 x2 x3 x : X}
    (hb1 : usub T b1 = some (.leaf x1)) (hb2 : usub T b2 = some (.leaf x2))
    (hb3 : usub T b3 = some (.leaf x3)) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (hm : usub T (med b1 b2 b3) = some (.leaf x)) : False := by
  have n1 := ne_nil_of_usub hb1
  have n2 := ne_nil_of_usub hb2
  have n3 := ne_nil_of_usub hb3
  have e23 : med b2 b3 b1 = med b1 b2 b3 := by
    rw [med_comm12 n2 n3 n1, med_comm23 n3 n2 n1, med_comm12 n3 n1 n2, med_comm23 n1 n3 n2]
  have e13 : med b1 b3 b2 = med b1 b2 b3 := med_comm23 n1 n3 n2
  by_cases k1 : b1 = med b1 b2 b3
  · have hb := btw_med12 n2 n3 n1
    rw [e23] at hb
    exact not_btw_leaf hm hb2 hb3 (fun h => h12 (k1.trans h.symm)) (fun h => h13 (k1.trans h.symm))
        hb
  · by_cases k2 : b2 = med b1 b2 b3
    · have hb := btw_med12 n1 n3 n2
      rw [e13] at hb
      exact not_btw_leaf hm hb1 hb3 k1 (fun h => h23 (k2.trans h.symm)) hb
    · exact not_btw_leaf hm hb1 hb2 k1 k2 (btw_med12 n1 n2 n3)

omit [DecidableEq X] in
/- Vertices at distance zero coincide. -/
theorem eq_of_edist_zero {T : UTree X} (hpos : ∀ w ∈ utreeEdgeLengths T, 0 < w) {a b : List Bool}
    {ta tb : RTree X} (ha : usub T a = some ta) (hb : usub T b = some tb) (h : edist T a b = 0) :
    a = b := by
  have hsub := pathE_subset_uaddrs ha hb
  have hempty : pathE a b = ∅ := by
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos' : 0 < uw T e := hpos _ (uw_mem (List.mem_toFinset.mp (hsub he)))
    have := Finset.single_le_sum (f := fun e => uw T e)
      (fun e he => (hpos _ (uw_mem (List.mem_toFinset.mp (hsub he)))).le) he
    unfold edist at h; linarith
  refine eq_of_ancE_eq (ne_nil_of_usub ha) (ne_nil_of_usub hb) ?_
  unfold pathE at hempty
  exact symmDiff_eq_bot.mp hempty

end geom

section embed

variable {n : ℕ} (ℓ : ℕ) (M : Finset (Fin n) → Prop) [DecidablePred M] (T₀ T₁ : UTree (Fin n))

/- The vertex map of the blow-up embedding: a cluster vertex goes to its image. -/
noncomputable def phi : BVert n → BVert n
  | .inl i => .inl i
  | .inr w => by
    classical
    exact if h : ∃ c ∈ CR ℓ M T₀, VertC ℓ M T₀ T₁ c w then vert T₁ (img ℓ M T₀ T₁ h.choose w)
      else .inr w

/- The kept edges, as graph edges of `T⁰`. -/
noncomputable def keptF : List (BVert n × BVert n × ℝ) := by
  classical
  exact ((uaddrs T₀).filter fun v => Kept ℓ M T₀ T₁ v).map (ent T₀)

variable {ℓ M T₀ T₁}

theorem uaddrs_props {T : UTree (Fin n)} {v : List Bool} (hv : v ∈ uaddrs T) :
    IsEdgeName v ∧ (usub T v).isSome := by
  simp only [uaddrs, List.mem_cons, List.mem_append, List.mem_map] at hv
  rcases hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact ⟨⟨by simp, by simp⟩, by simp [usub, rsub]⟩
  · obtain ⟨hq0, hqs⟩ := (mem_raddrs_iff _ _).mp hq
    exact ⟨⟨by simp, by simpa using hq0⟩, by simpa [usub] using hqs⟩
  · obtain ⟨hq0, hqs⟩ := (mem_raddrs_iff _ _).mp hq
    exact ⟨⟨by simp, by simp⟩, by simpa [usub] using hqs⟩

variable (hL₀ : ∀ x : Fin n, x ∈ T₀.labels) (hL₁ : ∀ x : Fin n, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup)

include hL₀ hL₁ hnd₀ in
/- **The vertex map on cluster vertices** is the image map. -/
theorem phi_vert (hℓ : 1 ≤ ℓ) {c w : List Bool} (hc : c ∈ CR ℓ M T₀)
    (h : VertC ℓ M T₀ T₁ c w) : phi ℓ M T₀ T₁ (vert T₀ w) = vert T₁ (img ℓ M T₀ T₁ c w) := by
  classical
  have hC := img_spec ℓ M T₀ T₁ h
  obtain ⟨w₁, hw⟩ := id h
  rcases hw with ⟨x, hx, rfl, -⟩ | ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, -⟩
  · rw [cand_leaf hL₀ hC]
    simp only [vert, usub_uaddr (hL₀ x), usub_uaddr (hL₁ x)]
    rfl
  · -- an internal vertex
    have hint : vert T₀ w = .inr w := by
      unfold vert
      rcases hu : usub T₀ w with _ | ⟨y⟩ | ⟨a, l, b, r⟩
      · rfl
      · exfalso
        have := usub_isSome_of_prefix h1 (by simp) (by rw [usub_uaddr (hL₀ a1)]; rfl)
        rw [usub_leaf_append hu (by simp)] at this; simp at this
      · rfl
    rw [hint]
    simp only [phi]
    have hex : ∃ c ∈ CR ℓ M T₀, VertC ℓ M T₀ T₁ c w := ⟨c, hc, h⟩
    rw [dite_eq_left hex]
    rw [vertC_unique hL₀ hnd₀ hℓ hex.choose_spec.1 hc hex.choose_spec.2 h]

include hL₀ hL₁ in
/- The image of an internal cluster vertex is the median of three distinct cluster leaves, an
internal vertex of `T#`. -/
theorem img_internal {c w : List Bool} (h : VertC ℓ M T₀ T₁ c w)
    (hw : ∀ i, usub T₀ w ≠ some (.leaf i)) :
    (∃ b1 ∈ Scl ℓ M T₀ c, ∃ b2 ∈ Scl ℓ M T₀ c, ∃ b3 ∈ Scl ℓ M T₀ c, b1 ≠ b2 ∧ b1 ≠ b3 ∧
      b2 ≠ b3 ∧ img ℓ M T₀ T₁ c w = med (uaddr T₁ b1) (uaddr T₁ b2) (uaddr T₁ b3)) ∧
    vert T₁ (img ℓ M T₀ T₁ c w) = .inr (img ℓ M T₀ T₁ c w) := by
  have hC := img_spec ℓ M T₀ T₁ h
  have hval := (hC.valid hL₀ hL₁).2
  rcases hC with ⟨x, -, hx, -⟩ | ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, he⟩
  · exact absurd (hx ▸ usub_uaddr (hL₀ x)) (hw x)
  · have d12 : a1 ≠ a2 := by
      rintro rfl; have := prefix_singleton_eq h1 h2; simp at this
    have d13 : a1 ≠ a3 := by
      rintro rfl; exact h3 ((List.prefix_append _ _).trans h1)
    have d23 : a2 ≠ a3 := by
      rintro rfl; exact h3 ((List.prefix_append _ _).trans h2)
    refine ⟨⟨a1, ha1, a2, ha2, a3, ha3, d12, d13, d23, he⟩, ?_⟩
    have ne : ∀ {a b : Fin n}, a ≠ b → uaddr T₁ a ≠ uaddr T₁ b := fun hab h' =>
      hab (uaddr_inj (hL₁ _) (hL₁ _) h')
    unfold vert
    rcases hu : usub T₁ (img ℓ M T₀ T₁ c w) with _ | ⟨y⟩ | ⟨a, l, b, r⟩
    · rw [hu] at hval
    · exfalso
      rw [he] at hu
      exact med_not_leaf (usub_uaddr (hL₁ a1)) (usub_uaddr (hL₁ a2)) (usub_uaddr (hL₁ a3))
        (ne d12) (ne d13) (ne d23) hu
    · rfl

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)

include hL₀ hL₁ hnd₀ in
/- The points of the embedding's domain: leaves, and internal ends of kept edges. -/
theorem phi_cases (hℓ : 3 ≤ ℓ) {p : BVert n}
    (hp : p ∈ Set.range Sum.inl ∪ edgeVerts (keptF ℓ M T₀ T₁)) :
    (∃ i, p = .inl i ∧ phi ℓ M T₀ T₁ p = .inl i) ∨
      ∃ v ∈ uaddrs T₀, Kept ℓ M T₀ T₁ v ∧ ∃ w, (w = par v ∨ w = v) ∧ p = .inr w ∧
        (∀ i, usub T₀ w ≠ some (.leaf i)) ∧
        phi ℓ M T₀ T₁ p = .inr (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w) := by
  classical
  rcases hp with ⟨i, rfl⟩ | ⟨e, he, hpe⟩
  · exact Or.inl ⟨i, rfl, rfl⟩
  · simp only [keptF, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨v, ⟨hv, hk⟩, rfl⟩ := he
    obtain ⟨-, hp', hvv⟩ := cl_spec ℓ M T₀ T₁ hk.1
    have hcR := (cl_spec ℓ M T₀ T₁ hk.1).1
    have gen : ∀ w, (w = par v ∨ w = v) → VertC ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w →
        p = vert T₀ w → (∃ i, p = .inl i ∧ phi ℓ M T₀ T₁ p = .inl i) ∨
          ∃ v ∈ uaddrs T₀, Kept ℓ M T₀ T₁ v ∧ ∃ w, (w = par v ∨ w = v) ∧ p = .inr w ∧
            (∀ i, usub T₀ w ≠ some (.leaf i)) ∧
            phi ℓ M T₀ T₁ p = .inr (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w) := by
      intro w hw hV hpw
      have hphi := phi_vert hL₀ hL₁ hnd₀ (by omega) hcR hV
      by_cases hl : ∃ i, usub T₀ w = some (.leaf i)
      · obtain ⟨i, hi⟩ := hl
        left
        have : vert T₀ w = .inl i := by simp [vert, hi]
        refine ⟨i, hpw.trans this, ?_⟩
        rw [hpw, this]; rfl
      · push Not at hl
        right
        have hint : vert T₀ w = .inr w := by
          unfold vert
          rcases hu : usub T₀ w with _ | ⟨y⟩ | ⟨a, l, b, r⟩
          · rfl
          · exact absurd hu (hl y)
          · rfl
        refine ⟨v, hv, hk, w, hw, hpw.trans hint, hl, ?_⟩
        rw [hpw, hphi, (img_internal hL₀ hL₁ hV hl).2]
    rcases hpe with h | h
    · exact gen (par v) (Or.inl rfl) hp' h
    · exact gen v (Or.inr rfl) hvv h

include hL₀ hL₁ hnd₀ hpos₀ hpos₁ in
/- **Images of internal ends of kept edges are distinct.** -/
theorem img_inj (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v v' w w' : List Bool} (hv : v ∈ uaddrs T₀) (hv' : v' ∈ uaddrs T₀)
    (hk : Kept ℓ M T₀ T₁ v) (hk' : Kept ℓ M T₀ T₁ v') (hw : w = par v ∨ w = v)
    (hw' : w' = par v' ∨ w' = v') (hint : ∀ i, usub T₀ w ≠ some (.leaf i))
    (hint' : ∀ i, usub T₀ w' ≠ some (.leaf i))
    (h : img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w = img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v') w') : w = w' := by
  classical
  obtain ⟨hcR, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hk.1
  obtain ⟨hcR', hp', hvv'⟩ := cl_spec ℓ M T₀ T₁ hk'.1
  have hV : VertC ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w := by rcases hw with rfl | rfl <;> assumption
  have hV' : VertC ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v') w' := by rcases hw' with rfl | rfl <;> assumption
  have hE := (uaddrs_props hv).1
  by_cases hcc : cl ℓ M T₀ T₁ v = cl ℓ M T₀ T₁ v'
  · rw [← hcc] at h hV'
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hcR
    have hM := scl_match ℓ M hL₀ hnd₀ hℓ hMM a
    rw [ha] at hM
    have C := img_spec ℓ M T₀ T₁ hV
    have C' := img_spec ℓ M T₀ T₁ hV'
    have iso := C.vdist hpos₀ hpos₁ hL₀ hL₁ hM C'
    rw [h, edist_self] at iso
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (C.valid hL₀ hL₁).1
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (C'.valid hL₀ hL₁).1
    exact eq_of_edist_zero hpos₀ ht ht' iso.symm
  · exfalso
    obtain ⟨⟨b1, hb1, b2, hb2, b3, hb3, d12, d13, d23, hmed⟩, -⟩ := img_internal hL₀ hL₁ hV' hint'
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hk.2.2
    have Cp := img_spec ℓ M T₀ T₁ hp
    have Cv := img_spec ℓ M T₀ T₁ hvv
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (Cp.valid hL₀ hL₁).2
    obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Cv.valid hL₀ hL₁).2
    -- the edge `f` joins the image of `w` to the image of the other end
    obtain ⟨m', tm', hm', hpath⟩ : ∃ m' tm', usub T₁ m' = some tm' ∧
        pathE (img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) w) m' = {f} := by
      unfold Pimg at hf
      rcases hw with rfl | rfl
      · exact ⟨_, tv, htv, hf⟩
      · exact ⟨_, tp, htp, by unfold pathE at hf ⊢; rw [symmDiff_comm]; exact hf⟩
    rw [h, hmed] at hpath
    have hm : usub T₁ (med (uaddr T₁ b1) (uaddr T₁ b2) (uaddr T₁ b3)) =
        some (Option.get _ (usub_med_isSome (by rw [usub_uaddr (hL₁ b1)]; rfl)
          (by rw [usub_uaddr (hL₁ b2)]; rfl) (c := uaddr T₁ b3) (T := T₁))) := by simp
    have ne : ∀ {a b : Fin n}, a ≠ b → uaddr T₁ a ≠ uaddr T₁ b := fun hab h' =>
      hab (uaddr_inj (hL₁ _) (hL₁ _) h')
    have hsep := med_edge_sep (usub_uaddr (hL₁ b1)) (usub_uaddr (hL₁ b2)) (usub_uaddr (hL₁ b3))
      (ne d12) (ne d13) (ne d23) hm hm' hpath
    have hS : Sep₁ T₁ f (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v')) := by
      have two : ∀ {a b : Fin n}, a ∈ Scl ℓ M T₀ (cl ℓ M T₀ T₁ v') →
          b ∈ Scl ℓ M T₀ (cl ℓ M T₀ T₁ v') → ¬(f ∈ ancE (uaddr T₁ a) ↔ f ∈ ancE (uaddr T₁ b)) →
          Sep₁ T₁ f (Scl ℓ M T₀ (cl ℓ M T₀ T₁ v')) := by
        intro a b ha hb hab
        by_cases hfa : f ∈ ancE (uaddr T₁ a)
        · exact ⟨a, ha, b, hb, hfa, fun h' => hab ⟨fun _ => h', fun _ => hfa⟩⟩
        · exact ⟨b, hb, a, ha, by by_contra h'; exact hab ⟨fun h'' => absurd h'' hfa,
            fun h'' => absurd h'' h'⟩, hfa⟩
      rcases hsep with k | k | k
      · exact two hb1 hb2 k
      · exact two hb1 hb3 k
      · exact two hb2 hb3 k
    apply hk.2.1
    obtain ⟨x, hx, hvx⟩ := vertC_below (T₁ := T₁) hvv
    have hfP : f ∈ Pimg ℓ M T₀ T₁ v := by rw [hf]; exact Finset.mem_singleton_self f
    have hR := pimg_realizes hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hMM hE hk.1 hfP
    simp only [Opairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hcR, mem_vset (hL₀ x) hvx⟩, vertC_canon hE hp hvv, f, hR, _, hcR', Ne.symm hcc,
      hS⟩

include hL₀ hL₁ hnd₀ hpos₀ hpos₁ in
/- **A kept edge maps to an edge of `T#` of the same length.** -/
theorem kept_edge (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {v : List Bool} (hv : v ∈ uaddrs T₀) (hk : Kept ℓ M T₀ T₁ v) :
    (phi ℓ M T₀ T₁ (ent T₀ v).1, phi ℓ M T₀ T₁ (ent T₀ v).2.1, (ent T₀ v).2.2) ∈ uEdgesG T₁ ∨
      (phi ℓ M T₀ T₁ (ent T₀ v).2.1, phi ℓ M T₀ T₁ (ent T₀ v).1, (ent T₀ v).2.2) ∈
        uEdgesG T₁ := by
  obtain ⟨hcR, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hk.1
  have hE := (uaddrs_props hv).1
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hcR
  have hM := scl_match ℓ M hL₀ hnd₀ hℓ hMM a
  rw [ha] at hM
  have Cp := img_spec ℓ M T₀ T₁ hp
  have Cv := img_spec ℓ M T₀ T₁ hvv
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (Cp.valid hL₀ hL₁).2
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Cv.valid hL₀ hL₁).2
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hk.2.2
  unfold Pimg at hf
  set p₁ := img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) (par v)
  set v₁ := img ℓ M T₀ T₁ (cl ℓ M T₀ T₁ v) v
  have hfU : f ∈ uaddrs T₁ := List.mem_toFinset.mp (pathE_subset_uaddrs htp htv
    (by rw [hf]; exact Finset.mem_singleton_self f))
  have hent : ent T₁ f ∈ uEdgesG T₁ := by
    rw [uEdgesG_eq_map]; exact List.mem_map_of_mem hfU
  -- the lengths agree
  have hlen : uw T₁ f = uw T₀ v := by
    have e1 : edist T₁ p₁ v₁ = uw T₁ f := by unfold edist; rw [hf, Finset.sum_singleton]
    have e0 : edist T₀ (par v) v = uw T₀ v := by
      unfold edist; rw [pathE_par hE, Finset.sum_singleton]
    rw [← e1, ← e0, Cp.vdist hpos₀ hpos₁ hL₀ hL₁ hM Cv]
  have hφp : phi ℓ M T₀ T₁ (ent T₀ v).1 = vert T₁ p₁ := phi_vert hL₀ hL₁ hnd₀ (by omega) hcR hp
  have hφv : phi ℓ M T₀ T₁ (ent T₀ v).2.1 = vert T₁ v₁ := phi_vert hL₀ hL₁ hnd₀ (by omega) hcR hvv
  have hw : (ent T₀ v).2.2 = uw T₀ v := rfl
  rw [hφp, hφv, hw, ← hlen]
  rcases adjacent (ne_nil_of_usub htp) (ne_nil_of_usub htv) hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; exact hent
  · right; rw [h1, h2]; exact hent

include hL₀ hL₁ hnd₀ hpos₀ hpos₁ in
/- **The blow-up embedding**: `T#` arises from `T⁰` by a blow-up of the number of edges that
are not kept. -/
theorem blowupLE_kept (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) :
    open scoped Classical in
    BlowupLE T₀ T₁ ((uaddrs T₀).filter fun v => ¬Kept ℓ M T₀ T₁ v).length := by
  classical
  refine ⟨keptF ℓ M T₀ T₁, phi ℓ M T₀ T₁, ?_, ?_, fun i => rfl, ?_, ?_⟩
  · rw [uEdgesG_eq_map]; exact List.filter_sublist.map _
  · rw [uEdgesG_eq_map, List.length_map, keptF, List.length_map]
    rw [List.length_eq_length_filter_add (fun v => decide (Kept ℓ M T₀ T₁ v)) (l := uaddrs T₀)]
    congr 1
  · intro p hp q hq hpq
    rcases phi_cases hL₀ hL₁ hnd₀ hℓ hp with ⟨i, rfl, hi⟩ | ⟨v, hv, hk, w, hw, rfl, hint, hφ⟩ <;>
      rcases phi_cases hL₀ hL₁ hnd₀ hℓ hq with ⟨j, rfl, hj⟩ |
          ⟨v', hv', hk', w', hw', rfl, hint', hφ'⟩
    · rw [hi, hj] at hpq; exact hpq
    · rw [hi, hφ'] at hpq; cases hpq
    · rw [hφ, hj] at hpq; cases hpq
    · rw [hφ, hφ'] at hpq
      rw [img_inj hL₀ hL₁ hnd₀ hpos₀ hpos₁ hℓ hMM hv hv' hk hk' hw hw' hint hint'
        (Sum.inr.inj hpq)]
  · intro e he
    simp only [keptF, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨v, ⟨hv, hk⟩, rfl⟩ := he
    exact kept_edge hL₀ hL₁ hnd₀ hpos₀ hpos₁ hℓ hMM hv hk

open scoped Classical in
include hL₀ hL₁ hnd₀ hpos₀ hpos₁ in
/- **Counting the edges that are not kept**: at most twice the non-candidate edges and twice
the overlap set, when `T#` has at most as many edges as `T⁰`. -/
theorem card_notKept (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hE : (uaddrs T₁).length ≤ (uaddrs T₀).length) :
    ((uaddrs T₀).filter fun v => ¬Kept ℓ M T₀ T₁ v).length ≤
      2 * ((uaddrs T₀).filter fun v => ¬CandE ℓ M T₀ T₁ v).length +
        2 * (Opairs ℓ M T₀ T₁).card := by
  set E := (uaddrs T₀).toFinset
  set E₁ := (uaddrs T₁).toFinset
  have e1 : ((uaddrs T₀).filter fun v => ¬Kept ℓ M T₀ T₁ v).length =
      (E.filter fun v => ¬Kept ℓ M T₀ T₁ v).card := by
    rw [← List.toFinset_card_of_nodup ((uaddrs_nodup T₀).filter _), List.toFinset_filter]
    simp [E]
  have e2 : ((uaddrs T₀).filter fun v => ¬CandE ℓ M T₀ T₁ v).length =
      (E.filter fun v => ¬CandE ℓ M T₀ T₁ v).card := by
    rw [← List.toFinset_card_of_nodup ((uaddrs_nodup T₀).filter _), List.toFinset_filter]
    simp [E]
  rw [e1, e2]
  have hEc : E₁.card ≤ E.card := by
    rw [List.toFinset_card_of_nodup (uaddrs_nodup T₁), List.toFinset_card_of_nodup
        (uaddrs_nodup T₀)]
    exact hE
  set C := E.filter (CandE ℓ M T₀ T₁)
  set O' := C.filter fun v => (cl ℓ M T₀ T₁ v, v) ∈ Opairs ℓ M T₀ T₁
  set G := C.filter fun v => (cl ℓ M T₀ T₁ v, v) ∉ Opairs ℓ M T₀ T₁
  set G₂ := G.filter fun v => (Pimg ℓ M T₀ T₁ v).card ≠ 1
  have hEv : ∀ v ∈ E, IsEdgeName v := fun v hv => (uaddrs_props (List.mem_toFinset.mp hv)).1
  -- the edges not kept
  have hNK : E.filter (fun v => ¬Kept ℓ M T₀ T₁ v) ⊆
      (E.filter fun v => ¬CandE ℓ M T₀ T₁ v) ∪ O' ∪ G₂ := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    obtain ⟨hvE, hk⟩ := hv
    simp only [Finset.mem_union, Finset.mem_filter, O', G₂, G, C]
    by_cases hc : CandE ℓ M T₀ T₁ v
    · by_cases hO : (cl ℓ M T₀ T₁ v, v) ∈ Opairs ℓ M T₀ T₁
      · exact Or.inl (Or.inr ⟨⟨hvE, hc⟩, hO⟩)
      · exact Or.inr ⟨⟨⟨hvE, hc⟩, hO⟩, fun h1 => hk ⟨hc, hO, h1⟩⟩
    · exact Or.inl (Or.inl ⟨hvE, hc⟩)
  have h1 := (Finset.card_le_card hNK).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- the image paths of `G` are disjoint subsets of the edges of `T#`
  have hsub : G.biUnion (Pimg ℓ M T₀ T₁) ⊆ E₁ := by
    intro f hf
    obtain ⟨v, hv, hfv⟩ := Finset.mem_biUnion.mp hf
    simp only [G, C, Finset.mem_filter] at hv
    obtain ⟨⟨hvE, hc⟩, -⟩ := hv
    obtain ⟨-, hp, hvv⟩ := cl_spec ℓ M T₀ T₁ hc
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp ((img_spec ℓ M T₀ T₁ hp).valid hL₀ hL₁).2
    obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp ((img_spec ℓ M T₀ T₁ hvv).valid hL₀ hL₁).2
    exact pathE_subset_uaddrs htp htv hfv
  have hdisj : (G : Set (List Bool)).PairwiseDisjoint (Pimg ℓ M T₀ T₁) := by
    intro v hv v' hv' hne
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, G, C, Finset.mem_filter] at hv hv'
    exact pimg_disjoint hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hMM (hEv v hv.1.1) (hEv v' hv'.1.1) hne hv.1.2
      hv'.1.2 hv.2
  have hsum : G.card + G₂.card ≤ E₁.card := by
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_biUnion hdisj]
    rw [← Finset.card_filter_add_card_filter_not (s := G)
      (fun v => (Pimg ℓ M T₀ T₁ v).card ≠ 1)]
    rw [← Finset.sum_filter_add_sum_filter_not G (fun v => (Pimg ℓ M T₀ T₁ v).card ≠ 1)]
    have k1 : ∀ v ∈ G, 1 ≤ (Pimg ℓ M T₀ T₁ v).card := fun v hv => by
      simp only [G, C, Finset.mem_filter] at hv
      exact Finset.card_pos.mpr
          (pimg_nonempty hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hMM (hEv v hv.1.1) hv.1.2)
    have s1 : 2 * G₂.card ≤ ∑ v ∈ G.filter (fun v => (Pimg ℓ M T₀ T₁ v).card ≠ 1),
        (Pimg ℓ M T₀ T₁ v).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      have := k1 v (Finset.mem_filter.mp hv).1
      have := (Finset.mem_filter.mp hv).2
      omega
    have s2 : (G.filter (fun v => ¬(Pimg ℓ M T₀ T₁ v).card ≠ 1)).card ≤
        ∑ v ∈ G.filter (fun v => ¬(Pimg ℓ M T₀ T₁ v).card ≠ 1), (Pimg ℓ M T₀ T₁ v).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v hv => k1 v (Finset.mem_filter.mp hv).1
    simp only [G₂] at s1 ⊢
    omega
  -- the overlap edges inject into the overlap set
  have hO' : O'.card ≤ (Opairs ℓ M T₀ T₁).card := by
    refine le_trans (le_of_eq (Finset.card_image_of_injective O' (f := fun v =>
      (cl ℓ M T₀ T₁ v, v)) (fun a b h => (Prod.mk.inj h).2)).symm) (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2
  have hCG : O'.card + G.card = C.card := Finset.card_filter_add_card_filter_not _
  have hEC : (E.filter fun v => ¬CandE ℓ M T₀ T₁ v).card + C.card = E.card := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  omega

end embed

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
