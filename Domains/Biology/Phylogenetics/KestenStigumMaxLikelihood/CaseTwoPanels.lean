/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Useful

/-!
# Panels from useful overlap pairs

Each useful overlap pair and each of its realizing edges shared with another cluster give a good
panel near the pair, paired with the useful pair of the next cluster crossing that edge.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

section cyc

variable {α : Type*} [DecidableEq α]

/- The cyclic successor in a list. -/
def cyc (l : List α) (x : α) : α := l.getD ((l.idxOf x + 1) % l.length) x

theorem cyc_eq {l : List α} {x : α} (hx : x ∈ l) :
    cyc l x = l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_mem hx)) := by
  unfold cyc
  have h := Nat.mod_lt (l.idxOf x + 1) (List.length_pos_of_mem hx)
  simp [List.getD, List.getElem?_eq_getElem h]

theorem cyc_mem {l : List α} {x : α} (hx : x ∈ l) : cyc l x ∈ l := by
  rw [cyc_eq hx]; exact List.getElem_mem _

theorem cyc_ne {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l) (h2 : 2 ≤ l.length) :
    cyc l x ≠ x := by
  intro h
  have hi := List.idxOf_lt_length_iff.mpr hx
  rw [cyc_eq hx] at h
  conv_rhs at h => rw [← List.getElem_idxOf hi]
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  rcases Nat.lt_or_ge (l.idxOf x + 1) l.length with k | k
  · rw [Nat.mod_eq_of_lt k] at this; omega
  · have e : l.idxOf x + 1 = l.length := by omega
    rw [e, Nat.mod_self] at this; omega

theorem cyc_inj {l : List α} (hnd : l.Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h : cyc l x = cyc l y) : x = y := by
  have hix := List.idxOf_lt_length_iff.mpr hx
  have hiy := List.idxOf_lt_length_iff.mpr hy
  rw [cyc_eq hx, cyc_eq hy] at h
  have e := (List.Nodup.getElem_inj_iff hnd).mp h
  have e2 : l.idxOf x = l.idxOf y := by
    rcases Nat.lt_or_ge (l.idxOf x + 1) l.length with k | k <;>
      rcases Nat.lt_or_ge (l.idxOf y + 1) l.length with k' | k'
    · rw [Nat.mod_eq_of_lt k, Nat.mod_eq_of_lt k'] at e; omega
    · have : l.idxOf y + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt k, this, Nat.mod_self] at e; omega
    · have : l.idxOf x + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt k', this, Nat.mod_self] at e; omega
    · omega
  rw [← List.getElem_idxOf hix, ← List.getElem_idxOf hiy]
  simp only [e2]

end cyc

variable {X : Type*} [DecidableEq X]

/- An edge on the path between two vertices lies between them. -/
theorem btw_of_mem_pathE {a b f : List Bool} (ha : a ≠ []) (hb : b ≠ []) (hf0 : f ≠ [])
    (hf1 : f ≠ [false]) (h : f ∈ pathE a b) : btw a f b := by
  intro e ⟨hab, hfa⟩
  have he : ∀ {u : List Bool}, u ≠ [] → (e ∈ ancE u → e <+: u ∧ e ≠ [] ∧ e ≠ [false]) :=
    fun hu h => (mem_ancE_iff hu).mp h
  have hfmem : ∀ {u : List Bool}, u ≠ [] → (f ∈ ancE u ↔ f <+: u) := fun hu =>
    mem_ancE_iff_prefix hf0 hf1 hu
  rcases Finset.mem_symmDiff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `a` below `f`, `b` not
    rw [hfmem ha] at h1; rw [hfmem hb] at h2
    by_cases hea : e ∈ ancE a
    · obtain ⟨hp, he0, he1⟩ := he ha hea
      have heb := hab.mp hea
      obtain ⟨hp', -, -⟩ := he hb heb
      have hef : e ∈ ancE f := by
        rcases prefix_or_prefix hp h1 with k | k
        · exact (mem_ancE_iff hf0).mpr ⟨k, he0, he1⟩
        · exact absurd (k.trans hp') h2
      exact hfa ⟨fun _ => hea, fun _ => hef⟩
    · have heb : e ∉ ancE b := fun k => hea (hab.mpr k)
      have hef : e ∉ ancE f := fun k => by
        obtain ⟨hp, he0, he1⟩ := (mem_ancE_iff hf0).mp k
        exact hea ((mem_ancE_iff ha).mpr ⟨hp.trans h1, he0, he1⟩)
      exact hfa ⟨fun k => absurd k hef, fun k => absurd k hea⟩
  · rw [hfmem hb] at h1; rw [hfmem ha] at h2
    by_cases heb : e ∈ ancE b
    · obtain ⟨hp, he0, he1⟩ := he hb heb
      have hea := hab.mpr heb
      obtain ⟨hp', -, -⟩ := he ha hea
      have hef : e ∈ ancE f := by
        rcases prefix_or_prefix hp h1 with k | k
        · exact (mem_ancE_iff hf0).mpr ⟨k, he0, he1⟩
        · exact absurd (k.trans hp') h2
      exact hfa ⟨fun _ => hea, fun _ => hef⟩
    · have hea : e ∉ ancE a := fun k => heb (hab.mp k)
      have hef : e ∉ ancE f := fun k => by
        obtain ⟨hp, he0, he1⟩ := (mem_ancE_iff hf0).mp k
        exact heb ((mem_ancE_iff hb).mpr ⟨hp.trans h1, he0, he1⟩)
      exact hfa ⟨fun k => absurd k hef, fun k => absurd k hea⟩

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] {T₀ T₁ : UTree X}

theorem CleanPiece.mono {S S' : Finset X} (h : CleanPiece ℓ M T₀ T₁ S) (hS : S' ⊆ S) :
    CleanPiece ℓ M T₀ T₁ S' := by
  obtain ⟨c, hc, hSc, hcl⟩ := h
  exact ⟨c, hc, hS.trans hSc, fun e he c' hc' hne => hcl e (he.mono hS) c' hc' hne⟩

variable (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hL₀ hL₁ in
/- **Images of candidates for clean leaf sets of different clusters differ.** -/
theorem cand_cleanPiece_unique {c c' : List Bool} {S S' : Finset X}
    (hS : CleanPiece ℓ M T₀ T₁ S) (hSc : S ⊆ Scl ℓ M T₀ c) (hc' : c' ∈ CR ℓ M T₀)
    (hS' : S' ⊆ Scl ℓ M T₀ c') (hne : c' ≠ c) {v v' x : List Bool}
    (h : Cand T₀ T₁ S v x) (h' : Cand T₀ T₁ S' v' x) : False := by
  obtain ⟨c₀, hc₀, hSc₀, hcl⟩ := hS
  have hc0 : c₀ = c := scl_eq_of_sub ℓ M (cand_nonempty h) hSc hSc₀
  subst hc0
  have sclc : ∀ {c a}, a ∈ Scl ℓ M T₀ c → croot ℓ M T₀ a = c := fun ha =>
    (Finset.mem_filter.mp ha).2
  obtain ⟨tx, htx⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  rcases h with ⟨a, ha, rfl, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, h3, hx⟩ <;>
    rcases h' with ⟨a', ha', -, hx'⟩ | ⟨b1, hb1, b2, hb2, w', hw', k1, k2, k3, hx'⟩
  · have := uaddr_inj (hL₁ _) (hL₁ _) hx'
    subst this
    exact hne ((sclc (hS' ha')).symm.trans (sclc (hSc₀ ha)))
  · have := (cand_branch_sep hL₁ hb1 hb2 hw' (cand_distinct k1 k2 k3) hx' htx).1 a
    exact this (by rw [usub_uaddr (hL₁ a)] at htx; exact (Option.some.inj htx).symm)
  · subst hx'
    exact (cand_branch_sep hL₁ ha1 ha2 hw (cand_distinct h1 h2 h3) hx htx).1 a'
      (by rw [usub_uaddr (hL₁ a')] at htx; exact (Option.some.inj htx).symm)
  · obtain ⟨nl, sepc⟩ := cand_branch_sep hL₁ ha1 ha2 hw (cand_distinct h1 h2 h3) hx htx
    obtain ⟨-, sepc'⟩ := cand_branch_sep hL₁ hb1 hb2 hw' (cand_distinct k1 k2 k3) hx' htx
    rcases tx with z | ⟨p, l, q, r⟩
    · exact nl z rfl
    · have hx0 : x ≠ [] := by rintro rfl; simp [usub] at htx
      have hm' : usub T₁ (x ++ [false]) = some l := by
        rw [usub_append hx0, htx]; simp [rsub]
      have hf := pathE_child_eq hx0 false
      exact hcl _ (sepc _ l hm' _ hf) c' hc' hne ((sepc' _ l hm' _ hf).mono hS')

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
  {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
  (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)

include hL₀ hnd₀ in
/- Witnesses of a good overlap pair, below and beside its vertex. -/
theorem good_wits (hℓ : 3 ≤ ℓ) (C : ℕ) {o : List Bool × List Bool}
    (hg : Good ℓ M T₀ T₁ C o) (hL₁ : ∀ x : X, x ∈ T₁.labels) :
    ∃ y Sy y₁ Y z Sz z₁ Z, IsWit ℓ M T₀ T₁ o.1 y Sy y₁ Y ∧ IsWit ℓ M T₀ T₁ o.1 z Sz z₁ Z ∧
      o.2 <+: y ∧ gdist y o.2 ≤ C + 2 * ℓ + 1 ∧ ¬o.2 <+: z ∧ ¬z <+: o.2 ∧
      gdist z o.2 ≤ C + 3 * ℓ + 2 := by
  obtain ⟨⟨u, hu, hvu, hul, hcl⟩, ⟨u', hu', hn1, hn2, hgd, hcl'⟩⟩ := hg
  obtain ⟨y, Sy, y₁, Y, huy, hyl, wy⟩ := exists_wit ℓ M hL₀ hnd₀ hL₁ (by omega) hu hcl
  obtain ⟨z, Sz, z₁, Z, huz, hzl, wz⟩ := exists_wit ℓ M hL₀ hnd₀ hL₁ (by omega) hu' hcl'
  refine ⟨y, Sy, y₁, Y, z, Sz, z₁, Z, wy, wz, hvu.trans huy, ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [gdist_comm]; have := gdist_prefix_le (hvu.trans huy); omega
  · rcases prefix_or_prefix h huz with k | k
    · exact hn1 k
    · exact hn2 (k.trans (List.prefix_refl _))
  · exact hn2 (huz.trans h)
  · have t1 := gdist_triangle z u' o.2
    have t2 := gdist_prefix_le huz
    rw [gdist_comm] at t2
    omega

theorem iff_aux1 {A B A' B' : Prop} (h1 : ¬(A ↔ B)) (h2 : ¬(A' ↔ B')) (h3 : A ↔ A') :
    B ↔ B' := by
  by_cases a : A <;> by_cases b : B <;> by_cases a' : A' <;> by_cases b' : B' <;> simp_all

theorem iff_aux2 {A B A' B' : Prop} (h1 : ¬(A ↔ B)) (h2 : ¬(A' ↔ B')) (h3 : ¬(A ↔ A')) :
    (A ↔ B') ∧ (B ↔ A') := by
  by_cases a : A <;> by_cases b : B <;> by_cases a' : A' <;> by_cases b' : B' <;> simp_all

/- The image of a witness lies on the side of the leaves below it. -/
theorem wit_side {c y v f : List Bool} {S : Finset X} {y₁ : List Bool} {Y : RTreeU X}
    (w : IsWit ℓ M T₀ T₁ c y S y₁ Y) (hR : Realizes T₀ T₁ (Scl ℓ M T₀ c) v f)
    (hin : v <+: y ∨ (¬v <+: y ∧ ¬y <+: v)) :
    ∃ a ∈ piece ℓ M T₀ c y, f ∈ ancE y₁ ↔ f ∈ ancE (uaddr T₁ a) := by
  obtain ⟨-, -, -, -, -, -, a1, ha1, a2, ha2, hs⟩ := w
  refine ⟨a1, ha1, hs f ?_⟩
  have h1 := (mem_piece ℓ M).mp ha1
  have h2 := (mem_piece ℓ M).mp ha2
  refine (hR a1 h1.1 a2 h2.1).mp ?_
  rcases hin with hvy | ⟨n1, n2⟩
  · exact ⟨fun _ => hvy.trans h2.2, fun _ => hvy.trans h1.2⟩
  · have out : ∀ {b : X}, y <+: uaddr T₀ b → ¬v <+: uaddr T₀ b := fun hb hv => by
      rcases prefix_or_prefix hv hb with k | k
      · exact n1 k
      · exact n2 k
    exact ⟨fun h => absurd h (out h1.2), fun h => absurd h (out h2.2)⟩

include hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hf hfg₀ in
/- **A good panel from two good overlap pairs of different clusters sharing a realizing
edge** (the counterpart, for overlap pairs and clean witnesses, of the source's §5.6, steps 3–5). -/
theorem pair_panel (hℓ : 3 ≤ ℓ) (C : ℕ) {o o' : List Bool × List Bool}
    (hg : Good ℓ M T₀ T₁ C o) (hg' : Good ℓ M T₀ T₁ C o') (hc : o.1 ∈ CR ℓ M T₀)
    (hc' : o'.1 ∈ CR ℓ M T₀) (hne : o.1 ≠ o'.1) {e : List Bool}
    (he : Real ℓ M T₀ T₁ o e) (he' : Real ℓ M T₀ T₁ o' e) :
    ∃ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      ∃ S SZ, PanelIn ℓ M R S SZ ∧ CleanPiece ℓ M T₀ T₁ S ∧ CleanPiece ℓ M T₀ T₁ SZ ∧
        S ⊆ Scl ℓ M T₀ o.1 ∧ SZ ⊆ Scl ℓ M T₀ o'.1 ∧
        gdist R.y₀ o.2 ≤ C + 5 * ℓ + 3 ∧ gdist R.z₀ o'.2 ≤ C + 5 * ℓ + 3 ∧
        edist T₁ R.y₁ R.z₁ ≤ g * (4 * C + 16 * ℓ + 10) := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  have hg0 : 0 ≤ g := by have := hfg₀ T₀.len List.mem_cons_self; linarith
  obtain ⟨y, Sy, y₁, Y, z, Sz, z₁, Z, wy, wz, hvy, hyd, hz1, hz2, hzd⟩ :=
    good_wits ℓ M hL₀ hnd₀ hℓ C hg hL₁
  obtain ⟨y', Sy', y₁', Y', z', Sz', z₁', Z', wy', wz', hvy', hyd', hz1', hz2', hzd'⟩ :=
    good_wits ℓ M hL₀ hnd₀ hℓ C hg' hL₁
  obtain ⟨a, ha, sa⟩ := wit_side ℓ M wy he.2 (Or.inl hvy)
  obtain ⟨b, hb, sb⟩ := wit_side ℓ M wz he.2 (Or.inr ⟨hz1, hz2⟩)
  obtain ⟨a', ha', sa'⟩ := wit_side ℓ M wy' he'.2 (Or.inl hvy')
  obtain ⟨b', hb', sb'⟩ := wit_side ℓ M wz' he'.2 (Or.inr ⟨hz1', hz2'⟩)
  have sep2 : ∀ {c v z : List Bool} {a b : X}, Realizes T₀ T₁ (Scl ℓ M T₀ c) v e →
      a ∈ piece ℓ M T₀ c v → b ∈ piece ℓ M T₀ c z → ¬v <+: z → ¬z <+: v →
      ¬(e ∈ ancE (uaddr T₁ a) ↔ e ∈ ancE (uaddr T₁ b)) := by
    intro c v z a b hR ha hb n1 n2 h
    have h1 := (mem_piece ℓ M).mp ha
    have h2 := (mem_piece ℓ M).mp hb
    have := ((hR a h1.1 b h2.1).mpr h).mp h1.2
    rcases prefix_or_prefix this h2.2 with k | k
    · exact n1 k
    · exact n2 k
  have hab := sep2 he.2 (piece_mono ℓ M hvy ha) hb hz1 hz2
  have hab' := sep2 he'.2 (piece_mono ℓ M hvy' ha') hb' hz1' hz2'
  have hyz : ¬(e ∈ ancE y₁ ↔ e ∈ ancE z₁) := fun h => hab (sa.symm.trans (h.trans sb))
  have hyz' : ¬(e ∈ ancE y₁' ↔ e ∈ ancE z₁') := fun h => hab' (sa'.symm.trans (h.trans sb'))
  -- vertices and distances
  have valid₀ : ∀ {c p : List Bool} {S : Finset X} {p₁ : List Bool} {P : RTreeU X},
      IsWit ℓ M T₀ T₁ c p S p₁ P → ∃ t, usub T₀ p = some t := fun w =>
    Option.isSome_iff_exists.mp (w.2.2.1.valid hL₀ hL₁).1
  have valid₁ : ∀ {c p : List Bool} {S : Finset X} {p₁ : List Bool} {P : RTreeU X},
      IsWit ℓ M T₀ T₁ c p S p₁ P → ∃ t, usub T₁ p₁ = some t := fun w =>
    Option.isSome_iff_exists.mp (w.2.2.1.valid hL₀ hL₁).2
  have he0 : e ≠ [] ∧ e ≠ [false] ∧ (usub T₁ e).isSome :=
    (mem_uaddrs_iff T₁ e).mp (List.mem_toFinset.mp he.1)
  obtain ⟨te, hte⟩ := Option.isSome_iff_exists.mp he0.2.2
  -- the image distance between the two witnesses of a cluster
  have clus : ∀ {c v : List Bool}, c ∈ CR ℓ M T₀ → ∀ {p q : List Bool} {S S' : Finset X}
      {p₁ q₁ : List Bool} {P Q : RTreeU X}, IsWit ℓ M T₀ T₁ c p S p₁ P →
      IsWit ℓ M T₀ T₁ c q S' q₁ Q → gdist p v ≤ C + 3 * ℓ + 2 →
      gdist q v ≤ C + 3 * ℓ + 2 → ¬(e ∈ ancE p₁ ↔ e ∈ ancE q₁) →
      edist T₁ p₁ e ≤ g * (2 * C + 6 * ℓ + 4) ∧ edist T₁ e q₁ ≤ g * (2 * C + 6 * ℓ + 4) := by
    intro c v hcr p q S S' p₁ q₁ P Q wp wq hp hq hsep
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hcr
    have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ hMM x0
    have d := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM (wp.2.2.1.mono wp.1) (wq.2.2.1.mono wq.1)
    obtain ⟨tp, htp⟩ := valid₀ wp
    obtain ⟨tq, htq⟩ := valid₀ wq
    obtain ⟨tp1, htp1⟩ := valid₁ wp
    obtain ⟨tq1, htq1⟩ := valid₁ wq
    have hmem : e ∈ pathE p₁ q₁ := by
      by_cases k : e ∈ ancE p₁
      · exact Finset.mem_symmDiff.mpr (Or.inl ⟨k, fun k' => hsep ⟨fun _ => k', fun _ => k⟩⟩)
      · exact Finset.mem_symmDiff.mpr (Or.inr ⟨by by_contra k'; exact hsep ⟨fun h => absurd h k,
          fun h => absurd h k'⟩, k⟩)
    have hb := btw_of_mem_pathE (ne_nil_of_usub htp1) (ne_nil_of_usub htq1) he0.1 he0.2.1 hmem
    have k1 := edist_btw htp1 hte htq1 hb
    have k2 := edist_le (fun w hw => (hfg₀ w hw).2) htp htq
    have k3 : gdist p q ≤ 2 * C + 6 * ℓ + 4 := by
      have := gdist_triangle p v q; rw [gdist_comm v q] at this; omega
    have k4 : (gdist p q : ℝ) ≤ 2 * C + 6 * ℓ + 4 := by exact_mod_cast k3
    have n1 : 0 ≤ edist T₁ p₁ e := Finset.sum_nonneg fun x _ => uw_nonneg hT₁ x
    have n2 : 0 ≤ edist T₁ e q₁ := Finset.sum_nonneg fun x _ => uw_nonneg hT₁ x
    have k5 : g * gdist p q ≤ g * (2 * C + 6 * ℓ + 4) := mul_le_mul_of_nonneg_left k4 hg0
    constructor <;> linarith
  have finish : ∀ {p q p₁ q₁ : List Bool} {S SZ : Finset X} {P Q : RTreeU X},
      IsWit ℓ M T₀ T₁ o.1 p S p₁ P → IsWit ℓ M T₀ T₁ o'.1 q SZ q₁ Q →
      gdist p o.2 ≤ C + 3 * ℓ + 2 → gdist q o'.2 ≤ C + 3 * ℓ + 2 →
      edist T₁ p₁ e ≤ g * (2 * C + 6 * ℓ + 4) → edist T₁ e q₁ ≤ g * (2 * C + 6 * ℓ + 4) →
      ∀ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| →
      (∃ s, R.y₀ = p ++ s ∧ s.length ≤ 2 * ℓ + 1) → (∃ s, R.z₀ = q ++ s ∧ s.length ≤ 2 * ℓ + 1) →
      PanelIn ℓ M R S SZ →
      ∃ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
        ∃ S SZ, PanelIn ℓ M R S SZ ∧ CleanPiece ℓ M T₀ T₁ S ∧ CleanPiece ℓ M T₀ T₁ SZ ∧
          S ⊆ Scl ℓ M T₀ o.1 ∧ SZ ⊆ Scl ℓ M T₀ o'.1 ∧
          gdist R.y₀ o.2 ≤ C + 5 * ℓ + 3 ∧ gdist R.z₀ o'.2 ≤ C + 5 * ℓ + 3 ∧
          edist T₁ R.y₁ R.z₁ ≤ g * (4 * C + 16 * ℓ + 10) := by
    intro p q p₁ q₁ S SZ P Q wp wq hp hq hpe heq R hR ⟨s, hs, hsl⟩ ⟨s', hs', hsl'⟩ hin
    refine ⟨R, hR, S, SZ, hin, wp.2.1, wq.2.1, wp.1, wq.1, ?_, ?_, ?_⟩
    · have t1 := gdist_triangle R.y₀ p o.2
      have t2 := gdist_prefix_le (show p <+: R.y₀ from hs ▸ List.prefix_append p s)
      rw [gdist_comm] at t2
      have hl : R.y₀.length = p.length + s.length := by rw [hs]; simp
      omega
    · have t1 := gdist_triangle R.z₀ q o'.2
      have t2 := gdist_prefix_le (show q <+: R.z₀ from hs' ▸ List.prefix_append q s')
      rw [gdist_comm] at t2
      have hl : R.z₀.length = q.length + s'.length := by rw [hs']; simp
      omega
    · obtain ⟨cY, cZ, -, -⟩ := hin
      have near : ∀ {c u u₁ w w₁ : List Bool} {S : Finset X} (sfx : List Bool), c ∈ CR ℓ M T₀ →
          S ⊆ Scl ℓ M T₀ c → Cand T₀ T₁ S u u₁ → Cand T₀ T₁ S w w₁ → u = w ++ sfx →
          sfx.length ≤ 2 * ℓ + 1 → edist T₁ u₁ w₁ ≤ g * (2 * ℓ + 1) := by
        intro c u u₁ w w₁ S sfx hcr hS hu hw hsfx hsl
        subst hsfx
        obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hcr
        have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ hMM x0
        rw [Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM (hu.mono hS) (hw.mono hS)]
        obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (hu.valid hL₀ hL₁).1
        obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp (hw.valid hL₀ hL₁).1
        have k1 := edist_le (fun w hw => (hfg₀ w hw).2) htu htw
        have k2 : gdist (w ++ sfx) w ≤ 2 * ℓ + 1 := by
          rw [gdist_comm]; have := gdist_prefix_le (List.prefix_append w sfx)
          simp at this; omega
        have k3 : (gdist (w ++ sfx) w : ℝ) ≤ 2 * ℓ + 1 := by exact_mod_cast k2
        nlinarith
      have d1 := near s hc wp.1 cY wp.2.2.1 hs hsl
      have d2 := near s' hc' wq.1 cZ wq.2.2.1 hs' hsl'
      obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (cY.valid hL₀ hL₁).2
      obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (cZ.valid hL₀ hL₁).2
      obtain ⟨u3, hu3⟩ := valid₁ wp
      obtain ⟨u4, hu4⟩ := valid₁ wq
      have t1 := edist_triangle hT₁ hu1 hu3 hu2
      have t2 := edist_triangle hT₁ hu3 hte hu2
      have t3 := edist_triangle hT₁ hte hu4 hu2
      rw [edist_comm T₁ R.z₁ q₁] at d2
      linarith
  have gy : gdist y o.2 ≤ C + 3 * ℓ + 2 := by omega
  have gy' : gdist y' o'.2 ≤ C + 3 * ℓ + 2 := by omega
  by_cases hor : e ∈ ancE y₁ ↔ e ∈ ancE y₁'
  · have hzz : e ∈ ancE z₁ ↔ e ∈ ancE z₁' := iff_aux1 hyz hyz' hor
    obtain ⟨R, hR, h⟩ := quartet_panel ℓ M hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hMM hℓ hc hc' hne wy wz
      wy' wz' he.1 ⟨hor, hzz, hyz⟩
    have cl := clus hc wy wz gy hzd hyz
    have cl' := clus hc' wy' wz' gy' hzd' hyz'
    rcases h with ⟨⟨hy1, hy2⟩, hin⟩ | ⟨⟨hy1, hy2⟩, hin⟩
    · exact finish wy wy' gy gy' cl.1 (by rw [edist_comm]; exact cl'.1) R hR hy1 hy2 hin
    · exact finish wz wz' hzd hzd' (by rw [edist_comm]; exact cl.2) cl'.2 R hR hy1 hy2 hin
  · have h1 : e ∈ ancE y₁ ↔ e ∈ ancE z₁' := (iff_aux2 hyz hyz' hor).1
    have h2 : e ∈ ancE z₁ ↔ e ∈ ancE y₁' := (iff_aux2 hyz hyz' hor).2
    obtain ⟨R, hR, h⟩ := quartet_panel ℓ M hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hMM hℓ hc hc' hne wy wz
      wz' wy' he.1 ⟨h1, h2, hyz⟩
    have cl := clus hc wy wz gy hzd hyz
    have cl' := clus hc' wy' wz' gy' hzd' hyz'
    rcases h with ⟨⟨hy1, hy2⟩, hin⟩ | ⟨⟨hy1, hy2⟩, hin⟩
    · exact finish wy wz' gy hzd' cl.1 cl'.2 R hR hy1 hy2 hin
    · exact finish wz wy' hzd gy' (by rw [edist_comm]; exact cl.2)
        (by rw [edist_comm]; exact cl'.1) R hR hy1 hy2 hin

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
