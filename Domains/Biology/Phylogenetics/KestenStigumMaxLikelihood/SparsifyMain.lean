/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Sparsify

/-!
# Sparsification

A family of panels with clean test sets, few panels at each vertex, gaps and proximal roots
yields a battery of comparable size: select a far-apart subfamily greedily and cleave its test
subtrees.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

theorem below_of_testTree {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} {S : Finset X}
    {R : RTreeU X} (hR : testTree T y S = some R) (hS : R.labels.toFinset = S) :
    ∀ x ∈ S, y <+: uaddr T x := by
  unfold testTree at hR
  rcases hu : usub T y with _ | t
  · rw [hu] at hR; simp at hR
  · rw [hu] at hR
    exact fun x hx => (below_of_prune hnd hu hR hS x hx).2

variable (T₀ T₁ : UTree X)

/- A leaf set in one cluster, whose separating edges of `T#` separate no two leaves of any
other cluster. -/
def CleanPiece (S : Finset X) : Prop :=
  ∃ c ∈ CR ℓ M T₀, S ⊆ Scl ℓ M T₀ c ∧
    ∀ e, Sep₁ T₁ e S → ∀ c' ∈ CR ℓ M T₀, c' ≠ c → ¬Sep₁ T₁ e (Scl ℓ M T₀ c')

/- One side of a panel: matched test subtrees rooted at `y₀` and `y₁` on a clean leaf set, the
one of `T⁰` locally `(ℓ, 1)`-dense. -/
structure Side where
  y₀ : List Bool
  y₁ : List Bool
  S : Finset X
  R : RTreeU X
  hR : testTree T₀ y₀ S = some R
  hlab : R.labels.toFinset = S
  hD : LocDense ℓ 1 R
  hR₁ : ∃ R₁, testTree T₁ y₁ S = some R₁ ∧ R₁.labels.toFinset = S
  hmat : Matching T₀ T₁ y₀ y₁ S
  hclean : CleanPiece ℓ M T₀ T₁ S

/- A **good panel**: a raw panel with a gap, proximal roots and clean test sets. -/
structure GoodPanel (Γ : ℕ) (Δ : ℝ) extends RawPanel ℓ M T₀ T₁ where
  gap : Δ ≤ |edist T₀ y₀ z₀ - edist T₁ y₁ z₁|
  prox : gdist y₀ z₀ < Γ ∨ gdist y₁ z₁ < Γ
  cleanY : CleanPiece ℓ M T₀ T₁ RY.labels.toFinset
  cleanZ : CleanPiece ℓ M T₀ T₁ RZ.labels.toFinset

variable {ℓ M T₀ T₁} {Γ : ℕ} {Δ : ℝ}

/- The two sides of a good panel. -/
noncomputable def GoodPanel.sideY (P : GoodPanel ℓ M T₀ T₁ Γ Δ) : Side ℓ M T₀ T₁ where
  y₀ := P.y₀
  y₁ := P.y₁
  S := P.RY.labels.toFinset
  R := Classical.choose P.pair₀.1
  hR := (Classical.choose_spec P.pair₀.1).1
  hlab := (Classical.choose_spec P.pair₀.1).2.1
  hD := (Classical.choose_spec P.pair₀.1).2.2
  hR₁ := P.pair₁.1
  hmat := P.matchY
  hclean := P.cleanY

noncomputable def GoodPanel.sideZ (P : GoodPanel ℓ M T₀ T₁ Γ Δ) : Side ℓ M T₀ T₁ where
  y₀ := P.z₀
  y₁ := P.z₁
  S := P.RZ.labels.toFinset
  R := Classical.choose P.pair₀.2.1
  hR := (Classical.choose_spec P.pair₀.2.1).1
  hlab := (Classical.choose_spec P.pair₀.2.1).2.1
  hD := (Classical.choose_spec P.pair₀.2.1).2.2
  hR₁ := P.pair₁.2.1
  hmat := P.matchZ
  hclean := P.cleanZ

/- The roots of a good panel in `T⁰` and in `T#`. -/
def GoodPanel.roots₀ (P : GoodPanel ℓ M T₀ T₁ Γ Δ) : Finset (List Bool) := {P.y₀, P.z₀}

def GoodPanel.roots₁ (P : GoodPanel ℓ M T₀ T₁ Γ Δ) : Finset (List Bool) := {P.y₁, P.z₁}

theorem ne_nil_of_testTree {T : UTree X} {y : List Bool} {S : Finset X} {R : RTreeU X}
    (h : testTree T y S = some R) : y ≠ [] := by
  rintro rfl; simp [testTree, usub] at h

theorem Side.below₀ (hnd₀ : T₀.labels.Nodup) (s : Side ℓ M T₀ T₁) :
    ∀ a ∈ s.S, s.y₀ <+: uaddr T₀ a := below_of_testTree hnd₀ s.hR s.hlab

theorem Side.below₁ (hnd₁ : T₁.labels.Nodup) (s : Side ℓ M T₀ T₁) :
    ∀ a ∈ s.S, s.y₁ <+: uaddr T₁ a := by
  obtain ⟨R, hR, hl⟩ := s.hR₁
  exact below_of_testTree hnd₁ hR hl

theorem edgesBelow_mono {T : UTree X} {y : List Bool} {S S' : Finset X} (h : S ⊆ S') :
    edgesBelow T y S ⊆ edgesBelow T y S' := by
  intro e he
  obtain ⟨h1, h2, x, hx, h3⟩ := mem_edgesBelow_iff.mp he
  exact mem_edgesBelow_iff.mpr ⟨h1, h2, x, h hx, h3⟩

/- An edge of the edge set of a test pair lies in a test subtree or close above a root. -/
theorem pairF_sub {T : UTree X} {γt : ℕ} {y z : List Bool} {SY SZ : Finset X} {e : List Bool}
    (he : e ∈ pairF T γt y z SY SZ) :
    e ∈ edgesBelow T y SY ∨ e ∈ edgesBelow T z SZ ∨
      ∃ r ∈ ({y, z} : Finset (List Bool)), e <+: r ∧ r.length < e.length + γt + 1 := by
  unfold pairF at he
  split_ifs at he with h
  · simp only [Finset.mem_union] at he
    rcases he with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · rcases near_of_path h1 h with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inr (Or.inr ⟨y, by simp, k1, k2⟩)
      · exact Or.inr (Or.inr ⟨z, by simp, k1, k2⟩)
  · simp only [Finset.mem_union] at he
    rcases he with (h1 | h1) | (h1 | h1)
    · exact Or.inl h1
    · obtain ⟨k1, k2⟩ := near_of_hat h1
      exact Or.inr (Or.inr ⟨y, by simp, k1, by omega⟩)
    · exact Or.inr (Or.inl h1)
    · obtain ⟨k1, k2⟩ := near_of_hat h1
      exact Or.inr (Or.inr ⟨z, by simp, k1, by omega⟩)

section selected

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
  {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
  (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)
  {γt D : ℕ} {ι : Type*} [DecidableEq ι] (G : Finset ι) (P : ι → GoodPanel ℓ M T₀ T₁ Γ Δ)
  (hFA : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
    (∀ r ∈ (P i).roots₀, ∀ r' ∈ (P j).roots₀, D < gdist r r') ∧
      (∀ r ∈ (P i).roots₁, ∀ r' ∈ (P j).roots₁, D < gdist r r'))
  (hD1 : 2 * γt + 4 * ℓ + 6 ≤ D) (hD2 : g * ℓ < f * (D - γt - 2 : ℕ))
  (hD3 : f * (2 * (γt + 2) : ℕ) + 4 * ℓ * g < f * D)

/- The roots of the other selected panels. -/
def others₀ (i : ι) : Finset (List Bool) := (G.erase i).biUnion fun j => (P j).roots₀

def others₁ (i : ι) : Finset (List Bool) := (G.erase i).biUnion fun j => (P j).roots₁

/- The kept leaves of a side of panel `i`. -/
noncomputable def kp (γt : ℕ) (i : ι) (s : Side ℓ M T₀ T₁) : Finset X :=
  keep ℓ γt T₀ T₁ s.y₀ s.y₁ s.S (others₀ G P i) (others₁ G P i)

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD3 in
/- **At most four cleaving positions per block.** -/
theorem budget (hℓ : 1 ≤ ℓ) (i : ι) (s : Side ℓ M T₀ T₁) {q : List Bool}
    (hyq : s.y₀ <+: q) :
    ((cuts ℓ γt T₀ T₁ s.y₀ s.y₁ s.S (others₀ G P i) (others₁ G P i)).filter
      fun c => q <+: c ∧ c.length = q.length + ℓ).card ≤ 4 := by
  classical
  unfold cuts
  rw [Finset.filter_union]
  refine (Finset.card_union_le _ _).trans ?_
  have hρ₀ : ∀ j ∈ G.erase i, (P j).roots₀.card ≤ 2 := fun j _ => Finset.card_le_two
  have hρ₁ : ∀ j ∈ G.erase i, (P j).roots₁.card ≤ 2 := fun j _ => Finset.card_le_two
  have k0 := card_block_le (G.erase i) (fun j => (P j).roots₀) 2 hρ₀
    (fun r => s.y₀ <+: r ∧ s.y₀.length + ℓ ≤ (tip γt r).length) (fun r => algn ℓ s.y₀ (tip γt r))
    (fun c => q <+: c ∧ c.length = q.length + ℓ) (by
      intro j hj j' hj' r hr r' hr' hP hP' hB hB' _
      by_cases hjj : j = j'
      · subst hjj; exact ⟨r', hr', rfl⟩
      · exfalso
        have hc := close₀ hℓ hP.1 hP.2 hB.1 hB.2 hP'.1 hP'.2 hB'.1 hB'.2
        have := (hFA j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj') hjj).1 r hr
          r' hr'
        omega)
  have hy₀ := ne_nil_of_testTree s.hR
  have hy₁ : s.y₁ ≠ [] := by obtain ⟨R, hR, -⟩ := s.hR₁; exact ne_nil_of_testTree hR
  have k1 := card_block_le (G.erase i) (fun j => (P j).roots₁) 2 hρ₁
    (fun r => s.y₁ <+: tip γt r ∧ s.y₁ ≠ tip γt r ∧ (clade₁ γt T₁ s.S r).Nonempty ∧
      s.y₀ <+: pull γt T₀ T₁ s.S r ∧ s.y₀.length + ℓ ≤ (pull γt T₀ T₁ s.S r).length)
    (fun r => algn ℓ s.y₀ (pull γt T₀ T₁ s.S r))
    (fun c => q <+: c ∧ c.length = q.length + ℓ) (by
      intro j hj j' hj' r hr r' hr' hP hP' hB hB' hne
      by_cases hjj : j = j'
      · subst hjj; exact ⟨r', hr', rfl⟩
      · exfalso
        have hc := close₁ hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ (s.below₀ hnd₀)
          (s.below₁ hnd₁) s.hmat hℓ hyq hP.1 hP.2.1 hP.2.2.1 hB.1 hB.2 hP'.1 hP'.2.1 hP'.2.2.1
          hB'.1 hB'.2 hne
        have := (hFA j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj') hjj).2 r hr
          r' hr'
        have h1 : f * gdist r r' < f * D := by linarith
        have h2 : (gdist r r' : ℝ) < D := lt_of_mul_lt_mul_left h1 hf.le
        have h3 : gdist r r' < D := by exact_mod_cast h2
        omega)
  unfold others₀ others₁
  omega

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD3 in
/- **A cleaved side is locally `(ℓ, 5)`-dense.** -/
theorem side_cleaved (hℓ : 4 ≤ ℓ) (i : ι) (s : Side ℓ M T₀ T₁) :
    (∃ R', testTree T₀ s.y₀ (kp G P γt i s) = some R' ∧ R'.labels.toFinset = kp G P γt i s ∧
      LocDense ℓ 5 R') ∧
    (∃ R', testTree T₁ s.y₁ (kp G P γt i s) = some R' ∧ R'.labels.toFinset = kp G P γt i s) := by
  have hy₀ := ne_nil_of_testTree s.hR
  have hy₁ : s.y₁ ≠ [] := by obtain ⟨R, hR, -⟩ := s.hR₁; exact ne_nil_of_testTree hR
  have h0 := side_cleave (by omega) hnd₀ hL₀ hy₀ s.hR s.hlab s.hD
    (fun c hc => mem_cuts (by omega) hc)
    (fun q hq _ => budget hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 (by omega)
      i s hq)
  refine ⟨h0, ?_⟩
  obtain ⟨R', hR', hl', -⟩ := h0
  have hl'' : R'.labels.toFinset = kp G P γt i s := hl'
  have hne : (kp G P γt i s).Nonempty := by
    rw [← hl'']
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (TestPair.labels_ne_nil R')
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  exact testTree_of_below hnd₁ hL₁ hy₁ hne fun a ha =>
    s.below₁ hnd₁ a (Finset.mem_filter.mp ha).1

theorem kp_subset (γt : ℕ) (i : ι) (s : Side ℓ M T₀ T₁) : kp G P γt i s ⊆ s.S :=
  Finset.filter_subset _ _

omit [DecidableEq ι] in
include hFA hD1 in
/- **Near edges of different panels are distinct.** -/
theorem near_near {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) {e r r' : List Bool}
    (hr : r ∈ (P i).roots₀ ∧ r' ∈ (P j).roots₀ ∨ r ∈ (P i).roots₁ ∧ r' ∈ (P j).roots₁)
    (h1 : e <+: r) (h2 : r.length < e.length + γt + 1) (h3 : e <+: r')
    (h4 : r'.length < e.length + γt + 1) : False := by
  have := gdist_le_of_prefix h1 h3
  rcases hr with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have := (hFA i hi j hj hij).1 r k1 r' k2; omega
  · have := (hFA i hi j hj hij).2 r k1 r' k2; omega

include hFA hD1 in
/- **A kept test subtree of `T⁰` avoids the edges near the roots of another panel.** -/
theorem edge_near₀ (hℓ : 1 ≤ ℓ) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j)
    (s : Side ℓ M T₀ T₁) (hs₀ : s.y₀ ∈ (P i).roots₀) {e r : List Bool}
    (he : e ∈ edgesBelow T₀ s.y₀ (kp G P γt i s)) (hr : r ∈ (P j).roots₀) (h1 : e <+: r)
    (h2 : r.length < e.length + γt + 1) : False := by
  obtain ⟨hye, -, a, ha, hea⟩ := mem_edgesBelow_iff.mp he
  have hyr := hye.trans h1
  have hfar := (hFA i hi j hj hij).1 _ hs₀ r hr
  have hg := gdist_prefix_le hyr
  have htl := tip_length γt r
  have hro : r ∈ others₀ G P i :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, hr⟩
  have htip : tip γt r <+: e := by
    rcases prefix_or_prefix (tip_prefix γt r) h1 with k | k
    · exact k
    · rw [k.eq_of_length (by have := k.length_le; omega)]
  exact keep_cover₀ hℓ ha hro hyr (by omega) (htip.trans hea)

include hFA hD1 in
/- **Kept test subtrees of `T⁰` of different panels are disjoint.** -/
theorem edge_edge₀ (hℓ : 1 ≤ ℓ) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j)
    (s s' : Side ℓ M T₀ T₁) (hs₀ : s.y₀ ∈ (P i).roots₀) (hs₀' : s'.y₀ ∈ (P j).roots₀)
    {e : List Bool} (he : e ∈ edgesBelow T₀ s.y₀ (kp G P γt i s))
    (he' : e ∈ edgesBelow T₀ s'.y₀ (kp G P γt j s')) : False := by
  obtain ⟨hye, -, a, ha, hea⟩ := mem_edgesBelow_iff.mp he
  obtain ⟨hye', -, a', ha', hea'⟩ := mem_edgesBelow_iff.mp he'
  have dir : ∀ {i j : ι}, i ∈ G → j ∈ G → i ≠ j → ∀ (s s' : Side ℓ M T₀ T₁),
      s.y₀ ∈ (P i).roots₀ → s'.y₀ ∈ (P j).roots₀ → ∀ {a : X}, a ∈ kp G P γt i s →
      e <+: uaddr T₀ a → s.y₀ <+: s'.y₀ → s'.y₀ <+: e → False := by
    intro i j hi hj hij s s' hs hs' a ha hea hyy hye'
    have hfar := (hFA i hi j hj hij).1 _ hs _ hs'
    have hg := gdist_prefix_le hyy
    have htl := tip_length γt s'.y₀
    have hro : s'.y₀ ∈ others₀ G P i :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, hs'⟩
    exact keep_cover₀ hℓ ha hro hyy (by omega) ((tip_prefix γt _).trans (hye'.trans hea))
  rcases prefix_or_prefix hye hye' with k | k
  · exact dir hi hj hij s s' hs₀ hs₀' ha hea k hye'
  · exact dir hj hi (Ne.symm hij) s' s hs₀' hs₀ ha' hea' k hye

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD2 in
/- **A kept test subtree of `T#` avoids the edges near the roots of another panel.** -/
theorem edge_near₁ (hℓ : 1 ≤ ℓ) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j)
    (s : Side ℓ M T₀ T₁) (hs₁ : s.y₁ ∈ (P i).roots₁) {e r : List Bool}
    (he : e ∈ edgesBelow T₁ s.y₁ (kp G P γt i s)) (hr : r ∈ (P j).roots₁) (h1 : e <+: r)
    (h2 : r.length < e.length + γt + 1) : False := by
  obtain ⟨hye, -, a, ha, hea⟩ := mem_edgesBelow_iff.mp he
  have hy₀ := ne_nil_of_testTree s.hR
  have hy₁ : s.y₁ ≠ [] := by obtain ⟨R, hR, -⟩ := s.hR₁; exact ne_nil_of_testTree hR
  have hyr := hye.trans h1
  have hfar := (hFA i hi j hj hij).2 _ hs₁ r hr
  have hg := gdist_prefix_le hyr
  have htl := tip_length γt r
  have hro : r ∈ others₁ G P i :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, hr⟩
  have htip : tip γt r <+: e := by
    rcases prefix_or_prefix (tip_prefix γt r) h1 with k | k
    · exact k
    · rw [k.eq_of_length (by have := k.length_le; omega)]
  have hyt : s.y₁ <+: tip γt r := prefix_take_of_le hyr (by omega)
  have hne : s.y₁ ≠ tip γt r := fun h => by
    have := congrArg List.length h; omega
  have haS : a ∈ s.S := (Finset.mem_filter.mp ha).1
  have hA : (clade₁ γt T₁ s.S r).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨haS, htip.trans hea⟩⟩
  obtain ⟨hyp, hdeep⟩ := pull_deep hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ (s.below₀ hnd₀)
    (s.below₁ hnd₁) s.hmat hyt hne hA
  have hg0 : 0 < g := by have := hfg₀ T₀.len List.mem_cons_self; have := hpos₀ T₀.len
                          List.mem_cons_self; linarith
  have hlen : (D - γt - 2 : ℕ) ≤ ((tip γt r).length - s.y₁.length : ℕ) := by omega
  have k1 : f * (D - γt - 2 : ℕ) ≤ f * ((tip γt r).length - s.y₁.length : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hf.le
  have k2 : g * (ℓ : ℝ) < g * ((pull γt T₀ T₁ s.S r).length - s.y₀.length : ℕ) := by linarith
  have k3 : (ℓ : ℝ) < ((pull γt T₀ T₁ s.S r).length - s.y₀.length : ℕ) :=
    lt_of_mul_lt_mul_left k2 hg0.le
  have k4 : ℓ < (pull γt T₀ T₁ s.S r).length - s.y₀.length := by exact_mod_cast k3
  exact keep_cover₁ ha hro hyt hne hyp (by omega) (htip.trans hea)

theorem Matching.mono {T T' : UTree X} {y y' : List Bool} {S S' : Finset X}
    (h : Matching T T' y y' S) (hS : S' ⊆ S) : Matching T T' y y' S' :=
  ⟨fun a ha b hb => h.1 a (hS ha) b (hS hb), fun a ha => h.2 a (hS ha)⟩

theorem Sep₁.mono {T : UTree X} {e : List Bool} {S S' : Finset X} (h : Sep₁ T e S')
    (hS : S' ⊆ S) : Sep₁ T e S := by
  obtain ⟨a, ha, a', ha', h1, h2⟩ := h
  exact ⟨a, hS ha, a', hS ha', h1, h2⟩

theorem mem_edgesBelow_of_split {T : UTree X} {y v : List Bool} {K : Finset X} {a a' : X}
    (ha : a ∈ K) (ha' : a' ∈ K) (hya : y <+: uaddr T a) (hya' : y <+: uaddr T a')
    (hv : ¬(v <+: uaddr T a ↔ v <+: uaddr T a')) : v ∈ edgesBelow T y K := by
  have side : ∀ {b b' : X}, b ∈ K → y <+: uaddr T b → y <+: uaddr T b' → v <+: uaddr T b →
      ¬v <+: uaddr T b' → v ∈ edgesBelow T y K := by
    intro b b' hb hyb hyb' h1 h2
    rcases prefix_or_prefix hyb h1 with k | k
    · refine mem_edgesBelow_iff.mpr ⟨k, fun h => h2 (h ▸ hyb'), b, hb, h1⟩
    · exact absurd (k.trans hyb') h2
  by_cases h1 : v <+: uaddr T a
  · exact side ha hya hya' h1 fun h2 => hv ⟨fun _ => h2, fun _ => h1⟩
  · have h2 : v <+: uaddr T a' := by
      by_contra h2; exact hv ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact side ha' hya' hya h2 h1

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD3 in
/- **Kept test subtrees of `T#` of different panels are disjoint.** -/
theorem edge_edge₁ (hℓ : 4 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j)
    (s s' : Side ℓ M T₀ T₁) (hs₀ : s.y₀ ∈ (P i).roots₀) (hs₀' : s'.y₀ ∈ (P j).roots₀)
    {e : List Bool} (he : e ∈ edgesBelow T₁ s.y₁ (kp G P γt i s))
    (he' : e ∈ edgesBelow T₁ s'.y₁ (kp G P γt j s')) : False := by
  classical
  have sepOf : ∀ (k : ι) (s : Side ℓ M T₀ T₁), e ∈ edgesBelow T₁ s.y₁ (kp G P γt k s) →
      Sep₁ T₁ e (kp G P γt k s) := by
    intro k s he
    obtain ⟨⟨R', hR', hl', hD'⟩, -⟩ := side_cleaved hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁
      G P hFA hD1 hD3 hℓ k s
    have hy₀ := ne_nil_of_testTree s.hR
    have hy₁ : s.y₁ ≠ [] := by obtain ⟨R, hR, -⟩ := s.hR₁; exact ne_nil_of_testTree hR
    exact sep_of_edgesBelow hpos₀ hpos₁ hL₀ hL₁ hnd₀ hℓ hy₀ hy₁ hR' hD'
      (fun a ha => s.below₀ hnd₀ a (kp_subset G P γt k s ha))
      (fun a ha => s.below₁ hnd₁ a (kp_subset G P γt k s ha))
      (s.hmat.mono (kp_subset G P γt k s)) he
  have sp := sepOf i s he
  have sp' := sepOf j s' he'
  obtain ⟨c, hc, hsc, hcl⟩ := s.hclean
  obtain ⟨c', hc', hsc', -⟩ := s'.hclean
  by_cases hcc : c' = c
  · subst hcc
    obtain ⟨a₁, ha₁, a₂, ha₂, e1, e2⟩ := sp
    obtain ⟨b₁, hb₁, b₂, hb₂, e3, e4⟩ := sp'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc'
    have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ (by omega) hMM x
    set Q : Finset X := {a₁, a₂, b₁, b₂}
    have hQ : Q ⊆ Scl ℓ M T₀ (croot ℓ M T₀ x) := by
      intro z hz
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hsc (kp_subset G P γt i s ha₁)
      · exact hsc (kp_subset G P γt i s ha₂)
      · exact hsc' (kp_subset G P γt j s' hb₁)
      · exact hsc' (kp_subset G P γt j s' hb₂)
    obtain ⟨v, -, -, hv⟩ := realize hpos₀ hpos₁ hL₀ hL₁ (S := Q)
      (fun y hy z hz => hM y (hQ hy) z (hQ hz)) (x := a₁) (y := a₂) (by simp [Q]) (by simp [Q])
      e1 e2
    have hva := hv a₁ (by simp [Q]) a₂ (by simp [Q])
    have hvb := hv b₁ (by simp [Q]) b₂ (by simp [Q])
    have n1 : ¬(v <+: uaddr T₀ a₁ ↔ v <+: uaddr T₀ a₂) := fun h =>
      e2 ((hva.mp h).mp e1)
    have n2 : ¬(v <+: uaddr T₀ b₁ ↔ v <+: uaddr T₀ b₂) := fun h =>
      e4 ((hvb.mp h).mp e3)
    have m1 := mem_edgesBelow_of_split ha₁ ha₂
      (s.below₀ hnd₀ a₁ (kp_subset G P γt i s ha₁)) (s.below₀ hnd₀ a₂ (kp_subset G P γt i s ha₂)) n1
    have m2 := mem_edgesBelow_of_split hb₁ hb₂
      (s'.below₀ hnd₀ b₁ (kp_subset G P γt j s' hb₁))
      (s'.below₀ hnd₀ b₂ (kp_subset G P γt j s' hb₂)) n2
    exact edge_edge₀ G P hFA hD1 (by omega) hi hj hij s s' hs₀ hs₀' m1 m2
  · exact hcl e (sp.mono (kp_subset G P γt i s)) c' hc' hcc
      ((sp'.mono (kp_subset G P γt j s')).mono hsc')

include hFA hD1 in
theorem disj₀ (hℓ : 1 ≤ ℓ) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) :
    Disjoint (pairF T₀ γt (P i).y₀ (P i).z₀ (kp G P γt i (P i).sideY) (kp G P γt i (P i).sideZ))
      (pairF T₀ γt (P j).y₀ (P j).z₀ (kp G P γt j (P j).sideY) (kp G P γt j (P j).sideZ)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hY : ∀ k, (P k).sideY.y₀ ∈ (P k).roots₀ := fun k => by
    simp [GoodPanel.roots₀, GoodPanel.sideY]
  have hZ : ∀ k, (P k).sideZ.y₀ ∈ (P k).roots₀ := fun k => by
    simp [GoodPanel.roots₀, GoodPanel.sideZ]
  rcases pairF_sub h1 with a | a | ⟨r, hr, a1, a2⟩ <;>
    rcases pairF_sub h2 with b | b | ⟨r', hr', b1, b2⟩
  · exact edge_edge₀ G P hFA hD1 hℓ hi hj hij _ _ (hY i) (hY j) a b
  · exact edge_edge₀ G P hFA hD1 hℓ hi hj hij _ _ (hY i) (hZ j) a b
  · exact edge_near₀ G P hFA hD1 hℓ hi hj hij _ (hY i) a hr' b1 b2
  · exact edge_edge₀ G P hFA hD1 hℓ hi hj hij _ _ (hZ i) (hY j) a b
  · exact edge_edge₀ G P hFA hD1 hℓ hi hj hij _ _ (hZ i) (hZ j) a b
  · exact edge_near₀ G P hFA hD1 hℓ hi hj hij _ (hZ i) a hr' b1 b2
  · exact edge_near₀ G P hFA hD1 hℓ hj hi (Ne.symm hij) _ (hY j) b hr a1 a2
  · exact edge_near₀ G P hFA hD1 hℓ hj hi (Ne.symm hij) _ (hZ j) b hr a1 a2
  · exact near_near G P hFA hD1 hi hj hij (Or.inl ⟨hr, hr'⟩) a1 a2 b1 b2

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD2 hD3 in
theorem disj₁ (hℓ : 4 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) :
    Disjoint (pairF T₁ γt (P i).y₁ (P i).z₁ (kp G P γt i (P i).sideY) (kp G P γt i (P i).sideZ))
      (pairF T₁ γt (P j).y₁ (P j).z₁ (kp G P γt j (P j).sideY) (kp G P γt j (P j).sideZ)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hY : ∀ k, (P k).sideY.y₀ ∈ (P k).roots₀ := fun k => by
    simp [GoodPanel.roots₀, GoodPanel.sideY]
  have hZ : ∀ k, (P k).sideZ.y₀ ∈ (P k).roots₀ := fun k => by
    simp [GoodPanel.roots₀, GoodPanel.sideZ]
  have hY₁ : ∀ k, (P k).sideY.y₁ ∈ (P k).roots₁ := fun k => by
    simp [GoodPanel.roots₁, GoodPanel.sideY]
  have hZ₁ : ∀ k, (P k).sideZ.y₁ ∈ (P k).roots₁ := fun k => by
    simp [GoodPanel.roots₁, GoodPanel.sideZ]
  rcases pairF_sub h1 with a | a | ⟨r, hr, a1, a2⟩ <;>
    rcases pairF_sub h2 with b | b | ⟨r', hr', b1, b2⟩
  · exact edge_edge₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 hℓ hMM hi hj hij
      _ _ (hY i) (hY j) a b
  · exact edge_edge₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 hℓ hMM hi hj hij
      _ _ (hY i) (hZ j) a b
  · exact edge_near₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 (by omega) hi hj
      hij _ (hY₁ i) a hr' b1 b2
  · exact edge_edge₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 hℓ hMM hi hj hij
      _ _ (hZ i) (hY j) a b
  · exact edge_edge₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 hℓ hMM hi hj hij
      _ _ (hZ i) (hZ j) a b
  · exact edge_near₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 (by omega) hi hj
      hij _ (hZ₁ i) a hr' b1 b2
  · exact edge_near₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 (by omega) hj hi
      (Ne.symm hij) _ (hY₁ j) b hr a1 a2
  · exact edge_near₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 (by omega) hj hi
      (Ne.symm hij) _ (hZ₁ j) b hr a1 a2
  · exact near_near G P hFA hD1 hi hj hij (Or.inr ⟨hr, hr'⟩) a1 a2 b1 b2

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ hFA hD1 hD2 hD3 in
omit [DecidableEq ι] in
/- **The cleaved selected panels form a battery.** -/
theorem battery_selected (hℓ : 4 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) :
    Nonempty (Battery T₀ T₁ ℓ 5 Γ γt Δ G.card) := by
  classical
  let idx : Fin G.card → ι := fun k => (G.equivFin.symm k).1
  have hidx : ∀ k, idx k ∈ G := fun k => (G.equivFin.symm k).2
  have hinj : ∀ k k', k ≠ k' → idx k ≠ idx k' := fun k k' h h' =>
    h (G.equivFin.symm.injective (Subtype.ext h'))
  have SC := side_cleaved hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD3 hℓ
  exact ⟨{
    panel := fun k => ⟨(P (idx k)).y₀, (P (idx k)).z₀, (P (idx k)).y₁, (P (idx k)).z₁,
      kp G P γt (idx k) (P (idx k)).sideY, kp G P γt (idx k) (P (idx k)).sideZ⟩
    pair₀ := fun k => ⟨(SC (idx k) (P (idx k)).sideY).1, (SC (idx k) (P (idx k)).sideZ).1,
      Disjoint.mono (edgesBelow_mono (kp_subset G P γt _ _))
        (edgesBelow_mono (kp_subset G P γt _ _)) (P (idx k)).pair₀.2.2.1,
      Disjoint.mono_right (Finset.union_subset_union (edgesBelow_mono (kp_subset G P γt _ _))
        (edgesBelow_mono (kp_subset G P γt _ _))) (P (idx k)).pair₀.2.2.2⟩
    pair₁ := fun k => ⟨(SC (idx k) (P (idx k)).sideY).2, (SC (idx k) (P (idx k)).sideZ).2,
      Disjoint.mono (edgesBelow_mono (kp_subset G P γt _ _))
        (edgesBelow_mono (kp_subset G P γt _ _)) (P (idx k)).pair₁.2.2.1,
      Disjoint.mono_right (Finset.union_subset_union (edgesBelow_mono (kp_subset G P γt _ _))
        (edgesBelow_mono (kp_subset G P γt _ _))) (P (idx k)).pair₁.2.2.2⟩
    matchY := fun k => (P (idx k)).matchY.mono (kp_subset G P γt _ (P (idx k)).sideY)
    matchZ := fun k => (P (idx k)).matchZ.mono (kp_subset G P γt _ (P (idx k)).sideZ)
    gap := fun k => (P (idx k)).gap
    proximal := fun k => (P (idx k)).prox
    disjoint₀ := fun k k' h => disj₀ G P hFA hD1 (by omega) (hidx k) (hidx k') (hinj k k' h)
    disjoint₁ := fun k k' h => disj₁ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 hD3
      hℓ hMM (hidx k) (hidx k') (hinj k k' h) }⟩

end selected

/- **Sparsification** (the source's Claims 5.7 and 5.9, with local density and the pull-back of
cut points derived here): a family of good panels, at most `K` of them having a given vertex as a
root in either tree, contains a battery of at least a `1/(4 (D+2) 2^(D+2) K)` share of its size,
for a separation `D` large against `γ_t`, `ℓ` and `g/f`. -/
theorem sparsify (hℓ : 4 ≤ ℓ)
    (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
    (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
    (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
    (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {γt D : ℕ} (hD1 : 2 * γt + 4 * ℓ + 6 ≤ D) (hD2 : g * ℓ < f * (D - γt - 2 : ℕ))
    (hD3 : f * (2 * (γt + 2) : ℕ) + 4 * ℓ * g < f * D)
    {ι : Type*} (F : Finset ι) (P : ι → GoodPanel ℓ M T₀ T₁ Γ Δ) (K : ℕ)
    (hm₀ : ∀ x, (F.filter fun i => x ∈ (P i).roots₀).card ≤ K)
    (hm₁ : ∀ x, (F.filter fun i => x ∈ (P i).roots₁).card ≤ K) :
    ∃ I, Nonempty (Battery T₀ T₁ ℓ 5 Γ γt Δ I) ∧
      F.card ≤ 4 * ((D + 2) * 2 ^ (D + 2)) * K * I := by
  classical
  let conf : ι → ι → Prop := fun i j =>
    (∃ r ∈ (P i).roots₀, ∃ r' ∈ (P j).roots₀, gdist r r' ≤ D) ∨
      (∃ r ∈ (P i).roots₁, ∃ r' ∈ (P j).roots₁, gdist r r' ≤ D)
  have hsymm : ∀ i j, conf i j → conf j i := by
    rintro i j (⟨r, hr, r', hr', h⟩ | ⟨r, hr, r', hr', h⟩)
    · exact Or.inl ⟨r', hr', r, hr, by rw [gdist_comm]; exact h⟩
    · exact Or.inr ⟨r', hr', r, hr, by rw [gdist_comm]; exact h⟩
  have hrefl : ∀ i ∈ F, conf i i := fun i _ =>
    Or.inl ⟨(P i).y₀, by simp [GoodPanel.roots₀], (P i).y₀, by simp [GoodPanel.roots₀],
      by simp [gdist, pathE]⟩
  set B := (D + 2) * 2 ^ (D + 2)
  have hdeg : ∀ i ∈ F, (F.filter (conf i)).card ≤ 4 * B * K := by
    intro i _
    have hsub : F.filter (conf i) ⊆
        ((P i).roots₀.biUnion fun r => (ballSet r D).biUnion fun x =>
          F.filter fun j => x ∈ (P j).roots₀) ∪
        ((P i).roots₁.biUnion fun r => (ballSet r D).biUnion fun x =>
          F.filter fun j => x ∈ (P j).roots₁) := by
      intro j hj
      obtain ⟨hjF, hc⟩ := Finset.mem_filter.mp hj
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
      rcases hc with ⟨r, hr, r', hr', h⟩ | ⟨r, hr, r', hr', h⟩
      · exact Or.inl ⟨r, hr, r', mem_ballSet h, hjF, hr'⟩
      · exact Or.inr ⟨r, hr, r', mem_ballSet h, hjF, hr'⟩
    have bound : ∀ (R : Finset (List Bool)), R.card ≤ 2 →
        ∀ (Q : ι → Finset (List Bool)), (∀ x, (F.filter fun j => x ∈ Q j).card ≤ K) →
        (R.biUnion fun r => (ballSet r D).biUnion fun x => F.filter fun j => x ∈ Q j).card ≤
          2 * B * K := by
      intro R hR Q hQ
      refine Finset.card_biUnion_le.trans ?_
      have : ∀ r ∈ R, ((ballSet r D).biUnion fun x => F.filter fun j => x ∈ Q j).card ≤ B * K :=
        fun r _ => Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun x _ => hQ x).trans (by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_ballSet r D)))
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      calc R.card * (B * K) ≤ 2 * (B * K) := Nat.mul_le_mul_right _ hR
        _ = 2 * B * K := by ring
    have k1 := bound (P i).roots₀ Finset.card_le_two (fun j => (P j).roots₀) hm₀
    have k2 := bound (P i).roots₁ Finset.card_le_two (fun j => (P j).roots₁) hm₁
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have e4 : 4 * B * K = 2 * B * K + 2 * B * K := by ring
    omega
  obtain ⟨G, hGF, hfree, hcard⟩ := greedy conf hsymm (4 * B * K) F hdeg hrefl
  have hFA : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      (∀ r ∈ (P i).roots₀, ∀ r' ∈ (P j).roots₀, D < gdist r r') ∧
        (∀ r ∈ (P i).roots₁, ∀ r' ∈ (P j).roots₁, D < gdist r r') := by
    intro i hi j hj hij
    have h := hfree i hi j hj hij
    refine ⟨fun r hr r' hr' => ?_, fun r hr r' hr' => ?_⟩
    · by_contra hc; exact h (Or.inl ⟨r, hr, r', hr', by omega⟩)
    · by_contra hc; exact h (Or.inr ⟨r, hr, r', hr', by omega⟩)
  obtain ⟨Bat⟩ := battery_selected hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁ G P hFA hD1 hD2 hD3
    hℓ hMM
  exact ⟨G.card, ⟨Bat⟩, hcard⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
