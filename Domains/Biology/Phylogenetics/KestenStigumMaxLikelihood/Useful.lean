/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Sibling

/-!
# Useful overlap pairs

An overlap pair is good when clean vertices of its cluster lie close below its vertex and close
beside it, and useful when it shares a realizing edge with a good pair of another cluster. Pairs
that are not good are charged to full vertices, and good pairs that are not useful to the
realizing edges of pairs that are not good; so for a large enough depth `C`, at least half of the
overlap pairs are useful.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

section defs

variable (T₀ T₁ : UTree X) (C : ℕ)

/- Clean vertices close below the vertex of an overlap pair. -/
def GoodA (o : List Bool × List Bool) : Prop :=
  ∃ u, InCl ℓ M T₀ o.1 u ∧ o.2 <+: u ∧ u.length ≤ o.2.length + C ∧ CleanV ℓ M T₀ T₁ o.1 u

/- Clean vertices close beside the vertex of an overlap pair. -/
def GoodB (o : List Bool × List Bool) : Prop :=
  ∃ u, InCl ℓ M T₀ o.1 u ∧ ¬o.2 <+: u ∧ ¬u <+: o.2 ∧ gdist u o.2 ≤ C + ℓ + 1 ∧
    CleanV ℓ M T₀ T₁ o.1 u

/- A good overlap pair. -/
def Good (o : List Bool × List Bool) : Prop := GoodA ℓ M T₀ T₁ C o ∧ GoodB ℓ M T₀ T₁ C o

/- An edge of `T#` realizing the split of an overlap pair. -/
def Real (o : List Bool × List Bool) (f : List Bool) : Prop :=
  f ∈ edgesT T₁ ∧ Realizes T₀ T₁ (Scl ℓ M T₀ o.1) o.2 f

/- A useful overlap pair: good, sharing a realizing edge with a good pair of another cluster. -/
def Useful (o : List Bool × List Bool) : Prop :=
  Good ℓ M T₀ T₁ C o ∧ ∃ o' ∈ Opairs ℓ M T₀ T₁, Good ℓ M T₀ T₁ C o' ∧ o'.1 ≠ o.1 ∧
    ∃ f, Real ℓ M T₀ T₁ o f ∧ Real ℓ M T₀ T₁ o' f

end defs

variable {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

include hL₀ in
theorem opair_inCl {c v : List Bool} (h : (c, v) ∈ Opairs ℓ M T₀ T₁) : InCl ℓ M T₀ c v := by
  simp only [Opairs, Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨⟨hc, -⟩, ⟨hne, -, hlcp⟩, -⟩ := h
  have hL : ((cladeOf T₀ (Scl ℓ M T₀ c) v).toList.map (uaddr T₀)) ≠ [] := by
    obtain ⟨z, hz⟩ := hne
    intro h0
    have : uaddr T₀ z ∈ (cladeOf T₀ (Scl ℓ M T₀ c) v).toList.map (uaddr T₀) :=
      List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
    rw [h0] at this; simp at this
  refine ⟨hc, ?_, hne⟩
  rw [hlcp]
  refine (prefix_lcpL hL).mpr fun z hz => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  exact scl_below ℓ M hL₀ (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).1

open scoped Classical in
include hL₀ in
theorem count_notA (C : ℕ) :
    ((Opairs ℓ M T₀ T₁).filter fun o => ¬GoodA ℓ M T₀ T₁ C o).card ≤
      ((CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
        Full ℓ M T₀ T₁ n.1 n.2 C).card := by
  refine Finset.card_le_card fun o ho => ?_
  obtain ⟨hoO, hA⟩ := Finset.mem_filter.mp ho
  have hin := opair_inCl ℓ M hL₀ hoO
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hin.1, inCl_mem_vset ℓ M hin⟩, hin, ?_⟩
  intro u hu hvu hl hcl
  exact hA ⟨u, hu, hvu, hl, hcl⟩

open scoped Classical in
include hL₀ hnd₀ in
theorem count_notB (hℓ : 2 ≤ ℓ) (C : ℕ) :
    ((Opairs ℓ M T₀ T₁).filter fun o => ¬GoodB ℓ M T₀ T₁ C o).card ≤
      2 ^ (ℓ + 1) * ((CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
        Full ℓ M T₀ T₁ n.1 n.2 C).card := by
  set FA := (CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
    Full ℓ M T₀ T₁ n.1 n.2 C
  set B := (Opairs ℓ M T₀ T₁).filter fun o => ¬GoodB ℓ M T₀ T₁ C o
  have pick : ∀ o ∈ B, ∃ s, (o.1, s) ∈ FA ∧
      o.2 ∈ (allLists ℓ).image (s.take (s.length - 1) ++ ·) := by
    intro o ho
    obtain ⟨hoO, hB⟩ := Finset.mem_filter.mp ho
    have hoO' := hoO
    simp only [Opairs, Finset.mem_filter, Finset.mem_product] at hoO'
    obtain ⟨⟨hc, -⟩, hcan, -⟩ := hoO'
    obtain ⟨p, b, hpb, hvl, hs, -⟩ := sibling ℓ M hL₀ hnd₀ hℓ hc hcan
    refine ⟨p ++ [!b], Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,
      inCl_mem_vset ℓ M hs⟩, hs, ?_⟩, ?_⟩
    · intro u hu hsu hl hcl
      apply hB
      have hsv : ¬(p ++ [!b]) <+: o.2 := fun h => by
        have := prefix_singleton_eq h hpb; cases b <;> simp at this
      refine ⟨u, hu, fun h => ?_, fun h => hsv (hsu.trans h), ?_, hcl⟩
      · rcases prefix_or_prefix h hsu with k | k
        · have l1 := k.length_le
          have l2 := hpb.length_le
          simp only [List.length_append, List.length_singleton] at l1 l2
          have e := k.eq_of_length (by
            simp only [List.length_append, List.length_singleton]; omega)
          exact hsv (e ▸ List.prefix_refl _)
        · exact hsv k
      · have t1 := gdist_triangle u (p ++ [!b]) o.2
        have t2 := gdist_prefix_le hsu
        rw [gdist_comm] at t2
        have t3 := gdist_le_of_prefix (List.prefix_append p [!b])
            ((List.prefix_append _ _).trans hpb)
        simp only [List.length_append, List.length_singleton] at t2 t3 hl
        omega
    · refine Finset.mem_image.mpr ⟨o.2.drop p.length, mem_allLists (by simp; omega), ?_⟩
      have : (p ++ [!b]).take ((p ++ [!b]).length - 1) = p := by simp
      rw [this]
      exact List.prefix_iff_eq_append.mp ((List.prefix_append _ _).trans hpb)
  choose! s hsF hsv using pick
  refine (Finset.card_le_mul_card_image (f := fun o : List Bool × List Bool => (o.1, s o)) B
    (2 ^ (ℓ + 1)) ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card fun n hn => ?_))
  · intro n hn
    have hsub : (B.filter fun o => (o.1, s o) = n) ⊆
        ((allLists ℓ).image (n.2.take (n.2.length - 1) ++ ·)).image (fun v => (n.1, v)) := by
      intro o ho
      obtain ⟨hoB, he⟩ := Finset.mem_filter.mp ho
      refine Finset.mem_image.mpr ⟨o.2, ?_, by rw [← he]⟩
      rw [← he]; exact hsv o hoB
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (Finset.card_image_le.trans ?_))
    have := card_allLists ℓ; omega
  · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hn
    exact hsF o ho

variable (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))

include hL₁ in
theorem edge_of_sep {f : List Bool} {S : Finset X} (h : Sep₁ T₁ f S) : f ∈ edgesT T₁ := by
  obtain ⟨x, -, -, -, hfx, -⟩ := h
  have hx0 : uaddr T₁ x ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ x))
  obtain ⟨hp, h0, h1⟩ := (mem_ancE_iff hx0).mp hfx
  exact List.mem_toFinset.mpr ((mem_uaddrs_iff T₁ f).mpr ⟨h0, h1,
    usub_isSome_of_prefix hp h0 (by rw [usub_uaddr (hL₁ x)]; rfl)⟩)

/- The clade of a canonical vertex realized by an edge is one of its two sides. -/
theorem clade_side {S : Finset X} {v f : List Bool} (hR : Realizes T₀ T₁ S v f)
    (hne : (cladeOf T₀ S v).Nonempty) :
    cladeOf T₀ S v = S.filter (fun a => f ∈ ancE (uaddr T₁ a)) ∨
      cladeOf T₀ S v = S.filter (fun a => f ∉ ancE (uaddr T₁ a)) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀S, ha₀v⟩ := Finset.mem_filter.mp ha₀
  have key : ∀ a ∈ S, (v <+: uaddr T₀ a ↔ (f ∈ ancE (uaddr T₁ a) ↔ f ∈ ancE (uaddr T₁ a₀))) :=
    fun a ha => by have := hR a ha a₀ ha₀S; tauto
  by_cases hf : f ∈ ancE (uaddr T₁ a₀)
  · left; ext a; simp only [cladeOf, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((key a h1).mp h2).mpr hf⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (key a h1).mpr ⟨fun _ => hf, fun _ => h2⟩⟩⟩
  · right; ext a; simp only [cladeOf, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => hf (((key a h1).mp h2).mp h)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (key a h1).mpr ⟨fun h => absurd h h2, fun h => absurd h hf⟩⟩⟩

include hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM in
/- Every overlap pair shares a realizing edge with an overlap pair of another cluster. -/
theorem exists_cross (hℓ : 3 ≤ ℓ) {o : List Bool × List Bool} (ho : o ∈ Opairs ℓ M T₀ T₁) :
    ∃ f, ∃ o' ∈ Opairs ℓ M T₀ T₁, o'.1 ≠ o.1 ∧ Real ℓ M T₀ T₁ o f ∧ Real ℓ M T₀ T₁ o' f := by
  have ho' := ho
  simp only [Opairs, Finset.mem_filter, Finset.mem_product] at ho'
  obtain ⟨⟨hc, -⟩, ⟨hne, hns, -⟩, f, hR, c', hc', hcc, hsep⟩ := ho'
  have hfe := edge_of_sep hL₁ hsep
  obtain ⟨x, hx, x', hx', hfx, hfx'⟩ := hsep
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨v', ⟨y, hy, hyv⟩, ⟨y', hy', hy'v⟩, hR'⟩ := realize hpos₀ hpos₁ hL₀ hL₁
    (scl_match ℓ M hL₀ hnd₀ hℓ hMM b) hx hx' hfx hfx'
  have hne1 : (cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ b)) v').Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyv⟩⟩
  have hne2 : cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ b)) v' ≠ Scl ℓ M T₀ (croot ℓ M T₀ b) := by
    intro h; rw [← h] at hy'; exact hy'v (Finset.mem_filter.mp hy').2
  obtain ⟨v'', hC, hR'', -⟩ := exists_canon hR' hne1 hne2
  -- the edge separates two leaves of the first cluster
  obtain ⟨a, ha⟩ := hne
  obtain ⟨a', ha'S, ha'⟩ : ∃ a' ∈ Scl ℓ M T₀ o.1, a' ∉ cladeOf T₀ (Scl ℓ M T₀ o.1) o.2 := by
    by_contra h; push Not at h
    exact hns (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
  obtain ⟨haS, hav⟩ := Finset.mem_filter.mp ha
  have ha'v : ¬o.2 <+: uaddr T₀ a' := fun h => ha' (Finset.mem_filter.mpr ⟨ha'S, h⟩)
  have hsep' : Sep₁ T₁ f (Scl ℓ M T₀ o.1) := sep_of_not_iff haS ha'S fun h =>
    ha'v (((hR a haS a' ha'S).mpr h).mp hav)
  refine ⟨f, (croot ℓ M T₀ b, v''), ?_, hcc, ⟨hfe, hR⟩, ⟨hfe, hR''⟩⟩
  simp only [Opairs, Finset.mem_filter, Finset.mem_product]
  obtain ⟨z, hz⟩ := hC.1
  exact ⟨⟨hc', mem_vset (List.mem_toFinset.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp hz).1).1) (Finset.mem_filter.mp hz).2⟩, hC, f, hR'', o.1, hc,
    Ne.symm hcc, hsep'⟩

open scoped Classical in
include hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM in
/- **Good pairs that are not useful are few** (the counterpart, for overlap pairs, of the source's
§5.6, step 2): each shares a realizing edge with a pair that is not good, and at most two good
pairs of one cluster share an edge. -/
theorem count_nonuseful (hℓ : 3 ≤ ℓ) {f g : ℝ} (hf : 0 < f)
    (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
    (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g) {L₀ : ℕ}
    (hL₀' : g * (2 * ℓ + 1) < f * (L₀ + 1)) (C : ℕ) :
    ((Opairs ℓ M T₀ T₁).filter fun o => Good ℓ M T₀ T₁ C o ∧ ¬Useful ℓ M T₀ T₁ C o).card ≤
      2 * (L₀ * ((Opairs ℓ M T₀ T₁).filter fun o => ¬Good ℓ M T₀ T₁ C o).card) := by
  set O := Opairs ℓ M T₀ T₁
  set D := O.filter fun o => ¬Good ℓ M T₀ T₁ C o
  set NU := O.filter fun o => Good ℓ M T₀ T₁ C o ∧ ¬Useful ℓ M T₀ T₁ C o
  have pick : ∀ o ∈ NU, ∃ q : (List Bool × List Bool) × List Bool, q.1 ∈ D ∧ q.1.1 ≠ o.1 ∧
      Real ℓ M T₀ T₁ o q.2 ∧ Real ℓ M T₀ T₁ q.1 q.2 := by
    intro o ho
    obtain ⟨hoO, hg, hnu⟩ := Finset.mem_filter.mp ho
    obtain ⟨f', o', ho', hne, h1, h2⟩ := exists_cross ℓ M hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM hℓ hoO
    refine ⟨(o', f'), Finset.mem_filter.mpr ⟨ho', fun hg' => hnu ⟨hg, o', ho', hg', hne, f', h1,
      h2⟩⟩, hne, h1, h2⟩
  choose! φ hφD hφne hφ1 hφ2 using pick
  set Tg := D.biUnion fun o' => ((edgesT T₁).filter fun e =>
    Realizes T₀ T₁ (Scl ℓ M T₀ o'.1) o'.2 e).image fun e => (o', e)
  have himg : NU.image φ ⊆ Tg := by
    intro q hq
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_biUnion.mpr ⟨(φ o).1, hφD o ho, Finset.mem_image.mpr ⟨(φ o).2,
      Finset.mem_filter.mpr (hφ2 o ho), rfl⟩⟩
  have hTg : Tg.card ≤ L₀ * D.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun o' ho' => Finset.card_image_le.trans ?_
    have := (Finset.mem_filter.mp ho').1
    exact realizers_le ℓ M hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM hℓ hf hfg₀ hfg₁ hL₀' (c := o'.1)
      (v := o'.2) this
  refine (Finset.card_le_mul_card_image NU 2 ?_).trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card himg).trans hTg))
  intro q hq
  -- the fiber lies in one cluster and has at most two clades
  obtain ⟨o₀, ho₀, rfl⟩ := Finset.mem_image.mp hq
  set Fb := NU.filter fun o => φ o = φ o₀
  have same : ∀ o ∈ Fb, o.1 = o₀.1 := by
    intro o ho
    obtain ⟨hoNU, he⟩ := Finset.mem_filter.mp ho
    by_contra hne
    obtain ⟨hoO, hg, hnu⟩ := Finset.mem_filter.mp hoNU
    obtain ⟨-, hg₀, -⟩ := Finset.mem_filter.mp ho₀
    have r1 := hφ1 o hoNU
    have r0 := hφ1 o₀ ho₀
    rw [he] at r1
    exact hnu ⟨hg, o₀, (Finset.mem_filter.mp ho₀).1, hg₀, Ne.symm hne, (φ o₀).2, r1, r0⟩
  set S := Scl ℓ M T₀ o₀.1
  set e := (φ o₀).2
  have hsub : Fb.image (fun o : List Bool × List Bool => cladeOf T₀ S o.2) ⊆
      {S.filter (fun a => e ∈ ancE (uaddr T₁ a)), S.filter (fun a => e ∉ ancE (uaddr T₁ a))} := by
    intro A hA
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hoNU, he⟩ := Finset.mem_filter.mp ho
    have hoO := (Finset.mem_filter.mp hoNU).1
    have hoO' := hoO
    simp only [O, Opairs, Finset.mem_filter] at hoO'
    have r1 := hφ1 o hoNU
    rw [he] at r1
    have hR : Realizes T₀ T₁ S o.2 e := by
      have := r1.2; rw [same o ho] at this; exact this
    have hcn : (cladeOf T₀ S o.2).Nonempty := by
      have := hoO'.2.1.1; rw [same o ho] at this; exact this
    rcases clade_side hR hcn with k | k <;> simp [k]
  have hinj : Set.InjOn (fun o : List Bool × List Bool => cladeOf T₀ S o.2) Fb := by
    intro o ho o' ho' h
    have c1 := same o ho
    have c2 := same o' ho'
    have l1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1)
    have l2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp ho').1).1)
    simp only [O, Opairs, Finset.mem_filter] at l1 l2
    have v1 := l1.2.1.2.2
    have v2 := l2.2.1.2.2
    rw [c1] at v1; rw [c2] at v2
    simp only at h
    exact Prod.ext (c1.trans c2.symm) (by rw [v1, v2, h])
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

open scoped Classical in
include hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM in
/- **At least half of the overlap pairs are useful** for a large enough depth. -/
theorem useful_half (hℓ : 3 ≤ ℓ) {f g : ℝ} (hf : 0 < f)
    (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
    (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g) {L₀ : ℕ}
    (hL₀' : g * (2 * ℓ + 1) < f * (L₀ + 1)) {C : ℕ} (hC : ℓ ≤ C)
    (hCF : 2 * ((1 + 2 * L₀) * (1 + 2 ^ (ℓ + 1))) * C ≤ (2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1) :
    (Opairs ℓ M T₀ T₁).card ≤
      2 * ((Opairs ℓ M T₀ T₁).filter fun o => Useful ℓ M T₀ T₁ C o).card := by
  have hA := count_notA ℓ M hL₀ (T₁ := T₁) C
  have hB := count_notB ℓ M hL₀ hnd₀ (T₁ := T₁) (by omega) C
  have hN := count_nonuseful ℓ M hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM hℓ hf hfg₀ hfg₁ hL₀' C
  have hF := full_total ℓ M hpos₀ hpos₁ hL₀ hL₁ hnd₀ hMM hℓ hC (T₁ := T₁)
  set O := Opairs ℓ M T₀ T₁
  set FA := (CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
    Full ℓ M T₀ T₁ n.1 n.2 C
  set K := (1 + 2 * L₀) * (1 + 2 ^ (ℓ + 1))
  -- not good: not good below, or not good beside
  have hG : (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card ≤ (1 + 2 ^ (ℓ + 1)) * FA.card := by
    have hsub : (O.filter fun o => ¬Good ℓ M T₀ T₁ C o) ⊆
        (O.filter fun o => ¬GoodA ℓ M T₀ T₁ C o) ∪ (O.filter fun o => ¬GoodB ℓ M T₀ T₁ C o) := by
      intro o ho
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ho
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hA' : GoodA ℓ M T₀ T₁ C o
      · exact Or.inr ⟨h1, fun hB' => h2 ⟨hA', hB'⟩⟩
      · exact Or.inl ⟨h1, hA'⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [add_mul, one_mul]
    omega
  -- splitting the overlap set
  have hsplit : O.card ≤ (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card +
      (O.filter fun o => Good ℓ M T₀ T₁ C o ∧ ¬Useful ℓ M T₀ T₁ C o).card +
      (O.filter fun o => Useful ℓ M T₀ T₁ C o).card := by
    have hsub : O ⊆ ((O.filter fun o => ¬Good ℓ M T₀ T₁ C o) ∪
        (O.filter fun o => Good ℓ M T₀ T₁ C o ∧ ¬Useful ℓ M T₀ T₁ C o)) ∪
          (O.filter fun o => Useful ℓ M T₀ T₁ C o) := by
      intro o ho
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : Good ℓ M T₀ T₁ C o
      · by_cases h2 : Useful ℓ M T₀ T₁ C o
        · exact Or.inr ⟨ho, h2⟩
        · exact Or.inl (Or.inr ⟨ho, h1, h2⟩)
      · exact Or.inl (Or.inl ⟨ho, h1⟩)
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact this
  -- the full vertices are few
  have hFA : 2 * K * FA.card ≤ O.card := by
    have h1 : 2 * K * C * FA.card ≤ ((2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1) * FA.card :=
      Nat.mul_le_mul_right _ hCF
    have h2 : C * (2 * K * FA.card) ≤ C * O.card := by
      calc C * (2 * K * FA.card) = 2 * K * C * FA.card := by ring
        _ ≤ _ := h1
        _ ≤ C * O.card := hF
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hNG : (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card +
      (O.filter fun o => Good ℓ M T₀ T₁ C o ∧ ¬Useful ℓ M T₀ T₁ C o).card ≤ K * FA.card := by
    have : (1 + 2 * L₀) * (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card ≤
        (1 + 2 * L₀) * ((1 + 2 ^ (ℓ + 1)) * FA.card) := Nat.mul_le_mul_left _ hG
    have e : (1 + 2 * L₀) * ((1 + 2 ^ (ℓ + 1)) * FA.card) = K * FA.card := by ring
    have e2 : (1 + 2 * L₀) * (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card =
        (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card +
          2 * (L₀ * (O.filter fun o => ¬Good ℓ M T₀ T₁ C o).card) := by ring
    omega
  have e3 : 2 * K * FA.card = 2 * (K * FA.card) := by ring
  omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
