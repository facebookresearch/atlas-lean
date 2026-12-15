/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CaseTwoPanels

/-!
# Batteries from overlap pairs

Each useful overlap pair, with each of its realizing edges crossed by at least two clusters of
useful pairs, gives a good panel, paired with the useful pair of the next such cluster. Few of
these panels share a root, so sparsification turns them into a battery of size comparable to the
overlap set.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]
variable {T₀ T₁ : UTree X}

variable (T₀) in
/- The cluster of the leaves of the pruned subtree at a vertex. -/
noncomputable def clOf (x : List Bool) : List Bool :=
  (gpA ℓ M T₀ x).elim [] fun W => (W.labels.head?).elim [] (croot ℓ M T₀)

theorem clOf_eq {x c : List Bool} {W : RTreeU X} (h : gpA ℓ M T₀ x = some W)
    (hW : ∀ y ∈ W.labels, y ∈ Scl ℓ M T₀ c) : clOf ℓ M T₀ x = c := by
  unfold clOf
  rw [h]
  change (W.labels.head?).elim [] (croot ℓ M T₀) = c
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' W)
  rcases hl : W.labels with _ | ⟨z, zs⟩
  · rw [hl] at hy; simp at hy
  · simp only [List.head?_cons, Option.elim]
    exact (Finset.mem_filter.mp (hW z (by rw [hl]; simp))).2

open scoped Classical in
/- At most two overlap pairs of one cluster share a realizing edge. -/
theorem card_same_real (c e : List Bool) :
    ((Opairs ℓ M T₀ T₁).filter fun o => o.1 = c ∧ Real ℓ M T₀ T₁ o e).card ≤ 2 := by
  set Fb := (Opairs ℓ M T₀ T₁).filter fun o => o.1 = c ∧ Real ℓ M T₀ T₁ o e
  set S := Scl ℓ M T₀ c
  have hsub : Fb.image (fun o : List Bool × List Bool => cladeOf T₀ S o.2) ⊆
      {S.filter (fun a => e ∈ ancE (uaddr T₁ a)), S.filter (fun a => e ∉ ancE (uaddr T₁ a))} := by
    intro A hA
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hoO, hc, hR⟩ := Finset.mem_filter.mp ho
    have hoO' := hoO
    simp only [Opairs, Finset.mem_filter] at hoO'
    have hR' : Realizes T₀ T₁ S o.2 e := by have := hR.2; rw [hc] at this; exact this
    have hcn : (cladeOf T₀ S o.2).Nonempty := by
      have := hoO'.2.1.1; rw [hc] at this; exact this
    rcases clade_side hR' hcn with k | k <;> simp [k]
  have hinj : Set.InjOn (fun o : List Bool × List Bool => cladeOf T₀ S o.2) Fb := by
    intro o ho o' ho' h
    obtain ⟨l1, c1, -⟩ := Finset.mem_filter.mp ho
    obtain ⟨l2, c2, -⟩ := Finset.mem_filter.mp ho'
    simp only [Opairs, Finset.mem_filter] at l1 l2
    have v1 := l1.2.1.2.2
    have v2 := l2.2.1.2.2
    rw [c1] at v1; rw [c2] at v2
    simp only at h
    exact Prod.ext (c1.trans c2.symm) (by rw [v1, v2, h])
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

variable (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
  {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
  (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)
  {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ₀ : ∀ w ∈ utreeEdgeLengths T₀, ∃ m : ℕ, w = m * Δ)
  (hΔ₁ : ∀ w ∈ utreeEdgeLengths T₁, ∃ m : ℕ, w = m * Δ)

open scoped Classical in
include hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hf hfg₀ hfg₁ hΔ0 hΔ₀ hΔ₁ in
/- **Case II** (the large-overlap case of the source's proof of Proposition 3, §5.6, by a route
derived here): the overlap pairs give a battery of comparable size. -/
theorem caseTwo_battery (hℓ : 4 ≤ ℓ) {L₀ : ℕ} (hL₀' : g * (2 * ℓ + 1) < f * (L₀ + 1)) {C : ℕ}
    (hC : ℓ ≤ C)
    (hCF : 2 * ((1 + 2 * L₀) * (1 + 2 ^ (ℓ + 1))) * C ≤ (2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1)
    {Γ γt D : ℕ} (hΓ : g * (4 * C + 16 * ℓ + 10) < f * Γ) (hD1 : 2 * γt + 4 * ℓ + 6 ≤ D)
    (hD2 : g * ℓ < f * (D - γt - 2 : ℕ)) (hD3 : f * (2 * (γt + 2) : ℕ) + 4 * ℓ * g < f * D) :
    ∃ I, Nonempty (Battery T₀ T₁ ℓ 5 Γ γt Δ I) ∧
      (Opairs ℓ M T₀ T₁).card ≤ 2 * (4 * ((D + 2) * 2 ^ (D + 2)) *
        (3 * L₀ * ((C + 5 * ℓ + 3 + 2) * 2 ^ (C + 5 * ℓ + 3 + 2))) * I) := by
  have hℓ3 : 3 ≤ ℓ := by omega
  have hhalf := useful_half ℓ M hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM hℓ3 hf hfg₀ hfg₁ hL₀' hC hCF
  set O := Opairs ℓ M T₀ T₁
  set U := O.filter fun o => Useful ℓ M T₀ T₁ C o
  let Cl : List Bool → Finset (List Bool) := fun e =>
    (U.filter fun o => Real ℓ M T₀ T₁ o e).image Prod.fst
  set P := (U ×ˢ edgesT T₁).filter fun q => Real ℓ M T₀ T₁ q.1 q.2 ∧ 2 ≤ (Cl q.2).card
  -- useful pairs and the realizing edges they share
  have memU : ∀ o ∈ U, o ∈ O ∧ Useful ℓ M T₀ T₁ C o := fun o ho => Finset.mem_filter.mp ho
  have hUP : U.card ≤ P.card := by
    have pick : ∀ o ∈ U, ∃ e, (o, e) ∈ P := by
      intro o ho
      obtain ⟨hoO, hg, o', ho', hg', hne, e, he, he'⟩ := memU o ho
      have ho'U : o' ∈ U := Finset.mem_filter.mpr ⟨ho', hg', o, hoO, hg, Ne.symm hne, e, he', he⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ho, he.1⟩, he, ?_⟩⟩
      have h1 : o.1 ∈ Cl e := Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, he⟩, rfl⟩
      have h2 : o'.1 ∈ Cl e := Finset.mem_image.mpr ⟨o', Finset.mem_filter.mpr ⟨ho'U, he'⟩, rfl⟩
      exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, Ne.symm hne⟩
    choose! ef hef using pick
    exact Finset.card_le_card_of_injOn (fun o => (o, ef o)) (fun o ho => hef o ho)
      (fun a _ b _ h => (Prod.mk.inj h).1)
  -- the partner: the useful pair of the next cluster crossing the edge
  have hpart : ∀ q ∈ P, ∃ o' ∈ U, o'.1 = cyc (Cl q.2).toList q.1.1 ∧ Real ℓ M T₀ T₁ o' q.2 := by
    intro q hq
    obtain ⟨hqU, hqr, hq2⟩ := Finset.mem_filter.mp hq
    have hmem : q.1.1 ∈ (Cl q.2).toList := Finset.mem_toList.mpr (Finset.mem_image.mpr
      ⟨q.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqU).1, hqr⟩, rfl⟩)
    have hc := cyc_mem hmem
    rw [Finset.mem_toList] at hc
    obtain ⟨o', ho', he⟩ := Finset.mem_image.mp hc
    exact ⟨o', (Finset.mem_filter.mp ho').1, he, (Finset.mem_filter.mp ho').2⟩
  choose! pt hptU hpt1 hpt2 using hpart
  have hptne : ∀ q ∈ P, (pt q).1 ≠ q.1.1 := by
    intro q hq
    obtain ⟨hqU, hqr, hq2⟩ := Finset.mem_filter.mp hq
    rw [hpt1 q hq]
    exact cyc_ne (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_image.mpr
      ⟨q.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqU).1, hqr⟩, rfl⟩))
      (by rw [Finset.length_toList]; exact hq2)
  -- the panels
  have hpan : ∀ q ∈ P, ∃ R : RawPanel ℓ M T₀ T₁,
      0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      ∃ S SZ, PanelIn ℓ M R S SZ ∧ CleanPiece ℓ M T₀ T₁ S ∧ CleanPiece ℓ M T₀ T₁ SZ ∧
        S ⊆ Scl ℓ M T₀ q.1.1 ∧ SZ ⊆ Scl ℓ M T₀ (pt q).1 ∧
        gdist R.y₀ q.1.2 ≤ C + 5 * ℓ + 3 ∧ gdist R.z₀ (pt q).2 ≤ C + 5 * ℓ + 3 ∧
        edist T₁ R.y₁ R.z₁ ≤ g * (4 * C + 16 * ℓ + 10) := by
    intro q hq
    obtain ⟨hqU, hqr, -⟩ := Finset.mem_filter.mp hq
    obtain ⟨hoO, hg, -⟩ := memU q.1 (Finset.mem_product.mp hqU).1
    obtain ⟨hpO, hpg, -⟩ := memU (pt q) (hptU q hq)
    have hcr : ∀ {o : List Bool × List Bool}, o ∈ O → o.1 ∈ CR ℓ M T₀ := fun ho => by
      simp only [O, Opairs, Finset.mem_filter, Finset.mem_product] at ho; exact ho.1.1
    exact pair_panel ℓ M hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hf hfg₀ hℓ3 C hg hpg (hcr hoO)
      (hcr hpO) (Ne.symm (hptne q hq)) hqr (hpt2 q hq)
  have hpan' : ∀ q : {q // q ∈ P}, ∃ R : RawPanel ℓ M T₀ T₁,
      0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      ∃ S SZ, PanelIn ℓ M R S SZ ∧ CleanPiece ℓ M T₀ T₁ S ∧ CleanPiece ℓ M T₀ T₁ SZ ∧
        S ⊆ Scl ℓ M T₀ q.1.1.1 ∧ SZ ⊆ Scl ℓ M T₀ (pt q.1).1 ∧
        gdist R.y₀ q.1.1.2 ≤ C + 5 * ℓ + 3 ∧ gdist R.z₀ (pt q.1).2 ≤ C + 5 * ℓ + 3 ∧
        edist T₁ R.y₁ R.z₁ ≤ g * (4 * C + 16 * ℓ + 10) := fun q => hpan q.1 q.2
  choose R hRgap S SZ hRin hS hSZ hSc hSZc hRy hRz hRe using hpan'
  -- the good panels
  have valid : ∀ q, (∃ t, usub T₀ (R q).y₀ = some t) ∧ (∃ t, usub T₀ (R q).z₀ = some t) ∧
      (∃ t, usub T₁ (R q).y₁ = some t) ∧ (∃ t, usub T₁ (R q).z₁ = some t) := by
    intro q
    obtain ⟨⟨RY', hRY', -, -⟩, ⟨RZ', hRZ', -, -⟩, -⟩ := (R q).pair₀
    obtain ⟨⟨RY₁, hRY₁, -⟩, ⟨RZ₁, hRZ₁, -⟩, -⟩ := (R q).pair₁
    exact ⟨usub_of_testTree hRY', usub_of_testTree hRZ', usub_of_testTree hRY₁,
      usub_of_testTree hRZ₁⟩
  have prox : ∀ q, gdist (R q).y₁ (R q).z₁ < Γ := by
    intro q
    obtain ⟨-, -, ⟨t3, ht3⟩, ⟨t4, ht4⟩⟩ := valid q
    have k1 := edist_ge (fun w hw => (hfg₁ w hw).1) ht3 ht4
    have k2 := hRe q
    have k3 : f * gdist (R q).y₁ (R q).z₁ < f * Γ := by linarith
    have k4 : (gdist (R q).y₁ (R q).z₁ : ℝ) < Γ := lt_of_mul_lt_mul_left k3 hf.le
    exact_mod_cast k4
  let GP : {q // q ∈ P} → GoodPanel ℓ M T₀ T₁ Γ Δ := fun q =>
    { R q with
      gap := by
        obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩, ⟨t4, ht4⟩⟩ := valid q
        exact gap_ge hΔ0 hΔ₀ hΔ₁ ht1 ht2 ht3 ht4 (hRgap q)
      prox := Or.inr (prox q)
      cleanY := (hS q).mono ℓ M fun x hx => (hRin q).2.2.1 x (List.mem_toFinset.mp hx)
      cleanZ := (hSZ q).mono ℓ M fun x hx => (hRin q).2.2.2 x (List.mem_toFinset.mp hx) }
  set Dx := C + 5 * ℓ + 3
  set K₀ := 3 * L₀ * ((Dx + 2) * 2 ^ (Dx + 2))
  -- the overlap pairs near a vertex
  let Near : List Bool → Finset (List Bool × List Bool) := fun x =>
    O.filter fun o => o.1 = clOf ℓ M T₀ x ∧ o.2 ∈ ballSet x Dx
  have hNear : ∀ x, (Near x).card ≤ (Dx + 2) * 2 ^ (Dx + 2) := by
    intro x
    refine le_trans ?_ (card_ballSet x Dx)
    rw [← Finset.card_image_of_injOn (f := Prod.snd) (fun a ha b hb h => by
      have h1 := (Finset.mem_filter.mp ha).2.1
      have h2 := (Finset.mem_filter.mp hb).2.1
      exact Prod.ext (h1.trans h2.symm) h)]
    exact Finset.card_le_card fun v hv => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp ho).2.2
  have hreal : ∀ o ∈ O, ((edgesT T₁).filter fun e => Real ℓ M T₀ T₁ o e).card ≤ L₀ := by
    intro o ho
    refine le_trans (Finset.card_le_card fun e he => ?_) (realizers_le ℓ M hL₀ hnd₀ hL₁ hpos₀
      hpos₁ hMM hℓ3 hf hfg₀ hfg₁ hL₀' (c := o.1) (v := o.2) ho)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨h1, h2.2⟩
  have hm₀ : ∀ x, (Finset.univ.filter fun q : {q // q ∈ P} => x ∈ (GP q).roots₀).card ≤ K₀ := by
    intro x
    -- roots at `x` come from a pair near `x` or a partner near `x`
    have hsub : (Finset.univ.filter fun q : {q // q ∈ P} => x ∈ (GP q).roots₀).map
        (Function.Embedding.subtype _) ⊆ (P.filter fun q => q.1 ∈ Near x) ∪
          (P.filter fun q => pt q ∈ Near x) := by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      have hroot := (Finset.mem_filter.mp hq').2
      simp only [GP, GoodPanel.roots₀, Finset.mem_insert, Finset.mem_singleton] at hroot
      obtain ⟨hqU, -, -⟩ := Finset.mem_filter.mp q'.2
      rw [Finset.mem_union]
      rcases hroot with h | h
      · left
        refine Finset.mem_filter.mpr ⟨q'.2, Finset.mem_filter.mpr ⟨(memU _
          (Finset.mem_product.mp hqU).1).1, ?_, mem_ballSet (by rw [h]; exact hRy q')⟩⟩
        rw [h]
        exact (clOf_eq ℓ M (R q').gY fun y hy => hSc q' ((hRin q').2.2.1 y hy)).symm
      · right
        refine Finset.mem_filter.mpr ⟨q'.2, Finset.mem_filter.mpr ⟨(memU _ (hptU _ q'.2)).1, ?_,
          mem_ballSet (by rw [h]; exact hRz q')⟩⟩
        rw [h]
        exact (clOf_eq ℓ M (R q').gZ fun y hy => hSZc q' ((hRin q').2.2.2 y hy)).symm
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have a1 : (P.filter fun q => q.1 ∈ Near x).card ≤ L₀ * (Near x).card := by
      have hs : (P.filter fun q => q.1 ∈ Near x) ⊆ (Near x).biUnion fun o =>
          ((edgesT T₁).filter fun e => Real ℓ M T₀ T₁ o e).image fun e => (o, e) := by
        intro q hq
        obtain ⟨hqP, hqN⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqU, hqr, -⟩ := Finset.mem_filter.mp hqP
        exact Finset.mem_biUnion.mpr ⟨q.1, hqN, Finset.mem_image.mpr ⟨q.2,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqU).2, hqr⟩, rfl⟩⟩
      refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun o ho => Finset.card_image_le.trans
        (hreal o (Finset.mem_filter.mp ho).1)
    have a2 : (P.filter fun q => pt q ∈ Near x).card ≤ 2 * L₀ * (Near x).card := by
      have hs : (P.filter fun q => pt q ∈ Near x) ⊆ (Near x).biUnion fun o' =>
          ((edgesT T₁).filter fun e => Real ℓ M T₀ T₁ o' e).biUnion fun e =>
            P.filter fun q => pt q = o' ∧ q.2 = e := by
        intro q hq
        obtain ⟨hqP, hqN⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqU, -, -⟩ := Finset.mem_filter.mp hqP
        exact Finset.mem_biUnion.mpr ⟨pt q, hqN, Finset.mem_biUnion.mpr ⟨q.2,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqU).2, hpt2 q hqP⟩,
          Finset.mem_filter.mpr ⟨hqP, rfl, rfl⟩⟩⟩
      have fib : ∀ o' e, (P.filter fun q => pt q = o' ∧ q.2 = e).card ≤ 2 := by
        intro o' e
        rcases (P.filter fun q => pt q = o' ∧ q.2 = e).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
        · rw [h0]; simp
        obtain ⟨hq₀P, hq₀p, hq₀e⟩ := Finset.mem_filter.mp hq₀
        refine le_trans ?_ (card_same_real ℓ M (T₀ := T₀) (T₁ := T₁) q₀.1.1 e)
        rw [← Finset.card_image_of_injOn (f := Prod.fst) (fun a ha b hb h => by
          have h1 := (Finset.mem_filter.mp ha).2.2
          have h2 := (Finset.mem_filter.mp hb).2.2
          exact Prod.ext h (h1.trans h2.symm))]
        refine Finset.card_le_card fun o ho => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ho
        obtain ⟨hqP, hqp, hqe⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqU, hqr, -⟩ := Finset.mem_filter.mp hqP
        refine Finset.mem_filter.mpr ⟨(memU _ (Finset.mem_product.mp hqU).1).1, ?_, by
          rw [← hqe]; exact hqr⟩
        -- the cyclic successor is injective
        have e1 := hpt1 q hqP
        have e2 := hpt1 q₀ hq₀P
        rw [hqp] at e1; rw [hq₀p] at e2
        rw [hqe] at e1; rw [hq₀e] at e2
        have m1 : q.1.1 ∈ (Cl e).toList := Finset.mem_toList.mpr (Finset.mem_image.mpr
          ⟨q.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqU).1, hqe ▸ hqr⟩, rfl⟩)
        obtain ⟨hq₀U, hq₀r, -⟩ := Finset.mem_filter.mp hq₀P
        have m2 : q₀.1.1 ∈ (Cl e).toList := Finset.mem_toList.mpr (Finset.mem_image.mpr
          ⟨q₀.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hq₀U).1, hq₀e ▸ hq₀r⟩, rfl⟩)
        exact cyc_inj (Finset.nodup_toList _) m1 m2 (e1.symm.trans e2)
      refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ o' ∈ Near x, (((edgesT T₁).filter fun e => Real ℓ M T₀ T₁ o' e).biUnion fun e =>
            P.filter fun q => pt q = o' ∧ q.2 = e).card
          ≤ ∑ o' ∈ Near x, 2 * L₀ := Finset.sum_le_sum fun o' ho' =>
            Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun e _ => fib o' e).trans (by
              rw [Finset.sum_const, smul_eq_mul]
              have := hreal o' (Finset.mem_filter.mp ho').1
              nlinarith))
        _ = 2 * L₀ * (Near x).card := by rw [Finset.sum_const, smul_eq_mul]; ring
    have := hNear x
    calc (P.filter fun q => q.1 ∈ Near x).card + (P.filter fun q => pt q ∈ Near x).card
        ≤ L₀ * (Near x).card + 2 * L₀ * (Near x).card := by omega
      _ = 3 * L₀ * (Near x).card := by ring
      _ ≤ K₀ := Nat.mul_le_mul_left _ this
  -- a root of `T#` determines the corresponding root of `T⁰`
  have corr : ∀ (q : {q // q ∈ P}) (x₁ : List Bool), x₁ ∈ (GP q).roots₁ →
      ∃ u c Su, u ∈ (GP q).roots₀ ∧ Cand T₀ T₁ Su u x₁ ∧ CleanPiece ℓ M T₀ T₁ Su ∧
        Su ⊆ Scl ℓ M T₀ c ∧ c ∈ CR ℓ M T₀ := by
    intro q x₁ hx
    have hcr : ∀ {o : List Bool × List Bool}, o ∈ O → o.1 ∈ CR ℓ M T₀ := fun ho => by
      simp only [O, Opairs, Finset.mem_filter, Finset.mem_product] at ho; exact ho.1.1
    obtain ⟨hqU, -, -⟩ := Finset.mem_filter.mp q.2
    simp only [GP, GoodPanel.roots₁, GoodPanel.roots₀, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨(R q).y₀, q.1.1.1, S q, Or.inl rfl, (hRin q).1, hS q, hSc q,
        hcr (memU _ (Finset.mem_product.mp hqU).1).1⟩
    · exact ⟨(R q).z₀, (pt q.1).1, SZ q, Or.inr rfl, (hRin q).2.1, hSZ q, hSZc q,
        hcr (memU _ (hptU _ q.2)).1⟩
  have hm₁ : ∀ x, (Finset.univ.filter fun q : {q // q ∈ P} => x ∈ (GP q).roots₁).card ≤ K₀ := by
    intro x
    rcases (Finset.univ.filter fun q : {q // q ∈ P} => x ∈ (GP q).roots₁).eq_empty_or_nonempty
      with h0 | ⟨q₀, hq₀⟩
    · rw [h0]; simp
    obtain ⟨u₀, c₀, S₀, hu₀, hC₀, hS₀, hS₀c, hc₀⟩ := corr q₀ x (Finset.mem_filter.mp hq₀).2
    refine le_trans (Finset.card_le_card fun q hq => ?_) (hm₀ u₀)
    obtain ⟨u, c, Su, hu, hC, hSu, hSuc, hc⟩ := corr q x (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hcc : c = c₀
    · subst hcc
      obtain ⟨z0, -, rfl⟩ := Finset.mem_image.mp hc
      have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ3 hMM z0
      have e := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM (hC.mono hSuc) (hC₀.mono hS₀c)
      rw [edist_self] at e
      obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp (hC.valid hL₀ hL₁).1
      obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.mp (hC₀.valid hL₀ hL₁).1
      rw [← eq_of_edist_zero hpos₀ ht1 ht2 e.symm]
      exact hu
    · exact (cand_cleanPiece_unique ℓ M hL₀ hL₁ hSu hSuc hc₀ hS₀c (Ne.symm hcc) hC hC₀).elim
  obtain ⟨I, hB, hI⟩ := sparsify (Γ := Γ) (Δ := Δ) hℓ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀ hfg₁
    hMM hD1 hD2 hD3 Finset.univ GP K₀ hm₀ hm₁
  refine ⟨I, hB, ?_⟩
  have hcard : (Finset.univ : Finset {q // q ∈ P}).card = P.card := by simp
  rw [hcard] at hI
  calc O.card ≤ 2 * U.card := hhalf
    _ ≤ 2 * P.card := Nat.mul_le_mul_left _ hUP
    _ ≤ _ := Nat.mul_le_mul_left _ hI

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
