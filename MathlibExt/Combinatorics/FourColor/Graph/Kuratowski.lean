/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.ExpansionSplit
public import MathlibExt.Combinatorics.FourColor.Graph.Contractible
public import MathlibExt.Combinatorics.FourColor.Graph.NecklaceMinor
public import MathlibExt.Combinatorics.FourColor.Graph.Cyclic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Kuratowski's theorem for 3-connected graphs

Every 3-connected finite simple graph without `K₅` and `K₃,₃` minors has a planar rotation
system (`exists_planar_rotationSystem`). We follow C. Thomassen, *Kuratowski's theorem*,
J. Graph Theory 5 (1981) 225-241, in the combinatorial setting of rotation systems and the
hypermap Euler formula. By induction on the number of vertices: contract an edge `xy` keeping
3-connectivity (`exists_contractible_edge`), take a planar rotation system of the contraction,
and look at the neighbours of the merged vertex in rotation order. The faces around the merged
vertex form a necklace (`RotationSystem.exists_necklace`); if the neighbours of `x` and `y`
alternate, or three of them are common, the necklace yields a `K₃,₃` or `K₅` minor; otherwise
the neighbours of `x` form an interval (`exists_split_of_no_alternation`) and the merged vertex
expands back into the edge `xy` (`exists_planar_of_split`). The induction starts from the
complete graphs on at most four vertices.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function

/-- In a connected graph with at least two vertices no vertex is isolated. -/
theorem exists_adj_of_connected {V : Type} [Nontrivial V] {G : SimpleGraph V} (h : G.Connected)
    (v : V) : ∃ w, G.Adj v w :=
  exists_adj_iff_not_isIsolated.mpr (h.preconnected.not_isIsolated v)

/-- Every vertex of a 3-connected graph has at least three neighbours. -/
theorem three_le_card_neighborFinset {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexConnected 3) (v : V) :
    3 ≤ (G.neighborFinset v).card := by
  classical
  by_contra hlt
  push Not at hlt
  set S := G.neighborFinset v with hS
  have hconn := hG.connected_induce_compl S hlt
  have hvS : v ∉ (S : Set V) := by simp [hS]
  obtain ⟨u, huS, huv⟩ : ∃ u, u ∉ S ∧ u ≠ v := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ insert v S := fun u _ => by
      by_cases huv : u = v
      · simp [huv]
      · exact Finset.mem_insert_of_mem (by by_contra h; exact huv (hno u h))
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_univ] at this
    have := hG.card_gt
    omega
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨u, by simpa using huS⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ c _ h _ =>
    have hvc : G.Adj v c := h
    exact c.2 (by simpa [hS] using hvc)

/-- A vertex of a 3-connected graph has two neighbours other than any given vertex. -/
theorem exists_two_adj_of_isVertexConnected {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 3) (v x : V) :
    ∃ u u', u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ G.Adj v u ∧ G.Adj v u' := by
  classical
  have h3 := three_le_card_neighborFinset hG v
  have h2 : 1 < ((G.neighborFinset v).erase x).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := x)
    omega
  obtain ⟨u, hu, u', hu', huu'⟩ := Finset.one_lt_card.mp h2
  simp only [Finset.mem_erase, mem_neighborFinset] at hu hu'
  exact ⟨u, u', huu', hu.1, hu'.1, hu.2, hu'.2⟩

/-- A walk of `G / xy` avoiding the merged vertex is a walk of `G`. -/
theorem exists_walk_of_contract {V : Type} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    ∀ {a b : {v // v ≠ y}} (p : (contractEdge G x y).Walk a b), (∀ c ∈ p.support, (c : V) ≠ x) →
      ∃ q : G.Walk a b, ∀ v ∈ q.support, ∃ c ∈ p.support, (c : V) = v
  | a, _, .nil, _ => ⟨.nil, fun v hv => ⟨a, by simp, by
      simp only [Walk.support_nil, List.mem_singleton] at hv
      exact hv.symm⟩⟩
  | a, _, .cons (v := c) h p, hx => by
      obtain ⟨q, hq⟩ := exists_walk_of_contract hxy p fun c hc => hx c (by simp [hc])
      have hG : G.Adj a c := (contractEdge_adj_of_ne (hx a (by simp)) (hx c (by simp))).mp h
      refine ⟨.cons hG q, fun v hv => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨c', hc', rfl⟩ := hq v hv
        exact ⟨c', by simp [hc'], rfl⟩

/-- In a set of two elements, two elements different from a third coincide. -/
private theorem eq_of_card_eq_two {V : Type} [Fintype V] (h : Fintype.card V = 2) {u w v : V}
    (huv : u ≠ v) (hwv : w ≠ v) : u = w := by
  classical
  by_contra huw
  have : ({u, w, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, huv]), Finset.card_pair hwv]
  have := Finset.card_le_univ ({u, w, v} : Finset V)
  omega

/-- **Complete graphs on at most four vertices are planar.** Every complete graph on a finite
vertex set with between two and four elements has a planar rotation system. -/
theorem exists_planar_of_complete : ∀ n, 2 ≤ n → n ≤ 4 → ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n →
    (∀ u v, u ≠ v → G.Adj u v) → ∃ R : RotationSystem G, R.toHypermap.Planar := by
  intro n hn2
  induction n, hn2 using Nat.le_induction with
  | base =>
    intro _ V _ _ G _ hcard hG
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdart : ∀ d d' : G.Dart, d.fst = d'.fst → d = d' := fun d d' h =>
      Dart.ext _ _ (Prod.ext h (eq_of_card_eq_two hcard d.snd_ne_fst (h ▸ d'.snd_ne_fst)))
    let R : RotationSystem G :=
      { rot := 1
        fst_rot := fun _ => rfl
        sameCycle := fun d d' h => (hdart d d' h) ▸ SameCycle.refl _ _ }
    refine ⟨R, ?_⟩
    have hconn : G.Connected := by
      have hc : (⊤ : SimpleGraph V).Connected := connected_top
      refine (connected_iff _).mpr ⟨fun u v => ?_, hc.nonempty⟩
      by_cases huv : u = v
      · exact huv ▸ Reachable.refl _
      · exact (hG u v huv).reachable
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let d₀ : G.Dart := ⟨(a, b), hG a b hab⟩
    have hsymm : numOrbits (dartSymm G) = 1 := by
      unfold numOrbits
      have : Nonempty (Quotient (SameCycle.setoid (dartSymm G))) := ⟨⟦d₀⟧⟩
      refine le_antisymm (Finite.card_le_one_iff_subsingleton.mpr ⟨fun q₁ q₂ => ?_⟩) Nat.card_pos
      induction q₁ using Quotient.inductionOn with
      | h d =>
        induction q₂ using Quotient.inductionOn with
        | h d' =>
          refine Quotient.sound ?_
          by_cases h : d.fst = d'.fst
          · rw [hdart d d' h]
          · have hd' : d' = d.symm := Dart.ext _ _ (Prod.ext
              (eq_of_card_eq_two hcard (Ne.symm h) d.snd_ne_fst)
              (eq_of_card_eq_two hcard d'.snd_ne_fst h))
            rw [hd']
            exact (SameCycle.refl _ d).apply_right
    have hcomp : R.toHypermap.numComponents ≤ 1 := by
      refine numComponents_ofPerms_le_one R.rot ∅ (fun δ δ' _ h => R.sameCycle δ δ' h) ?_
        (fun δ h => absurd h (Set.notMem_empty _))
      have h := hconn.preconnected
      rw [← (G.induceUnivIso).preconnected_iff] at h
      rw [Set.compl_empty]
      exact h
    have hcomp' := Hypermap.one_le_numComponents R.toHypermap d₀
    rw [Hypermap.planar_iff_eulerLhs_eq, RotationSystem.toHypermap_eq, Hypermap.eulerLhs_ofPerms,
      Hypermap.eulerRhs_ofPerms]
    rw [RotationSystem.toHypermap_eq] at hcomp hcomp'
    change _ = numOrbits (dartSymm G) + numOrbits (1 : Perm G.Dart) +
      numOrbits (dartSymm G * 1)
    rw [mul_one, hsymm, numOrbits_one, Nat.card_eq_fintype_card]
    omega
  | succ n hn ih =>
    intro hn4 V _ _ G _ hcard hG
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy'⟩ := exists_pair_ne V
    have hxy : G.Adj x y := hG x y hxy'
    have hne := G.ne_of_adj hxy
    set G' := contractEdge G x y with hG'def
    have hG'c : ∀ p q : {v // v ≠ y}, p ≠ q → G'.Adj p q := fun p q hpq =>
      ⟨hpq, Or.inl (hG p q fun h => hpq (Subtype.ext h))⟩
    have hcard' : Fintype.card {v // v ≠ y} = n := by rw [card_ne_eq]; omega
    obtain ⟨R', hR'⟩ := ih (by omega) {v // v ≠ y} G' hcard' hG'c
    have hnt' : Nontrivial {v // v ≠ y} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    set z : {v // v ≠ y} := ⟨x, hne⟩ with hz
    obtain ⟨u, hzu⟩ : ∃ u, z ≠ u := (exists_ne z).imp fun _ h => h.symm
    let t₀ : G'.Dart := ⟨(z, u), hG'c z u hzu⟩
    set D := minimalPeriod R'.rot t₀ with hD
    have hDpos : 0 < D :=
      minimalPeriod_pos_of_mem_periodicPts (R'.rot.injective.mem_periodicPts t₀)
    have htfst : ∀ r, (R'.rot^[r] t₀).fst = z := fun r => R'.fst_rot_iterate t₀ r
    have hwx : ∀ r, ((R'.rot^[r] t₀).snd : V) ≠ x := fun r h =>
      (R'.rot^[r] t₀).fst_ne_snd ((htfst r).trans (Subtype.ext h).symm)
    have hwy : ∀ r, ((R'.rot^[r] t₀).snd : V) ≠ y := fun r => (R'.rot^[r] t₀).snd.2
    -- the merged vertex has at most `n - 1` darts
    have hD2 : D ≤ 2 := by
      let f : ℕ → {v // v ≠ y} := fun r => (R'.rot^[r] t₀).snd
      have hinj : Set.InjOn f (Finset.range D : Set ℕ) := by
        intro r hr r' hr' h
        have hd : R'.rot^[r] t₀ = R'.rot^[r'] t₀ :=
          Dart.ext _ _ (Prod.ext ((htfst r).trans (htfst r').symm) h)
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (by simpa using hr)
          (by simpa using hr')).mp hd
      have hsub : (Finset.range D).image f ⊆ Finset.univ.erase z := by
        intro v hv
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => (R'.rot^[r] t₀).fst_ne_snd
          ((htfst r).trans h.symm), Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, hcard'] at this
      omega
    refine exists_planar_of_split hxy R' hR' t₀ rfl D hDpos le_rfl
      (fun r _ => hG _ _ (hwx r).symm) (fun r h1 h2 => absurd h2 (by omega))
      (fun r h1 h2 => absurd h2 (by omega)) ⟨0, hDpos, hG _ _ (hwy 0).symm⟩
      (fun v => ⟨_, hG'c v _ (exists_ne v).choose_spec.symm⟩) (fun v => ⟨_, hG v _
        (exists_ne v).choose_spec.symm⟩) ?_
    refine (connected_iff _).mpr ⟨fun a b => ?_, ⟨x⟩⟩
    by_cases hab : a = b
    · exact hab ▸ Reachable.refl _
    · exact (hG a b hab).reachable

/-- A 3-connected graph on four vertices is complete. -/
theorem adj_of_isVertexConnected_of_card_four {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 3) (hcard : Fintype.card V = 4) {u v : V}
    (huv : u ≠ v) : G.Adj u v := by
  classical
  by_contra hno
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
    intro w hw
    rw [mem_neighborFinset] at hw
    refine Finset.mem_erase.mpr ⟨fun h => hno (h ▸ hw), Finset.mem_erase.mpr
      ⟨(G.ne_of_adj hw).symm, Finset.mem_univ _⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at h1
  have := three_le_card_neighborFinset hG u
  omega

/-- `exists_planar_rotationSystem` for vertex sets of a given size $n$, by strong induction on
$n$. -/
private theorem exists_planar_rotationSystem_aux (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → G.IsVertexConnected 3 →
    IsPlanar G → ∃ R : RotationSystem G, R.toHypermap.Planar := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hG hp
  have hgt := hG.card_gt
  by_cases hsmall : Fintype.card V ≤ 4
  · exact exists_planar_of_complete 4 (by omega) le_rfl V G (by omega)
      fun u v huv => adj_of_isVertexConnected_of_card_four hG (by omega) huv
  classical
  have h5 : 5 ≤ Fintype.card V := by omega
  have hconn : G.Connected := hG.connected (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy, hw⟩ := exists_contractible_edge hG h5
  have hne := G.ne_of_adj hxy
  set G' := contractEdge G x y with hG'def
  have hG' : G'.IsVertexConnected 3 := isVertexConnected_contractEdge hG h5 hxy hw
  have hp' : IsPlanar G' := hp.of_isMinor (isMinor_contractEdge hxy)
  have hcard' : Fintype.card {v // v ≠ y} < n := by rw [card_ne_eq]; omega
  obtain ⟨R', hR'⟩ := ih _ hcard' {v // v ≠ y} G' rfl hG' hp'
  have hconn' : G'.Connected := hG'.connected (by omega)
  have hnt' : Nontrivial {v // v ≠ y} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := hG'.card_gt; omega)
  set z : {v // v ≠ y} := ⟨x, hne⟩ with hz
  obtain ⟨u, hzu⟩ := exists_adj_of_connected hconn' z
  set t₀ : G'.Dart := ⟨(z, u), hzu⟩ with ht₀
  obtain ⟨P', hwP', hzP', hdisj', hconnP', hadjP'⟩ := R'.exists_necklace hG' hR' t₀
  set D := minimalPeriod R'.rot t₀ with hD
  set w : ℕ → V := fun r => ((R'.rot^[r] t₀).snd : V) with hwdef
  have htfst : ∀ r, (R'.rot^[r] t₀).fst = z := fun r => R'.fst_rot_iterate t₀ r
  have hwx : ∀ r, w r ≠ x := fun r h =>
    (R'.rot^[r] t₀).fst_ne_snd ((htfst r).trans (Subtype.ext h).symm)
  -- positions of the neighbours of the merged vertex
  have hposn : ∀ v, v ≠ y → v ≠ x → (G.Adj x v ∨ G.Adj y v) → ∃ r < D, w r = v := by
    intro v hvy hvx hor
    have hadj : G'.Adj z ⟨v, hvy⟩ := (contractEdge_adj_merged hne).mpr ⟨hvx, hor⟩
    obtain ⟨r, hr, hrt⟩ := R'.exists_iterate_eq t₀ ⟨(z, ⟨v, hvy⟩), hadj⟩ rfl
    exact ⟨r, hr, by rw [hwdef]; simp only [hrt]⟩
  have hcov : ∀ r < D, G.Adj x (w r) ∨ G.Adj y (w r) := by
    intro r _
    have h := (R'.rot^[r] t₀).adj
    rw [htfst r] at h
    exact ((contractEdge_adj_merged hne).mp h).2
  -- the necklace in `G`
  set P : ℕ → Set V := fun r => Subtype.val '' P' r with hPdef
  have hwP : ∀ r < D, w r ∈ P r := fun r hr => ⟨_, hwP' r hr, rfl⟩
  have hxP : ∀ r < D, x ∉ P r := by
    rintro r hr ⟨c, hc, hcx⟩
    exact hzP' r hr ((Subtype.ext hcx : c = t₀.fst) ▸ hc)
  have hyP : ∀ r < D, y ∉ P r := by
    rintro r _ ⟨c, _, hcy⟩
    exact c.2 hcy
  have hdisj : ∀ r < D, ∀ r' < D, r ≠ r' → Disjoint (P r) (P r') := fun r hr r' hr' h =>
    (Set.disjoint_image_iff Subtype.val_injective).mpr (hdisj' r hr r' hr' h)
  have hconnP : ∀ r < D, InternallyConnected G (P r) := by
    rintro r hr _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨p, hp⟩ := hconnP' r hr a ha b hb
    obtain ⟨q, hq⟩ := exists_walk_of_contract hne p fun c hc h =>
      hzP' r hr ((Subtype.ext h : c = t₀.fst) ▸ hp c hc)
    refine ⟨q, fun v hv => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hq v hv
    exact ⟨c, hp c hc, rfl⟩
  have hadjP : ∀ r < D, ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % D), G.Adj a b := by
    intro r hr
    obtain ⟨a, ha, b, hb, hab⟩ := hadjP' r hr
    have hr1 : (r + 1) % D < D := Nat.mod_lt _ (by omega)
    have hax : (a : V) ≠ x := fun h => hzP' r hr ((Subtype.ext h : a = t₀.fst) ▸ ha)
    have hbx : (b : V) ≠ x := fun h => hzP' _ hr1 ((Subtype.ext h : b = t₀.fst) ▸ hb)
    exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, (contractEdge_adj_of_ne hax hbx).mp hab⟩
  -- the labels admit a split
  obtain ⟨s, hs, L, hL1, hLD, hsplit⟩ := exists_split_of_no_alternation (D := D)
    (fun r => G.Adj x (w r)) (fun r => G.Adj y (w r)) hcov
    (by
      obtain ⟨v, v', _, hvy, _, hxv, _⟩ := exists_two_adj_of_isVertexConnected hG x y
      obtain ⟨r, hr, hrv⟩ := hposn v hvy (G.ne_of_adj hxv).symm (Or.inl hxv)
      exact ⟨r, hr, hrv ▸ hxv⟩)
    (by
      obtain ⟨v, v', hvv', hvx, hv'x, hyv, hyv'⟩ := exists_two_adj_of_isVertexConnected hG y x
      obtain ⟨r, hr, hrv⟩ := hposn v (G.ne_of_adj hyv).symm hvx (Or.inr hyv)
      obtain ⟨r', hr', hrv'⟩ := hposn v' (G.ne_of_adj hyv').symm hv'x (Or.inr hyv')
      exact ⟨r, hr, r', hr', fun h => hvv' (by rw [← hrv, ← hrv', h]), hrv ▸ hyv, hrv' ▸ hyv'⟩)
    (by
      rintro ⟨i, j, k, hij, hjk, hkD, hAi, hBi, hAj, hBj, hAk, hBk⟩
      exact hp.1 (hasK5Minor_of_necklace hxy hwP hxP hyP hdisj hconnP hadjP hij hjk hkD
        (fun r hr => by rcases hr with rfl | rfl | rfl <;> assumption)
        (fun r hr => by rcases hr with rfl | rfl | rfl <;> assumption)))
    (by
      rintro ⟨i, j, k, l, hij, hjk, hkl, hlD, hAi, hBj, hAk, hBl⟩
      exact hp.2 (hasK33Minor_of_necklace hxy hwP hxP hyP hdisj hconnP hadjP hij hjk hkl hlD
        hAi hAk hBj hBl))
    (by
      rintro ⟨i, j, k, l, hij, hjk, hkl, hlD, hBi, hAj, hBk, hAl⟩
      exact hp.2 (hasK33Minor_of_necklace hxy.symm hwP hyP hxP hdisj hconnP hadjP hij hjk hkl
        hlD hBi hBk hAj hAl))
  -- rebase at the start of the split and expand
  have hper : minimalPeriod R'.rot (R'.rot^[s] t₀) = D :=
    minimalPeriod_apply_iterate (R'.rot.injective.mem_periodicPts t₀) s
  have hshift : ∀ q, R'.rot^[q] (R'.rot^[s] t₀) = R'.rot^[(s + q) % D] t₀ := fun q => by
    rw [← iterate_add_apply, iterate_mod_minimalPeriod_eq, add_comm]
  have hDpos : 0 < D := by omega
  refine exists_planar_of_split hxy R' hR' (R'.rot^[s] t₀) (htfst s) L hL1 (hper ▸ hLD)
    (fun q hq => by rw [hshift]; exact (hsplit q (by omega)).1 hq)
    (fun q hq hqD => by rw [hshift]; exact (hsplit q (hper ▸ hqD)).2.2 hq)
    (fun q hq0 hq => by rw [hshift]; exact (hsplit q (by omega)).2.1 hq0 hq) ?_
    (exists_adj_of_connected hconn') (exists_adj_of_connected hconn) hconn
  obtain ⟨v, _, _, hvx, _, hyv, _⟩ := exists_two_adj_of_isVertexConnected hG y x
  obtain ⟨r, hr, hrv⟩ := hposn v (G.ne_of_adj hyv).symm hvx (Or.inr hyv)
  refine ⟨(r + (D - s)) % D, by rw [hper]; exact Nat.mod_lt _ hDpos, ?_⟩
  rw [hshift]
  have : (s + (r + (D - s)) % D) % D = r := by
    rw [Nat.add_mod_mod, show s + (r + (D - s)) = r + D by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]
  rw [this]
  rw [← hrv] at hyv
  exact hyv

/-- **Kuratowski's theorem for 3-connected graphs.** Every 3-connected finite simple graph with
neither a $K_5$ nor a $K_{3,3}$ minor has a rotation system whose hypermap has genus $0$. -/
theorem exists_planar_rotationSystem (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsVertexConnected 3) (hp : IsPlanar G) :
    ∃ R : RotationSystem G, R.toHypermap.Planar :=
  exists_planar_rotationSystem_aux _ V G rfl hG hp

end MetaMathlibExt.FourColor
