/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StablePaths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Without a dispute wheel, a stable paths problem has a unique stable assignment

Work in progress.
-/

public section

namespace MathlibExt.GameTheory.StablePaths

open SimpleGraph

local notation "Route(" I ", " u ")" => {p // p ∈ Instance.permitted I u}

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d : V}

namespace Instance

variable (I : Instance G d)

/-! ### Good walks and walks following an assignment -/

-- Every suffix of the walk is permitted at its first vertex.
def IsGood : ∀ {u : V}, G.Walk u d → Prop
  | _, .nil => True
  | _, .cons h q => Walk.cons h q ∈ I.permitted _ ∧ IsGood q

-- From its first vertex in `F` on, the walk is the route that the assignment `σ` selects there.
def Follows (σ : (u : V) → Option Route(I, u)) (F : Set V) : ∀ {u : V}, G.Walk u d → Prop
  | _, .nil => True
  | u, .cons h q =>
    (u ∈ F → (σ u).map Subtype.val = some (Walk.cons h q)) ∧ (u ∉ F → Follows σ F q)

variable {I}

-- The routes at a vertex form a finite set.
theorem finite_route (u : V) : Finite Route(I, u) := by
  classical
  have := Fintype.ofFinite V
  exact Finite.of_injective
    (fun p : Route(I, u) => (⟨p.val, I.isPath_of_mem p.prop⟩ : G.Path u d))
    (fun p q h => Subtype.ext (congrArg (fun x : G.Path u d => (x : G.Walk u d)) h))

-- A walk following `σ` from a vertex of `F` is the route that `σ` selects there.
theorem exists_eq_of_follows {σ : (u : V) → Option Route(I, u)} {F : Set V}
    (hd : σ d = some ⟨Walk.nil, I.nil_mem⟩) {v : V} (q : G.Walk v d) (hv : v ∈ F)
    (hq : I.Follows σ F q) : ∃ r, σ v = some r ∧ r.val = q := by
  cases q with
  | nil => exact ⟨_, hd, rfl⟩
  | cons h q' =>
    obtain ⟨r, hr, hrq⟩ := Option.map_eq_some_iff.1 (hq.1 hv)
    exact ⟨r, hr, hrq⟩

-- In a stable assignment, every selected route is good and follows any assignment that agrees
-- with it on `F`.
theorem follows_of_isStable {π : (u : V) → Option Route(I, u)} (hπ : I.IsStable π) {F : Set V}
    {σ : (u : V) → Option Route(I, u)} (hagree : ∀ y ∈ F, π y = σ y) (u : V) (r : Route(I, u))
    (hr : π u = some r) : I.Follows σ F r.val ∧ I.IsGood r.val := by
  induction hlen : r.val.length using Nat.strong_induction_on generalizing u r with
  | _ n ih =>
    by_cases hu : u = d
    · subst hu
      rw [(I.mem_permitted_destination_iff r.val).1 r.prop]
      exact ⟨trivial, trivial⟩
    obtain ⟨v, e, q, hq, hrq⟩ := (((I.isStable_iff π).1 hπ).2 u hu).1 r hr
    have hlt : q.val.length < n := by
      rw [← hlen, hrq, Walk.length_cons]
      exact Nat.lt_succ_self _
    obtain ⟨hf, hg⟩ := ih _ hlt v q hq rfl
    rw [hrq]
    simp only [Follows, IsGood]
    refine ⟨⟨fun huF => ?_, fun _ => hf⟩, hrq ▸ r.prop, hg⟩
    rw [← hagree u huF, hr]
    simp [hrq]

-- Following an extended assignment on a larger set implies following the original one, when the
-- new routes follow the original assignment.
theorem follows_of_follows {σ σ' : (u : V) → Option Route(I, u)} {F F' : Set V}
    (hFF : F ⊆ F') (heq : ∀ y ∈ F, σ' y = σ y)
    (hnew : ∀ y ∈ F', y ∉ F → ∀ r, σ' y = some r → I.Follows σ F r.val) :
    ∀ {u : V} (q : G.Walk u d), I.Follows σ' F' q → I.Follows σ F q
  | _, .nil, _ => trivial
  | u, .cons h q, hfol => by
    have h1 := hfol.1
    have h2 := hfol.2
    refine ⟨fun huF => ?_, fun huF => ?_⟩
    · rw [← heq u huF]
      exact h1 (hFF huF)
    · by_cases huF' : u ∈ F'
      · obtain ⟨r, hr, hrq⟩ := Option.map_eq_some_iff.1 (h1 huF')
        have := hnew u huF' huF r hr
        rw [hrq] at this
        exact this.2 huF
      · exact follows_of_follows hFF heq hnew q (h2 huF')

-- A good walk that ends with a permitted walk: the ending walk is good.
theorem isGood_of_append {u y : V} (R : G.Walk u y) (q : G.Walk y d) (h : I.IsGood (R.append q)) :
    I.IsGood q := by
  induction R with
  | nil => exact h
  | cons h' R ih => exact ih q h.2

-- A good walk that is not trivial is permitted.
theorem mem_permitted_of_isGood_cons {u v : V} (h : G.Adj u v) (q : G.Walk v d)
    (hg : I.IsGood (Walk.cons h q)) : Walk.cons h q ∈ I.permitted u :=
  hg.1

-- A walk from a vertex of `F` that is the route `σ` selects there follows `σ`.
theorem follows_of_map_eq {σ : (u : V) → Option Route(I, u)} {F : Set V} {v : V} (hv : v ∈ F)
    (q : G.Walk v d) (hq : (σ v).map Subtype.val = some q) : I.Follows σ F q := by
  cases q with
  | nil => trivial
  | cons h q => exact ⟨fun _ => hq, fun hv' => absurd hv hv'⟩

/-! ### The construction -/

variable (I) in
-- The vertex `u` has a direct route: a permitted one-edge extension of the route that `σ` selects
-- at a neighbour in `F`.
def HasDirect (F : Set V) (σ : (u : V) → Option Route(I, u)) (u : V) : Prop :=
  ∃ (v : V) (h : G.Adj u v) (r : Route(I, v)), v ∈ F ∧ σ v = some r ∧
    Walk.cons h r.val ∈ I.permitted u

variable (I) in
-- The route `B` at `u` is good, follows `σ`, and has maximal rank among such routes.
def IsBest (F : Set V) (σ : (u : V) → Option Route(I, u)) (u : V) (B : Route(I, u)) : Prop :=
  (I.IsGood B.val ∧ I.Follows σ F B.val) ∧
    ∀ p : Route(I, u), I.IsGood p.val → I.Follows σ F p.val → I.rank p ≤ I.rank B

variable (I) in
-- The invariant of the construction: `F` contains the destination; `σ` selects good routes on `F`
-- and no route outside it; each selected route away from the destination extends the route
-- selected at a neighbour in `F`, and outranks every good route at the same vertex whose remainder
-- after the first edge follows `σ`.
structure IsFixed (F : Set V) (σ : (u : V) → Option Route(I, u)) : Prop where
  dest_mem : d ∈ F
  dest : σ d = some ⟨Walk.nil, I.nil_mem⟩
  outside : ∀ u, u ∉ F → σ u = none
  route : ∀ u ∈ F, u ≠ d → ∃ (r : Route(I, u)) (v : V) (h : G.Adj u v) (q : Route(I, v)),
    v ∈ F ∧ σ u = some r ∧ σ v = some q ∧ r.val = Walk.cons h q.val
  good : ∀ u ∈ F, ∀ r, σ u = some r → I.IsGood r.val
  best : ∀ u ∈ F, u ≠ d → ∀ r, σ u = some r → ∀ (p : Route(I, u)) (w : V) (h : G.Adj u w)
    (q : G.Walk w d), p.val = Walk.cons h q → I.IsGood p.val → I.Follows σ F q →
      I.rank p ≤ I.rank r

-- A route that follows `σ` from outside `F` splits at its last vertex outside `F`.
theorem exists_split {σ : (u : V) → Option Route(I, u)} {F : Set V} (hd : d ∈ F)
    (hσd : σ d = some ⟨Walk.nil, I.nil_mem⟩) :
    ∀ {u : V} (p : G.Walk u d), u ∉ F → I.Follows σ F p →
      ∃ (y z : V) (R : G.Walk u y) (h : G.Adj y z) (q : Route(I, z)),
        y ∉ F ∧ z ∈ F ∧ σ z = some q ∧ p = R.append (Walk.cons h q.val)
  | _, .nil, hu, _ => absurd hd hu
  | u, .cons (v := v) h q, hu, hf => by
    by_cases hv : v ∈ F
    · obtain ⟨r, hr, hrq⟩ := exists_eq_of_follows hσd q hv (hf.2 hu)
      exact ⟨u, v, Walk.nil, h, r, hu, hv, hr, by rw [hrq, Walk.nil_append]⟩
    · obtain ⟨y, z, R, h', q', hy, hz, hq', hsplit⟩ := exists_split hd hσd q hv (hf.2 hu)
      exact ⟨y, z, Walk.cons h R, h', q', hy, hz, hq', by rw [hsplit, Walk.cons_append]⟩

-- In the split, a first part of length zero makes the route direct.
omit [Finite V] in
theorem eq_cons_of_length_eq_zero {u y z : V} (R : G.Walk u y) (h : G.Adj y z) (q : G.Walk z d)
    (hR : R.length = 0) : ∃ h' : G.Adj u z, R.append (Walk.cons h q) = Walk.cons h' q := by
  cases R with
  | nil => exact ⟨h, rfl⟩
  | cons _ _ => simp at hR

-- A best route exists at every vertex with a good route that follows `σ`.
theorem exists_isBest {σ : (u : V) → Option Route(I, u)} {F : Set V} (u : V)
    (hne : ∃ p : Route(I, u), I.IsGood p.val ∧ I.Follows σ F p.val) :
    ∃ B, I.IsBest F σ u B := by
  have := finite_route (I := I) u
  have hs : {p : Route(I, u) | I.IsGood p.val ∧ I.Follows σ F p.val}.Finite := Set.toFinite _
  obtain ⟨B, hB, hmax⟩ := hs.toFinset.exists_max_image (fun p => I.rank p)
    (by obtain ⟨p, hp⟩ := hne; exact ⟨p, hs.mem_toFinset.2 hp⟩)
  rw [Set.Finite.mem_toFinset] at hB
  exact ⟨B, hB, fun p hg hf => hmax p (hs.mem_toFinset.2 ⟨hg, hf⟩)⟩

-- A direct route is good and follows `σ`.
theorem isGood_follows_of_direct {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) {u v : V} (hu : u ∉ F) (hv : v ∈ F) (h : G.Adj u v) (r : Route(I, v))
    (hr : σ v = some r) (hmem : Walk.cons h r.val ∈ I.permitted u) :
    I.IsGood (Walk.cons h r.val) ∧ I.Follows σ F (Walk.cons h r.val) :=
  ⟨⟨hmem, hfix.good v hv r hr⟩,
    ⟨fun hu' => absurd hu' hu, fun _ => follows_of_map_eq hv r.val (by simp [hr])⟩⟩

-- When no vertex outside `F` has a direct route, `σ` is stable.
theorem isStable_of_not_hasDirect {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) (hD : ∀ u, u ∉ F → ¬ I.HasDirect F σ u) : I.IsStable σ := by
  rw [I.isStable_iff]
  refine ⟨hfix.dest, fun u hu => ⟨fun r hr => ?_, fun p v e q hq hpq => ?_⟩⟩
  · by_cases huF : u ∈ F
    · obtain ⟨r', v, h, q, -, hr', hq, hrq⟩ := hfix.route u huF hu
      rw [hr] at hr'
      cases hr'
      exact ⟨v, h, q, hq, hrq⟩
    · rw [hfix.outside u huF] at hr
      cases hr
  · have hvF : v ∈ F := by
      by_contra hvF
      rw [hfix.outside v hvF] at hq
      cases hq
    by_cases huF : u ∈ F
    · obtain ⟨r, -, -, -, -, hr, -, -⟩ := hfix.route u huF hu
      rw [hr]
      exact hfix.best u huF hu r hr p v e q.val hpq
        (by rw [hpq]; exact ⟨hpq ▸ p.prop, hfix.good v hvF q hq⟩)
        (follows_of_map_eq hvF q.val (by simp [hq]))
    · exact absurd ⟨v, e, q, hvF, hq, hpq ▸ p.prop⟩ (hD u huF)

-- When no vertex outside `F` has a direct route, a stable assignment that agrees with `σ` on `F`
-- is `σ`.
theorem eq_of_not_hasDirect {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) (hD : ∀ u, u ∉ F → ¬ I.HasDirect F σ u)
    {π : (u : V) → Option Route(I, u)} (hπ : I.IsStable π) (hagree : ∀ u ∈ F, π u = σ u) :
    π = σ := by
  funext u
  by_cases huF : u ∈ F
  · exact hagree u huF
  rw [hfix.outside u huF]
  cases hr : π u with
  | none => rfl
  | some r =>
    obtain ⟨hf, hg⟩ := follows_of_isStable hπ hagree u r hr
    obtain ⟨y, z, R, h, q, hy, hz, hq, hsplit⟩ := exists_split hfix.dest_mem hfix.dest r.val huF hf
    have hgood : I.IsGood (Walk.cons h q.val) := isGood_of_append R _ (hsplit ▸ hg)
    exact absurd ⟨z, h, q, hz, hq, hgood.1⟩ (hD y hy)

-- Adding a vertex outside `F` with a best route that is direct preserves the invariant.
theorem isFixed_update [DecidableEq V] {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) {x : V} (hx : x ∉ F) {B : Route(I, x)} (hB : I.IsBest F σ x B)
    {v : V} (h : G.Adj x v) (r : Route(I, v)) (hv : v ∈ F) (hr : σ v = some r)
    (hBr : B.val = Walk.cons h r.val) :
    I.IsFixed (insert x F) (Function.update σ x (some B)) := by
  have hne : ∀ y ∈ F, y ≠ x := fun y hy hyx => hx (hyx ▸ hy)
  have heq : ∀ y ∈ F, Function.update σ x (some B) y = σ y :=
    fun y hy => Function.update_of_ne (hne y hy) _ _
  have hnew : ∀ y ∈ insert x F, y ∉ F → ∀ r', Function.update σ x (some B) y = some r' →
      I.Follows σ F r'.val := by
    intro y hy hyF r' hr'
    have hyx : y = x := (Set.mem_insert_iff.1 hy).resolve_right hyF
    subst hyx
    rw [Function.update_self] at hr'
    cases hr'
    exact hB.1.2
  refine ⟨Set.mem_insert_of_mem x hfix.dest_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq d hfix.dest_mem]
    exact hfix.dest
  · intro u hu
    have hux : u ≠ x := fun hux => hu (hux ▸ Set.mem_insert u F)
    rw [Function.update_of_ne hux]
    exact hfix.outside u (fun huF => hu (Set.mem_insert_of_mem x huF))
  · intro u hu hud
    by_cases hux : u = x
    · subst hux
      exact ⟨B, v, h, r, Set.mem_insert_of_mem _ hv, Function.update_self _ _ _,
        by rw [heq v hv]; exact hr, hBr⟩
    · have huF : u ∈ F := (Set.mem_insert_iff.1 hu).resolve_left hux
      obtain ⟨r', v', h', q', hv', hr', hq', hrq'⟩ := hfix.route u huF hud
      exact ⟨r', v', h', q', Set.mem_insert_of_mem _ hv', by rw [heq u huF]; exact hr',
        by rw [heq v' hv']; exact hq', hrq'⟩
  · intro u hu r' hr'
    by_cases hux : u = x
    · subst hux
      rw [Function.update_self] at hr'
      cases hr'
      exact hB.1.1
    · have huF : u ∈ F := (Set.mem_insert_iff.1 hu).resolve_left hux
      rw [heq u huF] at hr'
      exact hfix.good u huF r' hr'
  · intro u hu hud r' hr' p w h' q hpq hgood hfol
    have hq : I.Follows σ F q :=
      follows_of_follows (Set.subset_insert x F) heq hnew q hfol
    by_cases hux : u = x
    · subst hux
      rw [Function.update_self] at hr'
      cases hr'
      exact hB.2 p hgood (by rw [hpq]; exact ⟨fun hxF => absurd hxF hx, fun _ => hq⟩)
    · have huF : u ∈ F := (Set.mem_insert_iff.1 hu).resolve_left hux
      rw [heq u huF] at hr'
      exact hfix.best u huF hud r' hr' p w h' q hpq hgood hq

-- A stable assignment that agrees with `σ` on `F` selects, at a vertex outside `F` whose best route
-- is direct, that route.
theorem eq_some_of_isBest {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) {x : V} (hx : x ∉ F) {B : Route(I, x)} (hB : I.IsBest F σ x B)
    {v : V} (h : G.Adj x v) (r : Route(I, v)) (hv : v ∈ F) (hr : σ v = some r)
    (hBr : B.val = Walk.cons h r.val) {π : (u : V) → Option Route(I, u)} (hπ : I.IsStable π)
    (hagree : ∀ u ∈ F, π u = σ u) : π x = some B := by
  have hxd : x ≠ d := fun hxd => hx (hxd ▸ hfix.dest_mem)
  have hstab := ((I.isStable_iff π).1 hπ).2 x hxd
  have hle := hstab.2 B v h r (by rw [hagree v hv]; exact hr) hBr
  cases hπx : π x with
  | none =>
    rw [hπx] at hle
    exact absurd hle (Nat.not_le.2 (I.rank_pos B hxd))
  | some r' =>
    rw [hπx] at hle
    obtain ⟨hf, hg⟩ := follows_of_isStable hπ hagree x r' hπx
    have hge := hB.2 r' hg hf
    have hsnd : r'.val.snd = B.val.snd := by
      by_contra hsnd
      exact I.rank_ne_of_snd_ne r' B hxd hsnd (le_antisymm hge hle)
    obtain ⟨w, e, q', hq', hrq'⟩ := hstab.1 r' hπx
    rw [hrq', hBr, Walk.snd_cons, Walk.snd_cons] at hsnd
    subst hsnd
    rw [hagree w hv, hr] at hq'
    cases hq'
    exact congrArg some (Subtype.ext (hrq'.trans hBr.symm))

-- A pivot with its spoke: a vertex outside `F` with a direct route.
private structure Spoke (I : Instance G d) (F : Set V) (σ : (u : V) → Option Route(I, u)) where
  u : V
  z : V
  hu : u ∉ F
  hz : z ∈ F
  adj : G.Adj u z
  r : Route(I, z)
  hr : σ z = some r
  mem : Walk.cons adj r.val ∈ I.permitted u

-- The spoke route of a pivot.
private def Spoke.route {F : Set V} {σ : (u : V) → Option Route(I, u)} (s : Spoke I F σ) :
    Route(I, s.u) :=
  ⟨Walk.cons s.adj s.r.val, s.mem⟩

private theorem Spoke.ext' {F : Set V} {σ : (u : V) → Option Route(I, u)} {s t : Spoke I F σ}
    (hu : s.u = t.u) (hz : s.z = t.z) : s = t := by
  obtain ⟨u, z, hu', hz', adj, r, hr, mem⟩ := s
  obtain ⟨u₂, z₂, hu₂, hz₂, adj₂, r₂, hr₂, mem₂⟩ := t
  dsimp only at hu hz
  subst hu hz
  have hrr : r = r₂ := Option.some_injective _ (hr.symm.trans hr₂)
  subst hrr
  rfl

private theorem finite_spoke (F : Set V) (σ : (u : V) → Option Route(I, u)) :
    Finite (Spoke I F σ) :=
  Finite.of_injective (fun s : Spoke I F σ => (s.u, s.z))
    (fun _ _ h => Spoke.ext' (congrArg Prod.fst h) (congrArg Prod.snd h))

-- When every vertex outside `F` with a direct route has no best route that is direct, the best
-- routes form a dispute wheel.
theorem exists_disputeWheel_of_stuck {F : Set V} {σ : (u : V) → Option Route(I, u)}
    (hfix : I.IsFixed F σ) {u₀ : V} (hu₀ : u₀ ∉ F) (hD₀ : I.HasDirect F σ u₀)
    (hH : ∀ u, u ∉ F → ∀ B, I.IsBest F σ u B → ¬ ∃ (v : V) (h : G.Adj u v) (r : Route(I, v)),
      v ∈ F ∧ σ v = some r ∧ B.val = Walk.cons h r.val) :
    ∃ (k : ℕ) (_ : NeZero k), Nonempty (DisputeWheel I k) := by
  -- Each pivot's best route splits into a rim and the next pivot's spoke.
  have hex : ∀ s : Spoke I F σ, ∃ (t : Spoke I F σ) (R : G.Walk s.u t.u), 0 < R.length ∧
      ∃ hmem : R.append t.route.val ∈ I.permitted s.u,
        I.rank s.route ≤ I.rank ⟨R.append t.route.val, hmem⟩ := by
    intro s
    have hsp := isGood_follows_of_direct hfix s.hu s.hz s.adj s.r s.hr s.mem
    obtain ⟨B, hB⟩ := exists_isBest (I := I) (σ := σ) (F := F) s.u ⟨s.route, hsp⟩
    obtain ⟨y, z, R, h, q, hy, hz, hq, hsplit⟩ :=
      exists_split hfix.dest_mem hfix.dest B.val s.hu hB.1.2
    have hgood : I.IsGood (Walk.cons h q.val) := isGood_of_append R _ (hsplit ▸ hB.1.1)
    refine ⟨⟨y, z, hy, hz, h, q, hq, hgood.1⟩, R, ?_, hsplit ▸ B.prop, ?_⟩
    · apply Nat.pos_of_ne_zero
      intro hR
      obtain ⟨h', hh'⟩ := eq_cons_of_length_eq_zero R h q.val hR
      exact hH s.u s.hu B hB ⟨z, h', q, hz, hq, hsplit.trans hh'⟩
    · have hBeq : (⟨R.append (Walk.cons h q.val), hsplit ▸ B.prop⟩ : Route(I, s.u)) = B :=
        Subtype.ext hsplit.symm
      change I.rank s.route ≤ I.rank ⟨R.append (Walk.cons h q.val), hsplit ▸ B.prop⟩
      rw [hBeq]
      exact hB.2 s.route hsp.1 hsp.2
  choose step rim hpos hmem hrank using hex
  -- Iterating from a pivot must revisit a pivot.
  obtain ⟨v₀, h₀, r₀, hv₀, hr₀, hmem₀⟩ := hD₀
  let s₀ : Spoke I F σ := ⟨u₀, v₀, hu₀, hv₀, h₀, r₀, hr₀, hmem₀⟩
  let orb : ℕ → Spoke I F σ := fun n => step^[n] s₀
  have horb : ∀ n, orb (n + 1) = step (orb n) := fun n => Function.iterate_succ_apply' step n s₀
  have := finite_spoke (I := I) F σ
  obtain ⟨a, b, hab, habeq⟩ := Finite.exists_ne_map_eq_of_infinite orb
  obtain ⟨i, j, hij, hijeq⟩ : ∃ i j, i < j ∧ orb i = orb j := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, habeq⟩
    · exact ⟨b, a, h, habeq.symm⟩
  set k := j - i with hk
  have hkpos : 0 < k := Nat.sub_pos_of_lt hij
  have : NeZero k := ⟨hkpos.ne'⟩
  have hper : ∀ m, orb (i + m + k) = orb (i + m) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, hk, Nat.add_sub_cancel' hij.le]
      exact hijeq.symm
    | succ m ih =>
      rw [show i + (m + 1) + k = i + m + k + 1 by omega, horb, ih, ← horb]
      rfl
  have hmod : ∀ m, orb (i + m) = orb (i + m % k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < k
      · rw [Nat.mod_eq_of_lt hm]
      · have hmk : m = (m - k) + k := (Nat.sub_add_cancel (Nat.le_of_not_lt hm)).symm
        rw [hmk, ← Nat.add_assoc, hper, Nat.add_mod_right]
        exact ih (m - k) (Nat.sub_lt (Nat.lt_of_lt_of_le hkpos (Nat.le_of_not_lt hm)) hkpos)
  let st : Fin k → Spoke I F σ := fun l => orb (i + l.val)
  have hstep : ∀ l : Fin k, step (st l) = st (l + 1) := by
    intro l
    change step (orb (i + l.val)) = orb (i + (l + 1).val)
    rw [← horb, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hmod, Nat.add_assoc]
  -- The splice at a pivot is its best route, whichever copy of the rim is used.
  have hsplice : ∀ (s t : Spoke I F σ) (ht : step s = t),
      ((rim s).copy rfl (congrArg Spoke.u ht)).append t.route.val =
        (rim s).append (step s).route.val := by
    intro s t ht
    subst ht
    rfl
  refine ⟨k, inferInstance, ⟨{
    pivot := fun l => (st l).u
    spoke := fun l => (st l).route
    rim := fun l => (rim (st l)).copy rfl (congrArg Spoke.u (hstep l))
    rim_pos := fun l => by
      rw [Walk.length_copy]
      exact hpos (st l)
    splice_mem := fun l => by
      rw [hsplice (st l) (st (l + 1)) (hstep l)]
      exact hmem (st l)
    rank_le := fun l => ?_ }⟩⟩
  have hroute : (⟨((rim (st l)).copy rfl (congrArg Spoke.u (hstep l))).append
      (st (l + 1)).route.val, by rw [hsplice (st l) (st (l + 1)) (hstep l)]; exact hmem (st l)⟩ :
      Route(I, (st l).u)) =
      ⟨(rim (st l)).append (step (st l)).route.val, hmem (st l)⟩ :=
    Subtype.ext (hsplice (st l) (st (l + 1)) (hstep l))
  change I.rank (st l).route ≤ I.rank ⟨_, _⟩
  rw [hroute]
  exact hrank (st l)

-- Without a dispute wheel, the construction from any fixed set ends with the unique stable
-- assignment.
theorem existsUnique_isStable_of_isFixed
    (hno : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k)) (n : ℕ) :
    ∀ (F : Set V) (σ : (u : V) → Option Route(I, u)), I.IsFixed F σ → Fᶜ.ncard = n →
      (∀ π, I.IsStable π → ∀ u ∈ F, π u = σ u) → ∃! π, I.IsStable π := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F σ hfix hcard hagree
  by_cases hD : ∃ u, u ∉ F ∧ I.HasDirect F σ u
  swap
  · have hD' : ∀ u, u ∉ F → ¬ I.HasDirect F σ u := fun u hu h => hD ⟨u, hu, h⟩
    exact ⟨σ, isStable_of_not_hasDirect hfix hD',
      fun π hπ => eq_of_not_hasDirect hfix hD' hπ (hagree π hπ)⟩
  obtain ⟨u₀, hu₀, hD₀⟩ := hD
  by_cases hH : ∃ x, x ∉ F ∧ ∃ B, I.IsBest F σ x B ∧ ∃ (v : V) (h : G.Adj x v) (r : Route(I, v)),
      v ∈ F ∧ σ v = some r ∧ B.val = Walk.cons h r.val
  · obtain ⟨x, hx, B, hB, v, h, r, hv, hr, hBr⟩ := hH
    have hxc : x ∈ Fᶜ := hx
    have hpos : 0 < n := hcard ▸ (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hxc⟩
    refine ih _ (Nat.sub_lt hpos Nat.one_pos) _ _ (isFixed_update hfix hx hB h r hv hr hBr) ?_ ?_
    · have h1 := Set.ncard_add_ncard_compl F
      have h2 := Set.ncard_add_ncard_compl (insert x F)
      rw [Set.ncard_insert_of_notMem hx] at h2
      omega
    · intro π hπ u hu
      by_cases hux : u = x
      · subst hux
        rw [Function.update_self]
        exact eq_some_of_isBest hfix hx hB h r hv hr hBr hπ (hagree π hπ)
      · rw [Function.update_of_ne hux]
        exact hagree π hπ u ((Set.mem_insert_iff.1 hu).resolve_left hux)
  · obtain ⟨k, hk, ⟨W⟩⟩ := exists_disputeWheel_of_stuck hfix hu₀ hD₀
      (fun u hu B hB hdir => hH ⟨u, hu, B, hB, hdir⟩)
    exact ((@hno k hk).false W).elim

-- Without a dispute wheel there is exactly one stable assignment.
theorem existsUnique_isStable (hno : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k)) :
    ∃! π, I.IsStable π := by
  classical
  obtain ⟨σ₀, hσd, hσo⟩ : ∃ σ₀ : (u : V) → Option Route(I, u),
      σ₀ d = some ⟨Walk.nil, I.nil_mem⟩ ∧ ∀ u, u ≠ d → σ₀ u = none :=
    ⟨Function.update (fun _ => none) d (some ⟨Walk.nil, I.nil_mem⟩), Function.update_self _ _ _,
      fun u hu => Function.update_of_ne hu _ _⟩
  have hfix : I.IsFixed {d} σ₀ := by
    refine ⟨rfl, hσd, fun u hu => hσo u hu, fun u hu hud => absurd hu hud,
      fun u hu r hr => ?_, fun u hu hud => absurd hu hud⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    rw [hσd] at hr
    cases hr
    trivial
  refine existsUnique_isStable_of_isFixed hno _ {d} σ₀ hfix rfl fun π hπ u hu => ?_
  rw [Set.mem_singleton_iff] at hu
  subst hu
  rw [((I.isStable_iff π).1 hπ).1, hσd]

end Instance

end MathlibExt.GameTheory.StablePaths
