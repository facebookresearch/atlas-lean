/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GameTheory.StablePaths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Without a dispute wheel, a stable paths problem has a unique stable assignment

In a stable paths problem (`Instance`, from `MathlibExt.GameTheory.StablePaths`) without a dispute
wheel there is exactly one stable assignment, and best-response dynamics with fair activation
converge to it from any initial assignment; two distinct stable assignments therefore give a
dispute wheel. BAD GADGET has no stable assignment, DISAGREE has exactly two, and both have
dispute wheels.

## Main results

* `existsUnique_isStable_of_noDisputeWheel`: the theorem.

## Implementation notes

The proof follows Griffin, Shepherd and Wilfong's construction (Theorems V.3 and V.4). It grows a
set `F` of vertices whose routes are fixed (`Instance.IsFixed`): a vertex outside `F` joins it when
its best route that follows the routes of `F` (`Instance.Follows`) goes directly into `F`. When no
vertex outside `F` has such a direct route, the assignment is stable (`isStable_of_not_hasDirect`);
when one has, but no best route is direct, the best routes form a dispute wheel
(`exists_disputeWheel_of_stuck`). Every stable assignment selects the fixed routes
(`eq_some_of_isBest`), which gives uniqueness. The source's step from one stuck vertex to the next
uses that the suffixes of a permitted path are permitted, which `Instance` does not assume; the
construction here therefore considers only good routes (`Instance.IsGood`), all of whose suffixes
are permitted. Stable assignments select only such routes, and a dispute wheel built from them is a
dispute wheel of the instance.

The dynamics (`Instance.IsRun`) are relational: at each step the activated vertices take any best
response (`Instance.IsBestResponse`, the local condition of `Instance.isStable_iff`), and runs
exist for every activation sequence and initial assignment (`exists_isRun`). Convergence follows
the same construction: once the fixed vertices hold their routes, routes that do not follow them
die out by induction on their length, and the next vertex then keeps its fixed route.

BAD GADGET and DISAGREE are instances whose permitted paths are given by their vertex sequences
(`Instance.ofLists`); on such instances stability is a decidable condition on sequences
(`Instance.isStable_ofLists_iff`).

Public helpers: `Instance.IsGood`, `Instance.Follows`, `Instance.HasDirect`, `Instance.IsBest`,
`Instance.IsFixed`, `Instance.IsBestResponse`, `Instance.IsRun`, `Instance.ofLists`,
`SequenceStable`, `Instance.sequences`, `badGadgetEdges`, `badGadgetGraph`, `badGadgetPaths`,
`badGadget`, `disagreePaths`, `disagree`, and the lemmas of the construction, the dynamics and the
two instances.

## References

* T. G. Griffin, F. B. Shepherd and G. Wilfong, *The stable paths problem and interdomain routing*,
  IEEE/ACM Transactions on Networking 10 (2002), 232–243.
-/

@[expose] public section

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
private theorem eq_cons_of_length_eq_zero {u y z : V} (R : G.Walk u y) (h : G.Adj y z)
    (q : G.Walk z d) (hR : R.length = 0) :
    ∃ h' : G.Adj u z, R.append (Walk.cons h q) = Walk.cons h' q := by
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

/-! ### Best-response dynamics -/

variable (I) in
-- `o` is a best response at `u` to the assignment `π`: the destination keeps a route, and elsewhere
-- `o` is a permitted one-edge extension of a neighbour's route under `π` of maximal rank, or no
-- route when there is no such extension.
def IsBestResponse (π : (u : V) → Option Route(I, u)) (u : V) (o : Option Route(I, u)) :
    Prop :=
  (u = d → o.isSome) ∧
    (u ≠ d → (∀ p : Route(I, u), o = some p →
        ∃ (v : V) (e : G.Adj u v) (q : Route(I, v)), π v = some q ∧ p.val = Walk.cons e q.val) ∧
      ∀ (p : Route(I, u)) (v : V) (e : G.Adj u v) (q : Route(I, v)),
        π v = some q → p.val = Walk.cons e q.val → I.rank p ≤ o.elim 0 (fun a => I.rank a))

variable (I) in
-- `run` is a run of the best-response dynamics with activation sets `σ`: at each step the activated
-- vertices switch to best responses to the current assignment, and the others keep their routes.
def IsRun (σ : ℕ → Set V) (run : ℕ → (u : V) → Option Route(I, u)) : Prop :=
  ∀ t u, (u ∈ σ t → I.IsBestResponse (run t) u (run (t + 1) u)) ∧
    (u ∉ σ t → run (t + 1) u = run t u)

section Dynamics

variable {σ : ℕ → Set V} {run : ℕ → (u : V) → Option Route(I, u)}

-- A vertex that is not activated keeps its route.
theorem run_eq_of_not_mem (hrun : I.IsRun σ run) {w : V} {s : ℕ} :
    ∀ t, s ≤ t → (∀ τ, s ≤ τ → τ < t → w ∉ σ τ) → run t w = run s w := by
  intro t
  induction t with
  | zero => intro hs _; rw [Nat.le_zero.1 hs]
  | succ t ih =>
    intro hst hnot
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · rw [(hrun t w).2 (hnot t (Nat.le_of_lt_succ h) (Nat.lt_succ_self t)),
        ih (Nat.le_of_lt_succ h) fun τ h1 h2 => hnot τ h1 (Nat.lt_succ_of_lt h2)]
    · rw [Nat.le_antisymm hst h]

-- After an activation, a vertex holds the route it took at its last activation.
theorem exists_last_activation (hrun : I.IsRun σ run) {w : V} {T : ℕ} :
    ∀ t, ∀ τ₀, T ≤ τ₀ → τ₀ < t → w ∈ σ τ₀ →
      ∃ τ, T ≤ τ ∧ τ < t ∧ w ∈ σ τ ∧ run t w = run (τ + 1) w := by
  intro t
  induction t with
  | zero => intro τ₀ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ t ih =>
    intro τ₀ hT hlt hmem
    by_cases ht : w ∈ σ t
    · exact ⟨t, le_trans hT (Nat.le_of_lt_succ hlt), Nat.lt_succ_self t, ht, rfl⟩
    · have hlt' : τ₀ < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact h
        · exact absurd (h ▸ hmem) ht
      obtain ⟨τ, h1, h2, h3, h4⟩ := ih τ₀ hT hlt' hmem
      exact ⟨τ, h1, Nat.lt_succ_of_lt h2, h3, by rw [(hrun t w).2 ht, h4]⟩

-- Under fair activation, after any time every vertex is activated again.
theorem exists_all_activated (hfair : ∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) (T : ℕ) :
    ∃ T', T ≤ T' ∧ ∀ w, ∃ τ, T ≤ τ ∧ τ < T' ∧ w ∈ σ τ := by
  classical
  have := Fintype.ofFinite V
  choose τ hτ hmem using fun w => hfair w T
  refine ⟨T + Finset.univ.sup (fun w => τ w + 1), Nat.le_add_right _ _, fun w =>
    ⟨τ w, hτ w, ?_, hmem w⟩⟩
  have := Finset.le_sup (f := fun w => τ w + 1) (Finset.mem_univ w)
  omega

variable {F : Set V} {π : (u : V) → Option Route(I, u)}

-- Eventually every route held anywhere is good and follows `σ`.
theorem eventually_follows (hfix : I.IsFixed F π) (hrun : I.IsRun σ run)
    (hfair : ∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) {T₀ : ℕ} (hT₀ : ∀ t, T₀ ≤ t → ∀ u ∈ F, run t u = π u) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ t, T₁ ≤ t → ∀ w (q : Route(I, w)), run t w = some q →
      I.IsGood q.val ∧ I.Follows π F q.val := by
  have hin : ∀ t, T₀ ≤ t → ∀ w ∈ F, ∀ (q : Route(I, w)), run t w = some q →
      I.IsGood q.val ∧ I.Follows π F q.val := by
    intro t ht w hw q hq
    rw [hT₀ t ht w hw] at hq
    exact ⟨hfix.good w hw q hq, follows_of_map_eq hw q.val (by simp [hq])⟩
  -- Induction on the length of the routes.
  have hlen : ∀ ℓ, ∃ T, T₀ ≤ T ∧ ∀ t, T ≤ t → ∀ w, w ∉ F → ∀ (q : Route(I, w)),
      run t w = some q → q.val.length ≤ ℓ → I.IsGood q.val ∧ I.Follows π F q.val := by
    intro ℓ
    induction ℓ with
    | zero =>
      refine ⟨T₀, le_rfl, fun t _ w hw q _ hlen => absurd ?_ hw⟩
      have := Walk.eq_of_length_eq_zero (Nat.le_zero.1 hlen)
      exact this ▸ hfix.dest_mem
    | succ ℓ ih =>
      obtain ⟨T, hT, hTℓ⟩ := ih
      obtain ⟨T', hTT', hall⟩ := exists_all_activated hfair T
      refine ⟨T', le_trans hT hTT', fun t ht w hw q hq hlen => ?_⟩
      obtain ⟨τ₀, hτ₀, hτ₀', hmem₀⟩ := hall w
      obtain ⟨τ, hTτ, hτt, hmem, heq⟩ :=
        exists_last_activation hrun t τ₀ hτ₀ (lt_of_lt_of_le hτ₀' ht) hmem₀
      have hwd : w ≠ d := fun h => hw (h ▸ hfix.dest_mem)
      rw [heq] at hq
      obtain ⟨v, e, q', hq', hqq'⟩ := (((hrun τ w).1 hmem).2 hwd).1 q hq
      have hlen' : q'.val.length ≤ ℓ := by
        rw [hqq', Walk.length_cons] at hlen
        omega
      have hq'good : I.IsGood q'.val ∧ I.Follows π F q'.val := by
        by_cases hv : v ∈ F
        · exact hin τ (le_trans hT hTτ) v hv q' hq'
        · exact hTℓ τ hTτ v hv q' hq' hlen'
      rw [hqq']
      exact ⟨⟨hqq' ▸ q.prop, hq'good.1⟩, ⟨fun h => absurd h hw, fun _ => hq'good.2⟩⟩
  obtain ⟨T₁, hT₁, hT₁'⟩ := hlen (Nat.card V)
  refine ⟨T₁, hT₁, fun t ht w q hq => ?_⟩
  by_cases hw : w ∈ F
  · exact hin t (le_trans hT₁ ht) w hw q hq
  · exact hT₁' t ht w hw q hq (I.isPath_of_mem q.prop).length_lt_natCard.le

-- Once routes are clean, a best response at a vertex whose best route is direct is that route.
theorem eq_some_of_isBestResponse (hfix : I.IsFixed F π) {x : V} (hx : x ∉ F)
    {B : Route(I, x)} (hB : I.IsBest F π x B) {v : V} (h : G.Adj x v) (r : Route(I, v))
    (hv : v ∈ F) (hr : π v = some r) (hBr : B.val = Walk.cons h r.val)
    {ρ : (u : V) → Option Route(I, u)} (hρF : ∀ u ∈ F, ρ u = π u)
    (hρ : ∀ w (q : Route(I, w)), ρ w = some q → I.IsGood q.val ∧ I.Follows π F q.val)
    {o : Option Route(I, x)} (ho : I.IsBestResponse ρ x o) : o = some B := by
  have hxd : x ≠ d := fun hxd => hx (hxd ▸ hfix.dest_mem)
  have hle := (ho.2 hxd).2 B v h r (by rw [hρF v hv]; exact hr) hBr
  cases o with
  | none => exact absurd hle (Nat.not_le.2 (I.rank_pos B hxd))
  | some r' =>
    obtain ⟨w, e, q', hq', hrq'⟩ := (ho.2 hxd).1 r' rfl
    have hq'good := hρ w q' hq'
    have hge : I.rank r' ≤ I.rank B := hB.2 r' (by rw [hrq']; exact ⟨hrq' ▸ r'.prop, hq'good.1⟩)
      (by rw [hrq']; exact ⟨fun h => absurd h hx, fun _ => hq'good.2⟩)
    have hsnd : r'.val.snd = B.val.snd := by
      by_contra hsnd
      exact I.rank_ne_of_snd_ne r' B hxd hsnd (le_antisymm hge hle)
    rw [hrq', hBr, Walk.snd_cons, Walk.snd_cons] at hsnd
    subst hsnd
    rw [hρF w hv, hr] at hq'
    cases hq'
    exact congrArg some (Subtype.ext (hrq'.trans hBr.symm))

-- Once routes are clean and no vertex outside `F` has a direct route, a best response outside `F`
-- is no route.
theorem eq_none_of_isBestResponse (hfix : I.IsFixed F π)
    (hD : ∀ u, u ∉ F → ¬ I.HasDirect F π u) {u : V} (hu : u ∉ F)
    {ρ : (u : V) → Option Route(I, u)} (hρF : ∀ u ∈ F, ρ u = π u)
    (hρ : ∀ w (q : Route(I, w)), ρ w = some q → I.IsGood q.val ∧ I.Follows π F q.val)
    {o : Option Route(I, u)} (ho : I.IsBestResponse ρ u o) : o = none := by
  have hud : u ≠ d := fun hud => hu (hud ▸ hfix.dest_mem)
  cases o with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨w, e, q, hq, hpq⟩ := (ho.2 hud).1 p rfl
    have hqgood := hρ w q hq
    by_cases hw : w ∈ F
    · rw [hρF w hw] at hq
      exact hD u hu ⟨w, e, q, hw, hq, hpq ▸ p.prop⟩
    · obtain ⟨y, z, R, h, q', hy, hz, hq', hsplit⟩ :=
        exists_split hfix.dest_mem hfix.dest q.val hw hqgood.2
      have hgood : I.IsGood (Walk.cons h q'.val) := isGood_of_append R _ (hsplit ▸ hqgood.1)
      exact hD y hy ⟨z, h, q', hz, hq', hgood.1⟩

-- A vertex whose best responses are eventually determined keeps that response after its next
-- activation.
theorem eventually_eq_of_isBestResponse (hrun : I.IsRun σ run)
    (hfair : ∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) {x : V} {T : ℕ} {o₀ : Option Route(I, x)}
    (hresp : ∀ τ, T ≤ τ → ∀ o, I.IsBestResponse (run τ) x o → o = o₀) :
    ∃ T', ∀ t, T' ≤ t → run t x = o₀ := by
  obtain ⟨τ₀, hτ₀, hmem₀⟩ := hfair x T
  refine ⟨τ₀ + 1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hmem : x ∈ σ t
    · exact hresp t (by omega) _ ((hrun t x).1 hmem)
    · rw [(hrun t x).2 hmem]
      rcases Nat.lt_or_ge (τ₀ + 1) (t + 1) with h | h
      · exact ih (by omega)
      · have : t = τ₀ := by omega
        subst this
        exact absurd hmem₀ hmem

-- Without a dispute wheel, if a run eventually holds a fixed assignment on `F`, it eventually holds
-- a stable assignment.
theorem eventually_isStable_of_isFixed (hno : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k))
    (hrun : I.IsRun σ run) (hfair : ∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) (n : ℕ) :
    ∀ (F : Set V) (π : (u : V) → Option Route(I, u)), I.IsFixed F π → Fᶜ.ncard = n →
      (∃ T₀, ∀ t, T₀ ≤ t → ∀ u ∈ F, run t u = π u) →
      ∃ π', I.IsStable π' ∧ ∃ T, ∀ t, T ≤ t → run t = π' := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro F π hfix hcard ⟨T₀, hT₀⟩
  obtain ⟨T₁, hT₁, hclean⟩ := eventually_follows hfix hrun hfair hT₀
  have hρF : ∀ τ, T₁ ≤ τ → ∀ u ∈ F, run τ u = π u := fun τ hτ => hT₀ τ (le_trans hT₁ hτ)
  by_cases hD : ∃ u, u ∉ F ∧ I.HasDirect F π u
  swap
  · have hD' : ∀ u, u ∉ F → ¬ I.HasDirect F π u := fun u hu h => hD ⟨u, hu, h⟩
    have hall : ∀ u, ∃ T, ∀ t, T ≤ t → run t u = π u := by
      intro u
      by_cases hu : u ∈ F
      · exact ⟨T₀, fun t ht => hT₀ t ht u hu⟩
      · rw [hfix.outside u hu]
        exact eventually_eq_of_isBestResponse hrun hfair (T := T₁) fun τ hτ o ho =>
          eq_none_of_isBestResponse hfix hD' hu (hρF τ hτ) (hclean τ hτ) ho
    choose T' hT' using hall
    have := Fintype.ofFinite V
    refine ⟨π, isStable_of_not_hasDirect hfix hD', Finset.univ.sup T', fun t ht => funext fun u =>
      hT' u t (le_trans (Finset.le_sup (Finset.mem_univ u)) ht)⟩
  obtain ⟨u₀, hu₀, hD₀⟩ := hD
  by_cases hH : ∃ x, x ∉ F ∧ ∃ B, I.IsBest F π x B ∧ ∃ (v : V) (h : G.Adj x v) (r : Route(I, v)),
      v ∈ F ∧ π v = some r ∧ B.val = Walk.cons h r.val
  · obtain ⟨x, hx, B, hB, v, h, r, hv, hr, hBr⟩ := hH
    obtain ⟨T₂, hT₂⟩ := eventually_eq_of_isBestResponse hrun hfair (T := T₁) fun τ hτ o ho =>
      eq_some_of_isBestResponse hfix hx hB h r hv hr hBr (hρF τ hτ) (hclean τ hτ) ho
    have hxc : x ∈ Fᶜ := hx
    have hpos : 0 < n := hcard ▸ (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hxc⟩
    refine ih _ (Nat.sub_lt hpos Nat.one_pos) _ _ (isFixed_update hfix hx hB h r hv hr hBr) ?_
      ⟨max T₀ T₂, fun t ht u hu => ?_⟩
    · have h1 := Set.ncard_add_ncard_compl F
      have h2 := Set.ncard_add_ncard_compl (insert x F)
      rw [Set.ncard_insert_of_notMem hx] at h2
      omega
    · by_cases hux : u = x
      · subst hux
        rw [Function.update_self]
        exact hT₂ t (le_trans (le_max_right _ _) ht)
      · rw [Function.update_of_ne hux]
        exact hT₀ t (le_trans (le_max_left _ _) ht) u ((Set.mem_insert_iff.1 hu).resolve_left hux)
  · obtain ⟨k, hk, ⟨W⟩⟩ := exists_disputeWheel_of_stuck hfix hu₀ hD₀
      (fun u hu B hB hdir => hH ⟨u, hu, B, hB, hdir⟩)
    exact ((@hno k hk).false W).elim

-- Without a dispute wheel, every run of the best-response dynamics with fair activation eventually
-- holds a stable assignment.
theorem eventually_eq_isStable (hno : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k))
    (hrun : I.IsRun σ run) (hfair : ∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) :
    ∃ π, I.IsStable π ∧ ∃ T, ∀ t, T ≤ t → run t = π := by
  obtain ⟨σ₀, hσd, hσo⟩ : ∃ σ₀ : (u : V) → Option Route(I, u),
      σ₀ d = some ⟨Walk.nil, I.nil_mem⟩ ∧ ∀ u, u ≠ d → σ₀ u = none := by
    classical
    exact ⟨Function.update (fun _ => none) d (some ⟨Walk.nil, I.nil_mem⟩),
      Function.update_self _ _ _, fun u hu => Function.update_of_ne hu _ _⟩
  have hfix : I.IsFixed {d} σ₀ := by
    refine ⟨rfl, hσd, fun u hu => hσo u hu, fun u hu hud => absurd hu hud,
      fun u hu r hr => ?_, fun u hu hud => absurd hu hud⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    rw [hσd] at hr
    cases hr
    trivial
  obtain ⟨T, hT⟩ := eventually_eq_of_isBestResponse hrun hfair (T := 0) (o₀ := σ₀ d)
    fun τ _ o ho => by
      obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
      rw [hσd]
      exact congrArg some (Subtype.ext ((I.mem_permitted_destination_iff p.val).1 p.prop))
  exact eventually_isStable_of_isFixed hno hrun hfair _ {d} σ₀ hfix rfl
    ⟨T, fun t ht u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact hT t ht⟩

-- Every assignment has a best response at every vertex.
theorem exists_isBestResponse (π : (u : V) → Option Route(I, u)) (u : V) :
    ∃ o, I.IsBestResponse π u o := by
  classical
  by_cases hu : u = d
  · subst hu
    exact ⟨some ⟨Walk.nil, I.nil_mem⟩, fun _ => rfl, fun h => absurd rfl h⟩
  have := finite_route (I := I) u
  set S : Set Route(I, u) := {p | ∃ (v : V) (e : G.Adj u v) (q : Route(I, v)), π v = some q ∧
    p.val = Walk.cons e q.val} with hSdef
  have hfin : S.Finite := Set.toFinite S
  by_cases hS : S.Nonempty
  · obtain ⟨B, hB, hmax⟩ := hfin.toFinset.exists_max_image (fun p => I.rank p)
      (by obtain ⟨p, hp⟩ := hS; exact ⟨p, hfin.mem_toFinset.2 hp⟩)
    rw [Set.Finite.mem_toFinset] at hB
    refine ⟨some B, fun h => absurd h hu, fun _ => ⟨fun p hp => ?_, fun p v e q hq hpq => ?_⟩⟩
    · cases hp
      exact hB
    · exact hmax p (hfin.mem_toFinset.2 ⟨v, e, q, hq, hpq⟩)
  · refine ⟨none, fun h => absurd h hu, fun _ => ⟨fun p hp => (by cases hp),
      fun p v e q hq hpq => absurd ⟨p, v, e, q, hq, hpq⟩ hS⟩⟩

-- Every activation sequence and initial assignment have a run.
theorem exists_isRun (σ : ℕ → Set V) (π₀ : (u : V) → Option Route(I, u)) :
    ∃ run, run 0 = π₀ ∧ I.IsRun σ run := by
  classical
  choose br hbr using exists_isBestResponse (I := I)
  let run : ℕ → (u : V) → Option Route(I, u) := fun t =>
    Nat.rec π₀ (fun t ρ u => if u ∈ σ t then br ρ u else ρ u) t
  refine ⟨run, rfl, fun t u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · change I.IsBestResponse (run t) u (if u ∈ σ t then br (run t) u else run t u)
    simp only [hu, ↓reduceIte]
    exact hbr _ _
  · change (if u ∈ σ t then br (run t) u else run t u) = run t u
    simp only [hu, ↓reduceIte]

end Dynamics

end Instance

/-! ### Instances given by vertex sequences -/

section Lists

variable {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {d : V}

-- The instance whose permitted walks at `u` are those whose vertex sequences are listed in
-- `allowed u`, an earlier entry ranking higher.
def Instance.ofLists (allowed : V → List (List V)) (hnodup : ∀ u, ∀ l ∈ allowed u, l.Nodup)
    (hd : [d] ∈ allowed d) : Instance G d where
  permitted u := {p | p.support ∈ allowed u}
  isPath_of_mem {u _} hp := (Walk.isPath_def _).2 (hnodup u _ hp)
  nil_mem := by simpa using hd
  rank {u} p := if u = d then 0 else (allowed u).length - (allowed u).idxOf p.val.support
  rank_pos {u} p hu := by
    have := List.idxOf_lt_length_of_mem (l := allowed u) p.prop
    simp only [hu, ↓reduceIte]
    omega
  rank_nil := by simp
  rank_ne_of_snd_ne {u} p q hu hsnd hrank := by
    apply hsnd
    have ha := List.idxOf_lt_length_of_mem (l := allowed u) p.prop
    have hb := List.idxOf_lt_length_of_mem (l := allowed u) q.prop
    simp only [hu, ↓reduceIte] at hrank
    have hidx : (allowed u).idxOf p.val.support = (allowed u).idxOf q.val.support := by omega
    rw [Walk.ext_support ((List.idxOf_inj p.prop).1 hidx)]

variable (G d) in
-- The stability conditions of `Instance.ofLists`, stated on the vertex sequences `s u` of the
-- selected routes: the destination selects `[d]`, every selected sequence is listed, and away from
-- the destination a selected sequence extends a neighbour's selected sequence by one vertex and
-- ranks at least as high as every listed one-vertex extension.
abbrev SequenceStable (allowed : V → List (List V)) (s : V → Option (List V)) : Prop :=
  s d = some [d] ∧ ∀ u, (∀ l ∈ s u, l ∈ allowed u) ∧
    (u ≠ d → (∀ l ∈ s u, ∃ v, G.Adj u v ∧ s v = some l.tail ∧ l = u :: l.tail) ∧
      ∀ v, G.Adj u v → ∀ l' ∈ s v, u :: l' ∈ allowed u →
        (allowed u).length - (allowed u).idxOf (u :: l') ≤
          (s u).elim 0 (fun l => (allowed u).length - (allowed u).idxOf l))

variable {allowed : V → List (List V)} {hnodup : ∀ u, ∀ l ∈ allowed u, l.Nodup}
  {hd : [d] ∈ allowed d}

local notation "LI" => (Instance.ofLists (G := G) allowed hnodup hd)

-- The vertex sequences of the routes an assignment selects.
def Instance.sequences (π : (u : V) → Option {p // p ∈ Instance.permitted LI u}) :
    V → Option (List V) :=
  fun u => (π u).map fun p => p.val.support

-- A walk is permitted in `Instance.ofLists` when its vertex sequence is listed.
theorem Instance.mem_ofLists_permitted {u : V} {p : G.Walk u d} :
    p ∈ Instance.permitted LI u ↔ p.support ∈ allowed u :=
  Iff.rfl

-- An assignment of `Instance.ofLists` is determined by its vertex sequences.
theorem Instance.eq_of_sequences_eq {π π' : (u : V) → Option {p // p ∈ Instance.permitted LI u}}
    (h : Instance.sequences π = Instance.sequences π') : π = π' := by
  funext u
  have hu := congrFun h u
  simp only [Instance.sequences] at hu
  cases hπ : π u with
  | none =>
    rw [hπ, Option.map_none] at hu
    cases hπ' : π' u with
    | none => rfl
    | some _ => rw [hπ', Option.map_some] at hu; cases hu
  | some p =>
    rw [hπ, Option.map_some] at hu
    cases hπ' : π' u with
    | none => rw [hπ', Option.map_none] at hu; cases hu
    | some p' =>
      rw [hπ', Option.map_some] at hu
      exact congrArg some (Subtype.ext (Walk.ext_support (Option.some_injective _ hu)))

-- An assignment of `Instance.ofLists` is stable exactly when its vertex sequences satisfy the
-- stability conditions on sequences.
theorem Instance.isStable_ofLists_iff (π : (u : V) → Option {p // p ∈ Instance.permitted LI u}) :
    (LI).IsStable π ↔ SequenceStable G d allowed (Instance.sequences π) := by
  rw [Instance.isStable_iff]
  have hrank : ∀ {u} (p : {p // p ∈ Instance.permitted LI u}), u ≠ d →
      (LI).rank p = (allowed u).length - (allowed u).idxOf p.val.support := by
    intro u p hu
    change (if u = d then 0 else _) = _
    simp only [hu, ↓reduceIte]
  have helim : ∀ {u}, u ≠ d → ((π u).elim 0 fun a => (LI).rank a) =
      (Instance.sequences π u).elim 0 (fun l => (allowed u).length - (allowed u).idxOf l) := by
    intro u hu
    cases h : π u with
    | none => simp [Instance.sequences, h]
    | some a => simp [Instance.sequences, h, hrank a hu]
  constructor
  · rintro ⟨hdst, hloc⟩
    refine ⟨by simp [Instance.sequences, hdst], fun u => ⟨fun l hl => ?_, fun hu => ⟨fun l hl => ?_,
      fun v hadj l' hv hmem => ?_⟩⟩⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hl)
      exact p.prop
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hl)
      obtain ⟨v, e, q, hq, hpq⟩ := (hloc u hu).1 p hp
      refine ⟨v, e, ?_, by rw [hpq, Walk.support_cons, List.tail_cons]⟩
      simp [Instance.sequences, hq, hpq, Walk.support_cons]
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hv)
      have hle := (hloc u hu).2 ⟨Walk.cons hadj q.val, by
          change (Walk.cons hadj q.val).support ∈ allowed u
          rw [Walk.support_cons]
          exact hmem⟩ v hadj q hq rfl
      rw [hrank _ hu, helim hu] at hle
      simpa [Walk.support_cons] using hle
  · rintro ⟨hdst, hloc⟩
    refine ⟨?_, fun u hu => ⟨fun p hp => ?_, fun p v e q hq hpq => ?_⟩⟩
    · obtain ⟨p, hp, hps⟩ := Option.map_eq_some_iff.1 hdst
      rw [hp]
      exact congrArg some (Subtype.ext (Walk.ext_support (by simpa using hps)))
    · obtain ⟨v, hadj, hv, hpl⟩ :=
        ((hloc u).2 hu).1 p.val.support (by simp [Instance.sequences, hp])
      obtain ⟨q, hq, hql⟩ := Option.map_eq_some_iff.1 hv
      exact ⟨v, hadj, q, hq, Walk.ext_support (by rw [hpl, Walk.support_cons, hql])⟩
    · have hle := ((hloc u).2 hu).2 v e q.val.support (by simp [Instance.sequences, hq])
        (by
          have := p.prop
          rw [hpq] at this
          change (Walk.cons e q.val).support ∈ allowed u at this
          rwa [Walk.support_cons] at this)
      rw [hrank p hu, helim hu, hpq, Walk.support_cons]
      exact hle

-- Vertex sequences that routes realize come from an assignment.
theorem Instance.exists_sequences_eq (s : V → Option (List V))
    (hs : ∀ u l, s u = some l → ∃ p : {p // p ∈ Instance.permitted LI u}, p.val.support = l) :
    ∃ π : (u : V) → Option {p // p ∈ Instance.permitted LI u}, Instance.sequences π = s := by
  choose f hf using hs
  refine ⟨fun u => match h : s u with | none => none | some l => some (f u l h), ?_⟩
  funext u
  simp only [Instance.sequences]
  split
  · next h => rw [h, Option.map_none]
  · next l h => rw [Option.map_some, hf, h]

-- The options for the vertex sequence selected at `u`.
theorem Instance.sequences_mem (π : (u : V) → Option {p // p ∈ Instance.permitted LI u}) (u : V) :
    Instance.sequences π u ∈ none :: (allowed u).map some := by
  cases h : π u with
  | none => simp [Instance.sequences, h]
  | some p =>
    simp only [Instance.sequences, h, Option.map_some, List.mem_cons, reduceCtorEq, false_or,
      List.mem_map, Option.some.injEq, exists_eq_right]
    exact p.prop

end Lists

/-! ### BAD GADGET and DISAGREE -/

-- The edges of BAD GADGET: the destination `0` is adjacent to `1`, `2` and `3`, and the other
-- edges are `{1, 2}`, `{1, 3}`, `{2, 4}` and `{3, 4}`.
def badGadgetEdges : List (Sym2 (Fin 5)) :=
  [s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4), s(3, 4)]

-- The graph of BAD GADGET.
def badGadgetGraph : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ s(a, b) ∈ badGadgetEdges
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [show s(b, a) = s(a, b) from Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel badGadgetGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ s(a, b) ∈ badGadgetEdges))

-- The permitted paths of BAD GADGET, best first: `1` prefers `1 3 0` to `1 0`, `2` prefers
-- `2 1 0` to `2 0`, `3` prefers `3 4 2 0` to `3 0`, and `4` prefers `4 2 0` to `4 3 0`.
def badGadgetPaths : Fin 5 → List (List (Fin 5)) :=
  ![[[0]], [[1, 3, 0], [1, 0]], [[2, 1, 0], [2, 0]], [[3, 4, 2, 0], [3, 0]], [[4, 2, 0], [4, 3, 0]]]

-- BAD GADGET, with destination `0`.
def badGadget : Instance badGadgetGraph 0 :=
  Instance.ofLists badGadgetPaths (by decide) (by decide)

-- The permitted paths of DISAGREE, on the triangle, best first: `1` prefers `1 2 0` to `1 0`,
-- and `2` prefers `2 1 0` to `2 0`.
def disagreePaths : Fin 3 → List (List (Fin 3)) :=
  ![[[0]], [[1, 2, 0], [1, 0]], [[2, 1, 0], [2, 0]]]

-- DISAGREE, with destination `0`.
def disagree : Instance (⊤ : SimpleGraph (Fin 3)) 0 :=
  Instance.ofLists disagreePaths (by decide) (by decide)

-- BAD GADGET has no stable assignment.
theorem badGadget_not_isStable (π : (u : Fin 5) → Option Route(badGadget, u)) :
    ¬ badGadget.IsStable π := by
  intro h
  have hs := (Instance.isStable_ofLists_iff (allowed := badGadgetPaths) (hnodup := by decide)
    (hd := by decide) π).1 h
  have key : ∀ a ∈ none :: (badGadgetPaths 0).map some, ∀ b ∈ none :: (badGadgetPaths 1).map some,
      ∀ c ∈ none :: (badGadgetPaths 2).map some, ∀ e ∈ none :: (badGadgetPaths 3).map some,
      ∀ f ∈ none :: (badGadgetPaths 4).map some,
        ¬ SequenceStable badGadgetGraph 0 badGadgetPaths ![a, b, c, e, f] := by
    decide +kernel
  have heq : Instance.sequences π = ![Instance.sequences π 0, Instance.sequences π 1,
      Instance.sequences π 2, Instance.sequences π 3, Instance.sequences π 4] := by
    funext u
    fin_cases u <;> rfl
  rw [heq] at hs
  exact key _ (Instance.sequences_mem π 0) _ (Instance.sequences_mem π 1) _
    (Instance.sequences_mem π 2) _ (Instance.sequences_mem π 3) _ (Instance.sequences_mem π 4) hs

-- The walks of BAD GADGET's dispute wheel.
private def bg10 : badGadgetGraph.Walk 1 0 := .cons (by decide) .nil
private def bg20 : badGadgetGraph.Walk 2 0 := .cons (by decide) .nil
private def bg30 : badGadgetGraph.Walk 3 0 := .cons (by decide) .nil
private def bg13 : badGadgetGraph.Walk 1 3 := .cons (by decide) .nil
private def bg342 : badGadgetGraph.Walk 3 2 := .cons (v := 4) (by decide) (.cons (by decide) .nil)
private def bg21 : badGadgetGraph.Walk 2 1 := .cons (by decide) .nil

-- A dispute wheel of BAD GADGET, with pivots `1`, `3` and `2`.
theorem badGadget_disputeWheel : Nonempty (DisputeWheel badGadget 3) := ⟨{
  pivot := ![1, 3, 2]
  spoke := fun i => match i with
    | ⟨0, _⟩ => ⟨bg10, show bg10.support ∈ badGadgetPaths 1 by decide⟩
    | ⟨1, _⟩ => ⟨bg30, show bg30.support ∈ badGadgetPaths 3 by decide⟩
    | ⟨2, _⟩ => ⟨bg20, show bg20.support ∈ badGadgetPaths 2 by decide⟩
    | ⟨n + 3, h⟩ => absurd h (by omega)
  rim := fun i => match i with
    | ⟨0, _⟩ => bg13
    | ⟨1, _⟩ => bg342
    | ⟨2, _⟩ => bg21
    | ⟨n + 3, h⟩ => absurd h (by omega)
  rim_pos := by decide
  splice_mem := fun i => Instance.mem_ofLists_permitted.2 (by fin_cases i <;> decide)
  rank_le := by decide }⟩

-- DISAGREE has exactly two stable assignments.
theorem disagree_isStable : ∃ π₁ π₂ : (u : Fin 3) → Option Route(disagree, u),
    disagree.IsStable π₁ ∧ disagree.IsStable π₂ ∧ π₁ ≠ π₂ ∧
      ∀ π, disagree.IsStable π → π = π₁ ∨ π = π₂ := by
  have hiff := fun π => Instance.isStable_ofLists_iff (G := ⊤) (d := (0 : Fin 3))
    (allowed := disagreePaths) (hnodup := by decide) (hd := by decide) π
  obtain ⟨π₁, h₁⟩ := Instance.exists_sequences_eq (G := ⊤) (d := (0 : Fin 3))
    (allowed := disagreePaths) (hnodup := by decide) (hd := by decide)
    ![some [0], some [1, 2, 0], some [2, 0]] (by
      intro u l h
      fin_cases u <;> cases h
      · exact ⟨⟨Walk.nil, Instance.mem_ofLists_permitted.2 (by decide)⟩, rfl⟩
      · exact ⟨⟨Walk.cons (v := 2) (by decide) (Walk.cons (by decide) Walk.nil),
          Instance.mem_ofLists_permitted.2 (by decide)⟩, rfl⟩
      · exact ⟨⟨Walk.cons (by decide) Walk.nil, Instance.mem_ofLists_permitted.2 (by decide)⟩,
          rfl⟩)
  obtain ⟨π₂, h₂⟩ := Instance.exists_sequences_eq (G := ⊤) (d := (0 : Fin 3))
    (allowed := disagreePaths) (hnodup := by decide) (hd := by decide)
    ![some [0], some [1, 0], some [2, 1, 0]] (by
      intro u l h
      fin_cases u <;> cases h
      · exact ⟨⟨Walk.nil, Instance.mem_ofLists_permitted.2 (by decide)⟩, rfl⟩
      · exact ⟨⟨Walk.cons (by decide) Walk.nil, Instance.mem_ofLists_permitted.2 (by decide)⟩,
          rfl⟩
      · exact ⟨⟨Walk.cons (v := 1) (by decide) (Walk.cons (by decide) Walk.nil),
          Instance.mem_ofLists_permitted.2 (by decide)⟩, rfl⟩)
  refine ⟨π₁, π₂, (hiff π₁).2 (by rw [h₁]; decide), (hiff π₂).2 (by rw [h₂]; decide),
    fun h => ?_, fun π hπ => ?_⟩
  · have := congrFun (congrArg Instance.sequences h) 1
    rw [h₁, h₂] at this
    exact absurd this (by decide)
  · have hs := (hiff π).1 hπ
    have key : ∀ b ∈ none :: (disagreePaths 1).map some, ∀ c ∈ none :: (disagreePaths 2).map some,
        SequenceStable ⊤ 0 disagreePaths ![some [0], b, c] →
          (b = some [1, 2, 0] ∧ c = some [2, 0]) ∨ (b = some [1, 0] ∧ c = some [2, 1, 0]) := by
      intro b hb c hc
      have hb' : b ∈ [none, some [1, 2, 0], some [1, 0]] := hb
      have hc' : c ∈ [none, some [2, 1, 0], some [2, 0]] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb' hc'
      rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;> decide
    have ha : Instance.sequences π 0 = some [0] := hs.1
    have heq : Instance.sequences π = ![some [0], Instance.sequences π 1,
        Instance.sequences π 2] := by
      funext u
      fin_cases u
      · exact ha
      · rfl
      · rfl
    rw [heq] at hs
    rcases key _ (Instance.sequences_mem π 1) _ (Instance.sequences_mem π 2) hs with
      ⟨hb, hc⟩ | ⟨hb, hc⟩
    · refine Or.inl (Instance.eq_of_sequences_eq ?_)
      rw [h₁]
      funext u
      fin_cases u <;> simp [ha, hb, hc]
    · refine Or.inr (Instance.eq_of_sequences_eq ?_)
      rw [h₂]
      funext u
      fin_cases u <;> simp [ha, hb, hc]

-- The walks of DISAGREE's dispute wheel.
private def dg10 : (⊤ : SimpleGraph (Fin 3)).Walk 1 0 := .cons (by decide) .nil
private def dg20 : (⊤ : SimpleGraph (Fin 3)).Walk 2 0 := .cons (by decide) .nil
private def dg12 : (⊤ : SimpleGraph (Fin 3)).Walk 1 2 := .cons (by decide) .nil
private def dg21 : (⊤ : SimpleGraph (Fin 3)).Walk 2 1 := .cons (by decide) .nil

-- A dispute wheel of DISAGREE, with pivots `1` and `2`.
theorem disagree_disputeWheel : Nonempty (DisputeWheel disagree 2) := ⟨{
  pivot := ![1, 2]
  spoke := fun i => match i with
    | ⟨0, _⟩ => ⟨dg10, show dg10.support ∈ disagreePaths 1 by decide⟩
    | ⟨1, _⟩ => ⟨dg20, show dg20.support ∈ disagreePaths 2 by decide⟩
    | ⟨n + 2, h⟩ => absurd h (by omega)
  rim := fun i => match i with
    | ⟨0, _⟩ => dg12
    | ⟨1, _⟩ => dg21
    | ⟨n + 2, h⟩ => absurd h (by omega)
  rim_pos := by decide
  splice_mem := fun i => Instance.mem_ofLists_permitted.2 (by fin_cases i <;> decide)
  rank_le := by decide }⟩

/-! ### The theorem -/

/-- **No dispute wheel: a unique stable assignment, reached by fair best-response dynamics.**
Let `I` be a stable paths problem (`Instance`): a finite
simple graph with a destination $d$; at each vertex $u$ a set of permitted simple paths from $u$ to
$d$, the destination permitting its trivial path; and ranks in $\mathbb{N}$, positive away from
$d$, with paths through different next hops ranked differently, a higher rank being preferred. An
assignment selects at each vertex a permitted path or no path; it is stable (`Instance.IsStable`)
when it selects the trivial path at $d$ and, at every other vertex, a permitted one-edge extension
of a neighbour's selected path of maximal rank, or no path when there is none. A dispute wheel
(`DisputeWheel`) of size $k > 0$ consists of pivots $u_i$ ($i \in \mathbb{Z}/k$), permitted spokes
$Q_i$ from $u_i$ to $d$ and rims $R_i$ from $u_i$ to $u_{i+1}$ with at least one edge, such that
each $R_i Q_{i+1}$ is permitted at $u_i$ and ranked at least as high as $Q_i$. In a run of the
best-response dynamics with activation sets $\sigma(t)$ (`Instance.IsRun`), at each time $t$ every
vertex of $\sigma(t)$ switches to a best response to the current assignment
(`Instance.IsBestResponse`: the destination to a path, which is its trivial path; any other vertex
to a permitted one-edge extension of a neighbour's current path of maximal rank, or to no path
when there is none), and every other vertex keeps its path; activation is fair when every vertex
is activated at arbitrarily late times. Then:

1. if `I` has no dispute wheel, it has exactly one stable assignment $\pi$, and every run of the
   best-response dynamics with fair activation, from any initial assignment, equals $\pi$ from
   some time on;
2. if `I` has two distinct stable assignments, it has a dispute wheel;
3. BAD GADGET (`badGadget`: vertices $0, \dots, 4$ with destination $0$, the edges $\{0, 1\}$,
   $\{0, 2\}$, $\{0, 3\}$, $\{1, 2\}$, $\{1, 3\}$, $\{2, 4\}$ and $\{3, 4\}$ of its permitted paths,
   and permitted paths, best first, $(1\,3\,0), (1\,0)$ at $1$; $(2\,1\,0), (2\,0)$ at $2$;
   $(3\,4\,2\,0), (3\,0)$ at $3$; and $(4\,2\,0), (4\,3\,0)$ at $4$) has no stable assignment and
   has a dispute wheel, of size $3$;
4. DISAGREE (`disagree`: the triangle on $0, 1, 2$ with destination $0$ and permitted paths, best
   first, $(1\,2\,0), (1\,0)$ at $1$ and $(2\,1\,0), (2\,0)$ at $2$) has exactly two stable
   assignments and has a dispute wheel, of size $2$.

Source: T. G. Griffin, F. B. Shepherd and G. Wilfong, "The stable paths problem and interdomain
routing", *IEEE/ACM Transactions on Networking* 10(2) (2002), 232–243 (the published version);
numbering of the authors' version on F. B. Shepherd's homepage, the version read: Section V.C,
Theorem V.3, and Section V.D, Theorem V.4, for item 1's stable assignment and item 2; Figures 2 (d)
and 3, with Section III, for BAD GADGET and DISAGREE and their stable assignments; and Section V.B
for BAD GADGET's dispute wheel. The convergence of best-response dynamics with fair
activation in item 1 is derived here: the source proves convergence (Section V.E, Theorem V.9) for
its Simple Path Vector Protocol, in which vertices exchange paths through message queues. -/
theorem existsUnique_isStable_of_noDisputeWheel (I : Instance G d) :
    ((∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k)) →
      ∃ π, I.IsStable π ∧ (∀ π', I.IsStable π' → π' = π) ∧
        ∀ (σ : ℕ → Set V) (run : ℕ → (u : V) → Option Route(I, u)), I.IsRun σ run →
          (∀ u T, ∃ t, T ≤ t ∧ u ∈ σ t) → ∃ T, ∀ t, T ≤ t → run t = π) ∧
    (∀ π₁ π₂ : (u : V) → Option Route(I, u), I.IsStable π₁ → I.IsStable π₂ → π₁ ≠ π₂ →
      ∃ (k : ℕ) (_ : NeZero k), Nonempty (DisputeWheel I k)) ∧
    ((∀ π, ¬ badGadget.IsStable π) ∧ Nonempty (DisputeWheel badGadget 3)) ∧
    ((∃ π₁ π₂ : (u : Fin 3) → Option Route(disagree, u), disagree.IsStable π₁ ∧
        disagree.IsStable π₂ ∧ π₁ ≠ π₂ ∧ ∀ π, disagree.IsStable π → π = π₁ ∨ π = π₂) ∧
      Nonempty (DisputeWheel disagree 2)) := by
  refine ⟨fun hno => ?_, fun π₁ π₂ h₁ h₂ hne => ?_,
    ⟨badGadget_not_isStable, badGadget_disputeWheel⟩, ⟨disagree_isStable, disagree_disputeWheel⟩⟩
  · obtain ⟨π, hπ, huniq⟩ := I.existsUnique_isStable hno
    refine ⟨π, hπ, huniq, fun σ run hrun hfair => ?_⟩
    obtain ⟨π', hπ', T, hT⟩ := I.eventually_eq_isStable hno hrun hfair
    exact ⟨T, fun t ht => (hT t ht).trans (huniq π' hπ')⟩
  · by_contra hw
    have hno : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel I k) :=
      fun k hk => ⟨fun W => hw ⟨k, hk, ⟨W⟩⟩⟩
    obtain ⟨π, -, huniq⟩ := I.existsUnique_isStable hno
    exact hne ((huniq π₁ h₁).trans (huniq π₂ h₂).symm)

end MathlibExt.GameTheory.StablePaths
