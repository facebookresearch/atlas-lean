/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.InverseLimitDomain
public import MathlibExt.Order.ScottContinuity.FunctionSpace

/-!
# Scott’s inverse limit for a chosen projection pair

This module defines the lifted tower and its coherent-sequence limit, and proves Scott’s
function-space isomorphism with the specified coordinate projections and supremum formulas.

D. Scott, *Continuous Lattices*, Oxford PRG-7 (1971), Proposition 3.7, Section 4,
Propositions 4.1–4.2 and Theorem 4.4 (including the formulas in its proof).
See also H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, revised edition,
North-Holland (1984).
-/

@[expose] public section

namespace MathlibExt.Order.ScottDInfinityWanted

open Set Topology Topology.WithScott
open MathlibExt.Order.ScottContinuity.ContinuousLattice

universe u

noncomputable section

/-- Scott-continuous maps, ordered pointwise. -/
abbrev Maps (A B : Type u) [Preorder A] [Preorder B] :=
  {f : A → B // ScottContinuous f}

@[instance_reducible, local instance]
def mapsSupSet (A B : Type u) [CompleteLattice A] [CompleteLattice B] :
    SupSet (Maps A B) where
  sSup s := ⟨sSup (Subtype.val '' s),
    ScottContinuity.FunctionSpace.scottContinuous_sSup (by
      rintro _ ⟨f, _, rfl⟩
      exact f.2)⟩

@[instance_reducible, local instance]
def mapsLattice (A B : Type u) [CompleteLattice A] [CompleteLattice B] :
    CompleteLattice (Maps A B) :=
  completeLatticeOfSup _ fun s =>
    ⟨fun f hf => le_sSup (s := Subtype.val '' s) ⟨f, hf, rfl⟩,
      fun g hg => sSup_le (s := Subtype.val '' s) (by
        rintro _ ⟨f, hf, rfl⟩
        exact hg hf)⟩

theorem maps_sSup_apply (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (s : Set (Maps A B)) (x : A) :
    (sSup s).1 x = sSup ((fun f : Maps A B => f.1 x) '' s) := by
  change (sSup (Subtype.val '' s)) x = _
  simp only [sSup_image, iSup_apply]

/-- Pre- and post-composition on Scott-continuous function spaces. -/
def composeMap (A B X Y : Type u) [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice X] [CompleteLattice Y] (out : Maps B Y) (arg : Maps X A) :
    Maps (Maps A B) (Maps X Y) := by
  let c (f : Maps A B) : Maps X Y :=
    ⟨out.1 ∘ f.1 ∘ arg.1, (arg.2.comp f.2).comp out.2⟩
  refine ⟨c, ScottContinuous.of_map_sSup ?_⟩
  intro s hne hd
  apply Subtype.ext
  funext x
  have he : DirectedOn (· ≤ ·) ((fun f : Maps A B => f.1 (arg.1 x)) '' s) := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hfh, hgh⟩ := hd f hf g hg
    exact ⟨h.1 (arg.1 x), ⟨h, hh, rfl⟩, hfh _, hgh _⟩
  change out.1 ((sSup s).1 (arg.1 x)) = (sSup (c '' s)).1 x
  rw [maps_sSup_apply, maps_sSup_apply,
    out.2.map_sSup (hne.image _) he]
  simp only [← Set.image_comp]
  rfl

/-- A Scott-continuous embedding-projection pair. -/
structure ProjectionPair (A B : Type u) [CompleteLattice A] [CompleteLattice B] where
  emb : Maps A B
  proj : Maps B A
  retract (x : A) : proj.1 (emb.1 x) = x
  approx (y : B) : emb.1 (proj.1 y) ≤ y

/-- Scott's lifted pair: conjugate by the preceding embedding and projection. -/
def ProjectionPair.lift (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (q : ProjectionPair A B) : ProjectionPair (Maps A A) (Maps B B) where
  emb := composeMap A A B B q.emb q.proj
  proj := composeMap B B A A q.proj q.emb
  retract f := Subtype.ext (funext fun x => by
    change q.proj.1 (q.emb.1 (f.1 (q.proj.1 (q.emb.1 x)))) = f.1 x
    rw [q.retract, q.retract])
  approx g x := (q.approx _).trans (g.2.monotone (q.approx x))

/-- A lattice together with its carrier, for iterating the function-space construction. -/
structure Stage where
  carrier : Type u
  lattice : CompleteLattice carrier

attribute [local instance] Stage.lattice

/-- The tower `D₀ = A`, `Dₙ₊₁ = [Dₙ → Dₙ]`. -/
def stage (A : Type u) [CompleteLattice A] : ℕ → Stage.{u}
  | 0 => ⟨A, inferInstance⟩
  | n + 1 => ⟨Maps (stage A n).carrier (stage A n).carrier, inferInstance⟩

abbrev Level (A : Type u) [CompleteLattice A] (n : ℕ) := (stage A n).carrier

/-- Iterate the lift of the chosen initial pair. -/
def link (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A)) :
    (n : ℕ) → ProjectionPair (Level A n) (Level A (n + 1))
  | 0 => q
  | n + 1 => ProjectionPair.lift _ _ (link A q n)

/-- Coherent sequences in the specified lifted tower, with pointwise order. -/
abbrev Limit (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A)) :=
  {x : (n : ℕ) → Level A n // ∀ n, (link A q n).proj.1 (x (n + 1)) = x n}

/-- The coordinate projection from the inverse limit. -/
def coord (A : Type u) [CompleteLattice A] (q : ProjectionPair A (Maps A A))
    (n : ℕ) (x : Limit A q) : Level A n := x.1 n

private theorem pair_gc (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (q : ProjectionPair A B) : GaloisConnection q.emb.1 q.proj.1 := by
  intro a b
  exact ⟨fun h => (q.retract a).symm.le.trans (q.proj.2.monotone h),
    fun h => (q.emb.2.monotone h).trans (q.approx b)⟩

private def pair_comp (A B C : Type u) [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice C] (q : ProjectionPair A B) (r : ProjectionPair B C) :
    ProjectionPair A C where
  emb := ⟨r.emb.1 ∘ q.emb.1, q.emb.2.comp r.emb.2⟩
  proj := ⟨q.proj.1 ∘ r.proj.1, r.proj.2.comp q.proj.2⟩
  retract a := by
    change q.proj.1 (r.proj.1 (r.emb.1 (q.emb.1 a))) = a
    rw [r.retract, q.retract]
  approx c := (r.emb.2.monotone (q.approx _)).trans (r.approx c)

private def pair_id (A : Type u) [CompleteLattice A] : ProjectionPair A A :=
  ⟨⟨id, ScottContinuous.id⟩, ⟨id, ScottContinuous.id⟩, fun _ => rfl, fun _ => le_rfl⟩

private def between (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) {i j : ℕ} (h : i ≤ j) :
    ProjectionPair (Level A i) (Level A j) :=
  Nat.leRecOn (motive := fun k => ProjectionPair (Level A i) (Level A k)) h
    (fun {k} r => pair_comp _ _ _ r (link A q k)) (pair_id _)

private theorem between_refl (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (i : ℕ) :
    between A q (le_refl i) = pair_id _ := Nat.leRecOn_self _

private theorem between_step (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) {i j : ℕ} (h : i ≤ j) :
    between A q (Nat.le_succ_of_le h) =
      pair_comp _ _ _ (between A q h) (link A q j) := Nat.leRecOn_succ h _

private theorem between_first (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) {i j : ℕ} (h : i + 1 ≤ j) (a : Level A j) :
    (between A q (Nat.le_of_succ_le h)).proj.1 a =
      (link A q i).proj.1 ((between A q h).proj.1 a) := by
  induction j, h using Nat.le_induction with
  | base => rw [between_step A q (le_refl i), between_refl, between_refl]; rfl
  | succ j h ih =>
    rw [between_step, between_step]
    exact ih ((link A q j).proj.1 a)

@[instance_reducible, local instance]
private def limitInf (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) : InfSet (Limit A q) where
  sInf s := ⟨fun n => sInf ((fun x : Limit A q => x.1 n) '' s), fun n => by
    rw [(pair_gc _ _ (link A q n)).u_sInf_eq_sInf_image]
    simp only [← Set.image_comp]
    congr 2
    funext x
    exact x.2 n⟩

@[instance_reducible, local instance]
private def limitLattice (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) : CompleteLattice (Limit A q) :=
  completeLatticeOfInf _ fun s =>
    ⟨fun x hx n => sInf_le (s := (fun x : Limit A q => x.1 n) '' s) ⟨x, hx, rfl⟩,
      fun x hx n => le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hx hy n)⟩

private def move (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n k : ℕ) : Maps (Level A n) (Level A k) :=
  if h : n ≤ k then (between A q h).emb
  else (between A q (Nat.le_of_lt (Nat.lt_of_not_ge h))).proj

private theorem move_diagonal (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (a : Level A n) :
    (move A q n n).1 a = a := by
  simp only [move, dite_eq_left le_rfl, between_refl]
  rfl

private theorem move_coherent (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n k : ℕ) (a : Level A n) :
    (link A q k).proj.1 ((move A q n (k + 1)).1 a) = (move A q n k).1 a := by
  rcases le_or_gt n k with h | h
  · simp only [move, dite_eq_left h, dite_eq_left (Nat.le_succ_of_le h)]
    rw [between_step A q h]
    exact (link A q k).retract _
  · rcases Nat.eq_or_lt_of_le h with he | hl
    · subst n
      rw [move_diagonal, move, dite_eq_right (by omega), between_step A q (le_refl k), between_refl]
      rfl
    · rw [move, dite_eq_right (by omega), move, dite_eq_right (by omega)]
      exact (between_first A q h a).symm

private def insert (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (a : Level A n) : Limit A q :=
  ⟨fun k => (move A q n k).1 a, fun k => move_coherent A q n k a⟩

private theorem between_coord (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) {n k : ℕ} (h : n ≤ k) (x : Limit A q) :
    (between A q h).proj.1 (coord A q k x) = coord A q n x := by
  induction k, h using Nat.le_induction with
  | base => rw [between_refl]; rfl
  | succ k h ih =>
    rw [between_step]
    change (between A q h).proj.1 ((link A q k).proj.1 (x.1 (k + 1))) = _
    rw [x.2, ← ih]
    rfl

private theorem insert_below (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (x : Limit A q) :
    insert A q n (coord A q n x) ≤ x := by
  intro k
  change (move A q n k).1 (coord A q n x) ≤ coord A q k x
  unfold move
  split_ifs with h
  · rw [← between_coord A q h x]
    exact (between A q h).approx _
  · exact (between_coord A q _ x).le

private theorem insert_gc (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) :
    GaloisConnection (insert A q n) (coord A q n) := by
  intro a x
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · exact (move_diagonal A q n a).symm.le.trans (h n)
  · exact ((move A q n k).2.monotone h).trans (insert_below A q n x k)

private theorem directed_coord (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (s : Set (Limit A q)) (hne : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) (n : ℕ) :
    coord A q n (sSup s) = sSup (coord A q n '' s) := by
  have hc : ∀ k, DirectedOn (· ≤ ·) (coord A q k '' s) := by
    intro k
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
    exact ⟨coord A q k z, ⟨z, hz, rfl⟩, hxz k, hyz k⟩
  let z : Limit A q := ⟨fun k => sSup (coord A q k '' s), fun k => by
    rw [(link A q k).proj.2.map_sSup (hne.image _) (hc (k + 1))]
    simp only [← Set.image_comp]
    congr 2
    funext x
    exact x.2 k⟩
  have hz : sSup s = z := le_antisymm
    (sSup_le fun x hx k => le_sSup ⟨x, hx, rfl⟩)
    (fun k => sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact le_sSup hx k))
  exact congrArg (coord A q n) hz

private def limitPair (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) : ProjectionPair (Level A n) (Limit A q) where
  emb := ⟨insert A q n, ScottContinuous.of_map_sSup fun _ _ _ =>
    (insert_gc A q n).l_sSup_eq_sSup_image⟩
  proj := ⟨coord A q n, ScottContinuous.of_map_sSup fun s hne hd =>
    directed_coord A q s hne hd n⟩
  retract := move_diagonal A q n
  approx := insert_below A q n

private theorem continuous_of_retract (A B : Type u) [CompleteLattice A] [CompleteLattice B]
    (q : ProjectionPair A B) (hB : IsContinuousLattice B) : IsContinuousLattice A := by
  intro a
  let s : Set B := {b | WayBelow b (q.emb.1 a)}
  have hne : s.Nonempty := ⟨⊥, interior_maximal (t := univ)
    (fun _ _ => bot_le) isOpen_univ trivial⟩
  have hd : DirectedOn (· ≤ ·) s := by
    intro b hb c hc
    refine ⟨b ⊔ c, ?_, le_sup_left, le_sup_right⟩
    exact interior_maximal
      (t := interior {z : WithScott B | b ≤ ofScott z} ∩
        interior {z : WithScott B | c ≤ ofScott z})
      (fun z hz => sup_le (interior_subset hz.1) (interior_subset hz.2))
      (isOpen_interior.inter isOpen_interior) ⟨hb, hc⟩
  have he : a = sSup (q.proj.1 '' s) := by
    calc
      a = q.proj.1 (q.emb.1 a) := (q.retract a).symm
      _ = q.proj.1 (sSup s) := congrArg q.proj.1 (hB (q.emb.1 a))
      _ = _ := q.proj.2.map_sSup hne hd
  refine le_antisymm ?_ (sSup_le fun b hb => interior_subset hb)
  conv_lhs => rw [he]
  refine sSup_le ?_
  rintro _ ⟨b, hb, rfl⟩
  apply le_sSup
  have hc : Continuous (fun z : WithScott A => toScott (q.emb.1 (ofScott z))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ => trivial)).1
      q.emb.2.scottContinuousOn
  refine interior_maximal
    (t := (fun z : WithScott A => toScott (q.emb.1 (ofScott z))) ⁻¹'
      interior {z : WithScott B | b ≤ ofScott z}) ?_
    (isOpen_interior.preimage hc) hb
  intro z hz
  change q.proj.1 b ≤ ofScott z
  have h := q.proj.2.monotone (interior_subset hz)
  change q.proj.1 b ≤ q.proj.1 (q.emb.1 (ofScott z)) at h
  simpa only [q.retract] using h

private theorem levels_continuous (A : Type u) [CompleteLattice A]
    (hA : IsContinuousLattice A) (n : ℕ) : IsContinuousLattice (Level A n) := by
  obtain ⟨D, c, e, i, p, hD, hi, hp, hpi, hip⟩ :=
    InverseLimitDomainWanted.exists_orderIso_scottContinuous_self A hA
  let := c
  let r : ProjectionPair A D :=
    ⟨⟨i, hi⟩, ⟨p, hp⟩, fun a => congrFun hpi a, fun d => hip d⟩
  let t : ProjectionPair (Maps D D) D :=
    ⟨⟨e.symm, ScottContinuous.of_map_sSup fun s _ _ => by rw [e.symm.map_sSup, sSup_image]⟩,
      ⟨e, ScottContinuous.of_map_sSup fun s _ _ => by rw [e.map_sSup, sSup_image]⟩,
      fun f => e.apply_symm_apply f, fun d => (e.symm_apply_apply d).le⟩
  have h : ∀ k, Nonempty (ProjectionPair (Level A k) D) := by
    intro k
    induction k with
    | zero => exact ⟨r⟩
    | succ k ih =>
      obtain ⟨s⟩ := ih
      exact ⟨pair_comp _ _ _ (ProjectionPair.lift _ _ s) t⟩
  obtain ⟨s⟩ := h n
  exact continuous_of_retract _ _ s hD

private theorem insert_next (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (a : Level A n) :
    insert A q (n + 1) ((link A q n).emb.1 a) = insert A q n a := by
  apply eq_of_forall_ge_iff
  intro x
  rw [insert_gc A q (n + 1), insert_gc A q n]
  rw [pair_gc _ _ (link A q n)]
  rw [show (link A q n).proj.1 (coord A q (n + 1) x) = coord A q n x from x.2 n]

private def trunc (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (x : Limit A q) : Limit A q :=
  insert A q n (coord A q n x)

private theorem trunc_increasing (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) : Monotone fun n => trunc A q n x := by
  apply monotone_nat_of_le_succ
  intro n
  unfold trunc
  rw [← insert_next A q n]
  change insert A q (n + 1) ((link A q n).emb.1 (x.1 n)) ≤
    insert A q (n + 1) (x.1 (n + 1))
  rw [← x.2 n]
  exact (limitPair A q (n + 1)).emb.2.monotone ((link A q n).approx _)

private theorem trunc_sup (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) : (⨆ n, trunc A q n x) = x := by
  refine le_antisymm (iSup_le fun n => insert_below A q n x) fun n => ?_
  calc
    x.1 n = (trunc A q n x).1 n := (move_diagonal A q n _).symm
    _ ≤ _ := le_iSup (fun k => trunc A q k x) n n

private theorem limit_continuous (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (hA : IsContinuousLattice A) :
    IsContinuousLattice (Limit A q) := by
  intro x
  refine le_antisymm ?_ (sSup_le fun y hy => interior_subset hy)
  conv_lhs => rw [← trunc_sup A q x]
  refine iSup_le fun n => ?_
  have hn := levels_continuous A hA n (coord A q n x)
  change insert A q n (coord A q n x) ≤ _
  rw [hn, (insert_gc A q n).l_sSup_eq_sSup_image]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  apply le_sSup
  have hc : Continuous (fun z : WithScott (Limit A q) => toScott (coord A q n (ofScott z))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ => trivial)).1
      (limitPair A q n).proj.2.scottContinuousOn
  exact interior_maximal
    (t := (fun z : WithScott (Limit A q) => toScott (coord A q n (ofScott z))) ⁻¹'
      interior {z : WithScott (Level A n) | a ≤ ofScott z})
    (fun z hz => (insert_gc A q n _ _).2 (interior_subset hz))
    (isOpen_interior.preimage hc) ha

private def restrict (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) :
    Maps (Maps (Limit A q) (Limit A q)) (Level A (n + 1)) :=
  composeMap _ _ _ _ (limitPair A q n).proj (limitPair A q n).emb

private def extend (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) :
    Maps (Level A (n + 1)) (Maps (Limit A q) (Limit A q)) :=
  composeMap _ _ _ _ (limitPair A q n).emb (limitPair A q n).proj

private theorem restrict_next (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (f : Maps (Limit A q) (Limit A q)) :
    (link A q (n + 1)).proj.1 ((restrict A q (n + 1)).1 f) = (restrict A q n).1 f := by
  apply Subtype.ext
  funext a
  change (link A q n).proj.1
    (coord A q (n + 1) (f.1 (insert A q (n + 1) ((link A q n).emb.1 a)))) = _
  rw [insert_next A q n]
  exact (f.1 (insert A q n a)).2 n

private def abstract (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (f : Maps (Limit A q) (Limit A q)) : Limit A q :=
  ⟨fun n => match n with
    | 0 => (link A q 0).proj.1 ((restrict A q 0).1 f)
    | n + 1 => (restrict A q n).1 f,
    fun n => by cases n with
      | zero => rfl
      | succ n => exact restrict_next A q n f⟩

private def applyMap (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) : Maps (Limit A q) (Limit A q) :=
  ⨆ n, (extend A q n).1 (coord A q (n + 1) x)

private theorem abstract_mono (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) : Monotone (abstract A q) := by
  intro f g h n
  cases n with
  | zero => exact (link A q 0).proj.2.monotone ((restrict A q 0).2.monotone h)
  | succ n => exact (restrict A q n).2.monotone h

private theorem applyMap_mono (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) : Monotone (applyMap A q) := fun _ _ h =>
  iSup_mono fun n => (extend A q n).2.monotone (h (n + 1))

private theorem extend_increasing (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) :
    Monotone fun n => (extend A q n).1 (coord A q (n + 1) x) := by
  apply monotone_nat_of_le_succ
  intro n y
  let g : Maps (Level A (n + 1)) (Level A (n + 1)) := coord A q (n + 2) x
  change insert A q n ((coord A q (n + 1) x).1 (coord A q n y)) ≤
    insert A q (n + 1) (g.1 (coord A q (n + 1) y))
  have h (a : Level A n) : (coord A q (n + 1) x).1 a =
      (link A q n).proj.1 (g.1 ((link A q n).emb.1 a)) :=
    congrArg (fun f : Level A (n + 1) => f.1 a) (x.2 (n + 1)).symm
  rw [h, ← insert_next A q n]
  change insert A q (n + 1) ((link A q n).emb.1
    ((link A q n).proj.1 (g.1 ((link A q n).emb.1 (y.1 n))))) ≤
    insert A q (n + 1) (g.1 (y.1 (n + 1)))
  rw [← y.2 n]
  exact (limitPair A q (n + 1)).emb.2.monotone
    (((link A q n).approx _).trans (g.2.monotone ((link A q n).approx _)))

private theorem restrict_extend_same (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (n : ℕ) (g : Level A (n + 1)) :
    (restrict A q n).1 ((extend A q n).1 g) = g :=
  Subtype.ext (funext fun a => by
    change coord A q n (insert A q n (g.1 (coord A q n (insert A q n a)))) = g.1 a
    rw [show coord A q n (insert A q n a) = a from move_diagonal A q n a,
      show coord A q n (insert A q n (g.1 a)) = g.1 a from move_diagonal A q n (g.1 a)])

private theorem restrict_extend_later (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) {k m : ℕ} (h : k ≤ m) :
    (restrict A q k).1 ((extend A q m).1 (coord A q (m + 1) x)) = coord A q (k + 1) x := by
  let f := (extend A q m).1 (coord A q (m + 1) x)
  have hm : coord A q (m + 1) (abstract A q f) = coord A q (m + 1) x :=
    restrict_extend_same A q m _
  calc
    _ = (between A q (Nat.succ_le_succ h)).proj.1
        (coord A q (m + 1) (abstract A q f)) := (between_coord A q _ _).symm
    _ = _ := hm ▸ between_coord A q (Nat.succ_le_succ h) x

private theorem restrict_applyMap (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) (k : ℕ) :
    (restrict A q k).1 (applyMap A q x) = coord A q (k + 1) x := by
  have hd := (extend_increasing A q x).directed_le
  change (restrict A q k).1 (sSup (range _)) = _
  rw [(restrict A q k).2.map_sSup (range_nonempty _) hd.directedOn_range, sSup_image]
  simp only [iSup_range]
  apply le_antisymm
  · refine iSup_le fun m => ?_
    rcases le_total k m with h | h
    · exact (restrict_extend_later A q x h).le
    · exact ((restrict A q k).2.monotone (extend_increasing A q x h)).trans
        (restrict_extend_same A q k _).le
  · exact le_iSup_of_le k (restrict_extend_same A q k _).ge

private theorem abstract_applyMap (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x : Limit A q) : abstract A q (applyMap A q x) = x := by
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    change (link A q 0).proj.1 ((restrict A q 0).1 (applyMap A q x)) = x.1 0
    rw [restrict_applyMap]
    exact x.2 0
  | succ n => exact restrict_applyMap A q x n

private theorem applyMap_formula (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (x y : Limit A q) :
    (applyMap A q x).1 y =
      ⨆ n, insert A q n ((coord A q (n + 1) x).1 (coord A q n y)) := by
  change (sSup (range (fun n => (extend A q n).1 (coord A q (n + 1) x)))).1 y = _
  rw [maps_sSup_apply, sSup_image]
  simp only [iSup_range]
  rfl

private theorem applyMap_abstract (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (f : Maps (Limit A q) (Limit A q)) :
    applyMap A q (abstract A q f) = f := by
  apply Subtype.ext
  funext y
  rw [applyMap_formula]
  change (⨆ n, trunc A q n (f.1 (trunc A q n y))) = f.1 y
  have hf : f.1 y = ⨆ n, f.1 (trunc A q n y) := by
    conv_lhs => rw [← trunc_sup A q y]
    change f.1 (sSup (range _)) = _
    rw [f.2.map_sSup (range_nonempty _) (trunc_increasing A q y).directed_le.directedOn_range,
      sSup_image]
    simp only [iSup_range]
  refine le_antisymm (iSup_le fun n =>
    (insert_below A q n _).trans (f.2.monotone (insert_below A q n y))) ?_
  conv_lhs => rw [hf]
  refine iSup_le fun i => ?_
  conv_lhs => rw [← trunc_sup A q (f.1 (trunc A q i y))]
  refine iSup_le fun j => le_iSup_of_le (max i j) ?_
  exact (trunc_increasing A q _ (le_max_right i j)).trans
    (((limitPair A q (max i j)).proj.2.comp (limitPair A q (max i j)).emb.2).monotone
      (f.2.monotone (trunc_increasing A q y (le_max_left i j))))

private def scottIso (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) : Limit A q ≃o Maps (Limit A q) (Limit A q) where
  toFun := applyMap A q
  invFun := abstract A q
  left_inv := abstract_applyMap A q
  right_inv := applyMap_abstract A q
  map_rel_iff' := by
    intro x y
    change applyMap A q x ≤ applyMap A q y ↔ x ≤ y
    exact ⟨fun h => by simpa only [abstract_applyMap] using abstract_mono A q h,
      fun h => applyMap_mono A q h⟩

private theorem abstract_formula (A : Type u) [CompleteLattice A]
    (q : ProjectionPair A (Maps A A)) (f : Maps (Limit A q) (Limit A q)) :
    abstract A q f = ⨆ n, insert A q (n + 1) ((restrict A q n).1 f) := by
  change abstract A q f = ⨆ n, trunc A q (n + 1) (abstract A q f)
  refine le_antisymm ?_ (iSup_le fun n => insert_below A q (n + 1) _)
  conv_lhs => rw [← trunc_sup A q (abstract A q f)]
  exact iSup_le fun n => (trunc_increasing A q _ (Nat.le_succ n)).trans
    (le_iSup (fun k => trunc A q (k + 1) (abstract A q f)) n)

/-- **Scott's `D∞` function-space isomorphism for a chosen lifted system.** Starting with a
continuous lattice `A` and any Scott-continuous projection pair `q : A ⇄ [A → A]`, its
recursively lifted tower has a continuous-lattice inverse limit in the pointwise order.
Every stage is a Scott-continuous projection of this limit. There are an order isomorphism
and a homeomorphism for the Scott topologies between the limit and its Scott-continuous
self-map space, whose forward and inverse maps are Scott's supremum formulas `F` and `G`.

D. Scott, *Continuous Lattices*, Oxford PRG-7 (1971), Proposition 3.7, Section 4,
Propositions 4.1–4.2 and Theorem 4.4 (including the formulas in its proof).
See also H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, revised edition,
North-Holland (1984). The existence result with only the level-zero projection is proved in
`MathlibExt.Order.InverseLimitDomainWanted.exists_orderIso_scottContinuous_self`. -/
public theorem exists_orderIso_scottContinuous_self_of_projectionPair
    (A : Type u) [CompleteLattice A] (hA : IsContinuousLattice A)
    (q : ProjectionPair A (Maps A A)) :
    ∃ c : CompleteLattice (Limit A q),
      c.toPartialOrder = (inferInstance : PartialOrder (Limit A q)) ∧
      letI := c
      IsContinuousLattice (Limit A q) ∧
      ∃ incl : (n : ℕ) → Maps (Level A n) (Limit A q),
        ∃ proj : (n : ℕ) → Maps (Limit A q) (Level A n),
          (∀ n x, (proj n).1 x = coord A q n x) ∧
          (∀ n a, (proj n).1 ((incl n).1 a) = a) ∧
          (∀ n x, (incl n).1 ((proj n).1 x) ≤ x) ∧
          ∃ e : Limit A q ≃o Maps (Limit A q) (Limit A q),
            ScottContinuous (fun x => e x) ∧
            ScottContinuous (fun f => e.symm f) ∧
            (∀ x y, (e x).1 y =
              ⨆ n, (incl n).1 ((coord A q (n + 1) x).1 ((proj n).1 y))) ∧
            (∀ f, e.symm f =
              ⨆ n, (incl (n + 1)).1
                ⟨(proj n).1 ∘ f.1 ∘ (incl n).1,
                  ((incl n).2.comp f.2).comp (proj n).2⟩) ∧
            ∃ h : WithScott (Limit A q) ≃ₜ WithScott (Maps (Limit A q) (Limit A q)),
              (∀ x, h (toScott x) = toScott (e x)) ∧
              (∀ f, h.symm (toScott f) = toScott (e.symm f))
    := by
  let e := scottIso A q
  have he : ScottContinuous (fun x => e x) :=
    ScottContinuous.of_map_sSup fun s _ _ => by rw [e.map_sSup, sSup_image]
  have hi : ScottContinuous (fun f => e.symm f) :=
    ScottContinuous.of_map_sSup fun s _ _ => by rw [e.symm.map_sSup, sSup_image]
  let h : WithScott (Limit A q) ≃ₜ WithScott (Maps (Limit A q) (Limit A q)) :=
    { toFun := fun x => toScott (e (ofScott x))
      invFun := fun f => toScott (e.symm (ofScott f))
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun f => e.apply_symm_apply f
      continuous_toFun :=
        (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ => trivial)).1
          he.scottContinuousOn
      continuous_invFun :=
        (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ => trivial)).1
          hi.scottContinuousOn }
  exact ⟨limitLattice A q, rfl, limit_continuous A q hA,
    fun n => (limitPair A q n).emb, fun n => (limitPair A q n).proj,
    fun _ _ => rfl, fun n => (limitPair A q n).retract,
    fun n => (limitPair A q n).approx, e, he, hi, applyMap_formula A q,
    abstract_formula A q, h, fun _ => rfl, fun _ => rfl⟩

end

end MathlibExt.Order.ScottDInfinityWanted
