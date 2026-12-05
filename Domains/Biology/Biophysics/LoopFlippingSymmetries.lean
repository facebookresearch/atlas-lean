/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Configuration symmetries of loop-flipping knot pathways

The coordinates below describe closed-up projections, not molecular dynamics. In the notation
`XY(ε,a,b)` the red loop is listed first. The crossing sign is the slope convention of the
paper, not the handedness of the resulting knot. The two possible orders of threading and
flipping give the same final projection, not necessarily the same intermediate knot.

This module proves statements about coordinates: the integer parameter action, its orbits, and
how the knot labels reported in Table 1 behave on them. A `Configuration` is not a closed knot
diagram with Reidemeister moves. For a geometric knot type, `sixteenfold_equivalence` requires
proofs that rotation of the parameters and exchange of the loops preserve that type and that
reflection gives its mirror. The diagram deformations of the SI Appendix and ambient isotopy
in three-space are not formalized here. `family_knot` instead proves the corresponding result
for the table labels, without geometric hypotheses.

Source: Erica Flapan, Adam He, Helen Wong, “Topological descriptions of protein folding”,
*Proceedings of the National Academy of Sciences of the United States of America* 116(19)
(2019), 9360–9369, §§3–4, Lemma 1, Theorem 1 and Table 1. DOI: 10.1073/pnas.1808312116.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries

/-- Which side of a loop passes in front of the blue arc. -/
inductive Side | R | L deriving DecidableEq, Repr

/-- Sign of the red–black crossing, read from the slope of the overcrossing. -/
inductive Crossing | pos | neg deriving DecidableEq, Repr

/-- One loop: the side in front and its signed number of vertical twists. -/
structure Loop where
  /-- Side passing in front of the blue arc after threading. -/
  side : Side
  /-- Number of vertical twists, signed by the slope of their overcrossings. -/
  twists : ℤ
  deriving DecidableEq, Repr

/-- A configuration `XY(ε,a,b)`, with ordered red and green loops. -/
@[ext] structure Configuration where
  /-- Positive exactly when the black arc crosses over the red arc. -/
  crossing : Crossing
  /-- The small loop, first in the notation of the paper. -/
  red : Loop
  /-- The large loop, second in the notation of the paper. -/
  green : Loop
  deriving DecidableEq, Repr

/-- Re-express a loop on the other side, preserving its twist parameter in the `R` chart. -/
def Loop.turn : Loop → Loop
  | ⟨.R, a⟩ => ⟨.L, a - 1⟩
  | ⟨.L, a⟩ => ⟨.R, a + 1⟩

@[simp] theorem Loop.turn_turn (l : Loop) : l.turn.turn = l := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [Loop.turn]

/-- Exchange the two loop coordinates, including their twists. -/
def Configuration.exchange (c : Configuration) : Configuration := ⟨c.crossing, c.green, c.red⟩

/-- The four powers of the parameter permutation `(red, green) ↦ (turn green, red)`.
This is a square of coordinate choices, not a physical rotation of the protein. -/
def Configuration.rotate (i : ZMod 4) (c : Configuration) : Configuration :=
  match i.val with
  | 0 => c
  | 1 => ⟨c.crossing, c.green.turn, c.red⟩
  | 2 => ⟨c.crossing, c.red.turn, c.green.turn⟩
  | _ => ⟨c.crossing, c.green, c.red.turn⟩

instance : SMul (DihedralGroup 4) Configuration where
  smul g c := match g with
    | .r i => c.rotate i
    | .sr i => (c.rotate i).exchange

private theorem eight (g : DihedralGroup 4) :
    g = .r 0 ∨ g = .r 1 ∨ g = .r 2 ∨ g = .r 3 ∨
    g = .sr 0 ∨ g = .sr 1 ∨ g = .sr 2 ∨ g = .sr 3 := by
  revert g
  decide

instance : MulAction (DihedralGroup 4) Configuration where
  one_smul _ := rfl
  mul_smul g h c := by
    rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases eight h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Configuration.ext <;> first | rfl | exact (Loop.turn_turn _).symm

/-- Mirror a loop by interchanging over- and undercrossings (Lemma 1). -/
def Loop.reflect : Loop → Loop
  | ⟨.R, a⟩ => ⟨.L, -a⟩
  | ⟨.L, a⟩ => ⟨.R, -a⟩

/-- Change the sign of the red–black crossing. -/
def Crossing.flip : Crossing → Crossing | .pos => .neg | .neg => .pos

/-- Reflection in the plane of the projection, not a type-preserving reparameterization. -/
def Configuration.mirror (c : Configuration) : Configuration :=
  ⟨c.crossing.flip, c.red.reflect, c.green.reflect⟩

@[simp] theorem Configuration.mirror_mirror (c : Configuration) : c.mirror.mirror = c := by
  obtain ⟨e, ⟨s, a⟩, ⟨t, b⟩⟩ := c
  cases e <;> cases s <;> cases t <;> simp [Configuration.mirror, Crossing.flip, Loop.reflect]

private theorem reflect_turn (l : Loop) : l.turn.reflect = l.reflect.turn := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [Loop.turn, Loop.reflect] <;> omega

theorem Configuration.mirror_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).mirror = g • c.mirror := by
  rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply Configuration.ext <;> first | rfl | exact reflect_turn _

/-- The additional independent mirror bit enlarges the parameter group to order sixteen. -/
abbrev Symmetry := DihedralGroup 4 × Multiplicative (ZMod 2)

instance : SMul Symmetry Configuration where
  smul g c := if g.2 = 1 then g.1 • c else (g.1 • c).mirror

private theorem two (m : Multiplicative (ZMod 2)) : m = 1 ∨ m = Multiplicative.ofAdd 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) m.toAdd

instance : MulAction Symmetry Configuration where
  one_smul _ := rfl
  mul_smul := by
    rintro ⟨g, m⟩ ⟨h, n⟩ c
    rcases two m with rfl | rfl <;> rcases two n with rfl | rfl
    · exact mul_smul g h c
    · change ((g * h) • c).mirror = g • (h • c).mirror
      rw [mul_smul, Configuration.mirror_smul g]
    · exact congrArg Configuration.mirror (mul_smul g h c)
    · change (g * h) • c = (g • (h • c).mirror).mirror
      rw [← Configuration.mirror_smul, Configuration.mirror_mirror, mul_smul]

theorem symmetry_order : Nat.card Symmetry = 16 := by
  rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem generator_relations :
    orderOf (DihedralGroup.r 1 : DihedralGroup 4) = 4 ∧
    orderOf (DihedralGroup.sr 0 : DihedralGroup 4) = 2 ∧
    (DihedralGroup.sr 0 * .r 1 * .sr 0 : DihedralGroup 4) = (.r 1 : DihedralGroup 4)⁻¹ :=
  ⟨DihedralGroup.orderOf_r_one, DihedralGroup.orderOf_sr _, by decide⟩

/-- A configuration in the notation `XY(ε,a,b)`. -/
def diagram (x y : Side) (e : Crossing) (a b : ℤ) : Configuration :=
  ⟨e, ⟨x, a⟩, ⟨y, b⟩⟩

/-- The four choices of sides for a fixed ordering of the normalized twists. -/
def charts (e : Crossing) (a b : ℤ) : Finset Configuration :=
  {diagram .R .R e a b, diagram .R .L e a (b - 1), diagram .L .R e (a - 1) b,
    diagram .L .L e (a - 1) (b - 1)}

/-- The type-preserving family in Theorem 1, with repeated entries counted only once. -/
def family (e : Crossing) (a b : ℤ) : Finset Configuration := charts e a b ∪ charts e b a

/-- Exactly the eight entries of Theorem 1 (before repetitions are removed) form one orbit. -/
theorem family_eq_orbit (e : Crossing) (a b : ℤ) :
    (family e a b : Set Configuration) =
      MulAction.orbit (DihedralGroup 4) (diagram .R .R e a b) := by
  ext c
  simp only [family, charts, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, MulAction.mem_orbit_iff]
  constructor
  · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
      first | exact ⟨.r 0, rfl⟩ | exact ⟨.r 1, rfl⟩ | exact ⟨.r 2, rfl⟩ | exact ⟨.r 3, rfl⟩
            | exact ⟨.sr 0, rfl⟩ | exact ⟨.sr 1, rfl⟩ | exact ⟨.sr 2, rfl⟩ | exact ⟨.sr 3, rfl⟩
  · rintro ⟨g, rfl⟩
    rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- The twist coordinate when the same loop is expressed in the right-side chart. -/
def Loop.rightTwists : Loop → ℤ
  | ⟨.R, a⟩ => a
  | ⟨.L, a⟩ => a + 1

@[simp] theorem Loop.rightTwists_turn (l : Loop) : l.turn.rightTwists = l.rightTwists := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [Loop.turn, Loop.rightTwists]

private theorem charts_card (e : Crossing) (a b : ℤ) : (charts e a b).card = 4 := by
  simp [charts, diagram]

theorem family_card (e : Crossing) (a b : ℤ) :
    (family e a b).card = if a = b then 4 else 8 := by
  split_ifs with h
  · subst b
    simp [family, charts_card]
  · have hdis : Disjoint (charts e a b) (charts e b a) := by
      apply Finset.disjoint_left.mpr
      intro c hc hd
      have hred (x y : ℤ) (hmem : c ∈ charts e x y) : c.red.rightTwists = x := by
        simp only [charts, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [diagram, Loop.rightTwists]
      exact h ((hred a b hc).symm.trans (hred b a hd))
    simp [family, Finset.card_union_of_disjoint hdis, charts_card]

/-- Every integer configuration belongs to the family indexed by its own right-chart twists. -/
theorem orbit_eq_family (c : Configuration) :
    MulAction.orbit (DihedralGroup 4) c =
      (family c.crossing c.red.rightTwists c.green.rightTwists : Set Configuration) := by
  rw [family_eq_orbit, MulAction.orbit_eq_iff, ← family_eq_orbit]
  obtain ⟨e, ⟨s, a⟩, ⟨t, b⟩⟩ := c
  cases s <;> cases t <;> simp [family, charts, Loop.rightTwists, diagram]

theorem orbit_card (c : Configuration) : Nat.card (MulAction.orbit (DihedralGroup 4) c) =
    if c.red.rightTwists = c.green.rightTwists then 4 else 8 := by
  rw [orbit_eq_family, Finset.coe_sort_coe, Nat.card_eq_finsetCard, family_card]

/-- Stabilizers are trivial except on the diagonal of normalized twists. -/
theorem stabilizer_card (c : Configuration) : Nat.card (MulAction.stabilizer (DihedralGroup 4) c) =
    if c.red.rightTwists = c.green.rightTwists then 2 else 1 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (DihedralGroup 4) c)
  rw [Nat.card_prod, orbit_card, DihedralGroup.nat_card] at h
  split_ifs at * <;> omega

/-- Mirrored entries cannot coincide with non-mirrored entries: the crossing sign differs. -/
theorem crossing_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).crossing = c.crossing := by
  rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mirror_ne (c : Configuration) : c.mirror ≠ c := by
  intro h
  have hc := congrArg Configuration.crossing h
  cases he : c.crossing <;> simp [Configuration.mirror, he, Crossing.flip] at hc

/-- No parameter change composed with reflection can fix a configuration. -/
theorem mirror_smul_ne (g : DihedralGroup 4) (c : Configuration) : (g • c).mirror ≠ c := by
  intro h
  have hc := congrArg Configuration.crossing h
  change (g • c).crossing.flip = c.crossing at hc
  rw [crossing_smul] at hc
  cases he : c.crossing <;> simp [he, Crossing.flip] at hc

private def stabilizerEquiv (c : Configuration) :
    MulAction.stabilizer Symmetry c ≃ MulAction.stabilizer (DihedralGroup 4) c where
  toFun x := ⟨x.val.1, by
    obtain ⟨⟨g, m⟩, h⟩ := x
    rcases two m with rfl | rfl
    · exact h
    · exact (mirror_smul_ne g c h).elim⟩
  invFun x := ⟨(x.1, 1), x.2⟩
  left_inv := by
    rintro ⟨⟨g, m⟩, h⟩
    rcases two m with rfl | rfl
    · rfl
    · exact (mirror_smul_ne g c h).elim
  right_inv _ := rfl

theorem full_orbit_card (c : Configuration) : Nat.card (MulAction.orbit Symmetry c) =
    if c.red.rightTwists = c.green.rightTwists then 8 else 16 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Symmetry c)
  rw [Nat.card_prod, symmetry_order, Nat.card_congr (stabilizerEquiv c), stabilizer_card] at h
  split_ifs at * <;> omega

private def orderedPair (a b : ℤ) : ℤ × ℤ := (min a b, max a b)

/-- A complete invariant of the type-preserving action, not a complete invariant of knots. -/
def Configuration.orbitKey (c : Configuration) : Crossing × (ℤ × ℤ) :=
  (c.crossing, min c.red.rightTwists c.green.rightTwists, max c.red.rightTwists c.green.rightTwists)

@[simp] theorem Configuration.orbitKey_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).orbitKey = c.orbitKey := by
  have key (e : Crossing) (a b : ℤ) (d : Configuration) (h : d ∈ charts e a b) :
      d.orbitKey = (e, orderedPair a b) := by
    simp only [charts, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [orbitKey, diagram, Loop.rightTwists, orderedPair]
  have hg : g • c ∈ MulAction.orbit (DihedralGroup 4) c := ⟨g, rfl⟩
  rw [orbit_eq_family] at hg
  rcases Finset.mem_union.mp hg with hg | hg
  · exact key _ _ _ _ hg
  · simpa only [orderedPair, orbitKey, min_comm, max_comm] using key _ _ _ _ hg

private theorem orderedPair_eq {a b x y : ℤ} (h : orderedPair a b = orderedPair x y) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  simp only [orderedPair, Prod.mk.injEq, min_def, max_def] at h
  split_ifs at h <;> omega

theorem mem_orbit_iff_key (c d : Configuration) : d ∈ MulAction.orbit (DihedralGroup 4) c ↔
    d.orbitKey = c.orbitKey := by
  constructor
  · rintro ⟨g, rfl⟩
    exact c.orbitKey_smul g
  · intro h
    have hsign := congrArg Prod.fst h
    have hp := orderedPair_eq (congrArg Prod.snd h)
    change d.crossing = c.crossing at hsign
    change _ = _ ∧ _ = _ ∨ _ = _ ∧ _ = _ at hp
    rw [orbit_eq_family, ← hsign]
    have hd : d ∈ MulAction.orbit (DihedralGroup 4) d := MulAction.mem_orbit_self d
    rw [orbit_eq_family] at hd
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hp
    · rwa [h₁, h₂] at hd
    · rwa [h₁, h₂, family, Finset.union_comm] at hd

/-- Choose the mirror representative with positive red–black crossing. -/
def Configuration.positive (c : Configuration) : Configuration :=
  match c.crossing with | .pos => c | .neg => c.mirror

/-- Complete invariant after adjoining reflection: forget which of the two sign sheets was used. -/
def Configuration.fullKey (c : Configuration) : ℤ × ℤ := c.positive.orbitKey.2

@[simp] theorem Configuration.positive_crossing (c : Configuration) :
    c.positive.crossing = .pos := by
  rcases c with ⟨_ | _, r, g⟩ <;> rfl

@[simp] theorem Configuration.positive_mirror (c : Configuration) :
    c.mirror.positive = c.positive := by
  rcases c with ⟨_ | _, r, g⟩
  · exact Configuration.mirror_mirror _
  · rfl

theorem Configuration.positive_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).positive = g • c.positive := by
  simp only [positive, crossing_smul]
  cases c.crossing <;> first | rfl | exact mirror_smul _ _

@[simp] theorem Configuration.fullKey_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).fullKey = c.fullKey := by simp [fullKey, positive_smul]

@[simp] theorem Configuration.fullKey_mirror (c : Configuration) :
    c.mirror.fullKey = c.fullKey := by
  simp [fullKey]

private theorem mem_positive_full (c : Configuration) :
    c.positive ∈ MulAction.orbit Symmetry c := by
  rcases c with ⟨_ | _, r, g⟩
  · exact ⟨1, rfl⟩
  · exact ⟨(1, Multiplicative.ofAdd 1), rfl⟩

theorem mem_full_orbit_iff_key (c d : Configuration) : d ∈ MulAction.orbit Symmetry c ↔
    d.fullKey = c.fullKey := by
  constructor
  · rintro ⟨⟨g, m⟩, rfl⟩
    rcases two m with rfl | rfl
    · exact c.fullKey_smul g
    · exact ((g • c).fullKey_mirror).trans (c.fullKey_smul g)
  · intro h
    have hk : d.positive.orbitKey = c.positive.orbitKey :=
      Prod.ext (d.positive_crossing.trans c.positive_crossing.symm) h
    obtain ⟨g, hg⟩ := (mem_orbit_iff_key _ _).mpr hk
    have hd : d.positive ∈ MulAction.orbit Symmetry c.positive := ⟨(g, 1), hg⟩
    rw [← MulAction.orbit_eq_iff] at hd ⊢
    exact (MulAction.orbit_eq_iff.mpr (mem_positive_full d)).symm.trans
      (hd.trans (MulAction.orbit_eq_iff.mpr (mem_positive_full c)))

/-- Table labels separate a chiral knot from its enantiomer; achiral labels have no sign. -/
inductive KnotLabel where
  | achiral (crossings index : ℕ)
  | positive (crossings index : ℕ)
  | negative (crossings index : ℕ)
  deriving DecidableEq, Repr

/-- Change enantiomer, fixing the unknot and other achiral types. -/
def KnotLabel.mirror : KnotLabel → KnotLabel
  | .achiral n i => .achiral n i
  | .positive n i => .negative n i
  | .negative n i => .positive n i

@[simp] theorem KnotLabel.mirror_mirror (k : KnotLabel) : k.mirror.mirror = k := by cases k <;> rfl

/-- Table 1 in positive-crossing coordinates. The sign on a knot label is its handedness,
not the crossing sign. The three unknot rows are the complement in the 200-state census
(§8). Keys not represented in the census have no label here. -/
def tableLabel : ℤ × ℤ → Option KnotLabel
  | (-2, -2) => some (.positive 5 1)
  | (-2, -1) | (0, 1) | (0, 2) => some (.achiral 0 1)
  | (-2, 0) => some (.positive 5 2)
  | (-2, 1) => some (.achiral 6 3)
  | (-2, 2) => some (.positive 7 6)
  | (-2, 3) => some (.negative 8 8)
  | (-1, -1) | (0, 3) => some (.negative 3 1)
  | (-1, 0) => some (.achiral 4 1)
  | (-1, 1) => some (.negative 5 2)
  | (-1, 2) => some (.negative 6 1)
  | (-1, 3) => some (.negative 7 2)
  | (0, 0) => some (.positive 3 1)
  | (1, 1) => some (.negative 5 1)
  | (1, 2) => some (.negative 6 2)
  | (1, 3) => some (.negative 7 5)
  | (2, 2) => some (.positive 7 7)
  | (2, 3) => some (.negative 8 14)
  | (3, 3) => some (.negative 9 23)
  | _ => none

/-- The tabulated knot for every family meeting the census. This is an interpretation of the
published knot identifications, not an ambient-isotopy classifier for general knots. -/
def Configuration.knot (c : Configuration) : Option KnotLabel :=
  match c.crossing with
  | .pos => tableLabel c.fullKey
  | .neg => (tableLabel c.fullKey).map KnotLabel.mirror

@[simp] theorem Configuration.knot_smul (g : DihedralGroup 4) (c : Configuration) :
    (g • c).knot = c.knot := by simp [knot, crossing_smul]

@[simp] theorem Configuration.knot_mirror (c : Configuration) :
    c.mirror.knot = c.knot.map KnotLabel.mirror := by
  simp only [knot, fullKey_mirror]
  change (match c.crossing.flip with | .pos => _ | .neg => _) = _
  cases c.crossing <;> cases tableLabel c.fullKey <;> simp [Crossing.flip]

/-- Step 3a flips first; step 3b threads first. These are different pathways, even when their
final diagram is the same. No symmetry here asserts equality of intermediate knots. -/
inductive StepOrder | flipFirst | threadFirst deriving DecidableEq, Repr

/-- The two possible orders are retained as labels on the endpoint configurations. -/
abbrev Pathway := Configuration × StepOrder

instance : MulAction Symmetry Pathway where
  smul g p := (g • p.1, p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := Prod.ext (mul_smul ..) rfl

/-- The paper restricts both signed twist counts to the integer interval `[-2, 2]` in its census,
not in Lemma 1 or Theorem 1. -/
def Configuration.InCensus (c : Configuration) : Prop :=
  -2 ≤ c.red.twists ∧ c.red.twists ≤ 2 ∧ -2 ≤ c.green.twists ∧ c.green.twists ≤ 2

instance (c : Configuration) : Decidable c.InCensus := by
  unfold Configuration.InCensus
  infer_instance

@[simp] theorem Configuration.mirror_inCensus (c : Configuration) :
    c.mirror.InCensus ↔ c.InCensus := by
  obtain ⟨e, ⟨s, a⟩, ⟨t, b⟩⟩ := c
  cases s <;> cases t <;> simp only [InCensus, mirror, Loop.reflect] <;> omega

@[simp] theorem Configuration.exchange_inCensus (c : Configuration) :
    c.exchange.InCensus ↔ c.InCensus := by unfold InCensus exchange; tauto

/-- One necessary and sufficient bound for each loop after a side change. -/
theorem turn_in_bounds (l : Loop) : (-2 ≤ l.turn.twists ∧ l.turn.twists ≤ 2) ↔
    (match l.side with | .R => -1 ≤ l.twists ∧ l.twists ≤ 3
                       | .L => -3 ≤ l.twists ∧ l.twists ≤ 1) := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp only [Loop.turn] <;> omega

/-- Explicit bounded list without symmetry reductions: the figures use both signs even when both
loops have no twists. -/
def census : List Configuration := do
  let x ← [Side.R, Side.L]
  let y ← [Side.R, Side.L]
  let e ← [Crossing.pos, Crossing.neg]
  let a ← [(-2 : ℤ), -1, 0, 1, 2]
  let b ← [(-2 : ℤ), -1, 0, 1, 2]
  pure (diagram x y e a b)

theorem mem_census_iff (c : Configuration) : c ∈ census ↔ c.InCensus := by
  obtain ⟨e, ⟨s, a⟩, ⟨t, b⟩⟩ := c
  simp only [census, List.bind_eq_flatMap, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.pure_def, diagram, Configuration.mk.injEq, Loop.mk.injEq,
    Configuration.InCensus]
  cases s <;> cases t <;> cases e <;> simp <;> omega

/-- The quarter turn and loop exchange generate every type-preserving transformation. -/
theorem generator_normal_form (g : DihedralGroup 4) : ∃ i : Fin 4,
    g = (.r 1 : DihedralGroup 4) ^ i.val ∨ g = .sr 0 * (.r 1 : DihedralGroup 4) ^ i.val := by
  revert g
  decide

instance : FaithfulSMul Symmetry Configuration where
  eq_of_smul_eq_smul := by
    rintro ⟨g, m⟩ ⟨h, n⟩ heq
    have uniqueImage : ∀ (g h : DihedralGroup 4) (m n : ZMod 2),
        (g, Multiplicative.ofAdd m) • diagram .R .R .pos 0 1 =
        (h, Multiplicative.ofAdd n) • diagram .R .R .pos 0 1 → g = h ∧ m = n := by decide
    obtain ⟨hg, hm⟩ := uniqueImage g h m.toAdd n.toAdd (heq _)
    exact Prod.ext hg hm

private theorem turn_ne (l : Loop) : l.turn ≠ l := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [Loop.turn]

/-- Apart from the identity, only plain loop exchange and exchange with both sides turned have
fixed points. The two conditions cannot both hold. -/
theorem smul_eq_self_iff (g : DihedralGroup 4) (c : Configuration) : g • c = c ↔
    g = 1 ∨ (g = .sr 0 ∧ c.red = c.green) ∨ (g = .sr 2 ∧ c.red.turn = c.green) := by
  have ht (l k : Loop) : k.turn = l ↔ l.turn = k := by
    constructor <;> rintro rfl <;> simp
  rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Configuration.ext_iff, true_and, false_or,
      or_false, false_and, or_self]
  · exact iff_true_intro ⟨rfl, rfl, rfl⟩
  · change (c.crossing = c.crossing ∧ c.green.turn = c.red ∧ c.red = c.green) ↔ False
    grind [turn_ne]
  · change (c.crossing = c.crossing ∧ c.red.turn = c.red ∧ c.green.turn = c.green) ↔ False
    grind [turn_ne]
  · change (c.crossing = c.crossing ∧ c.green = c.red ∧ c.red.turn = c.green) ↔ False
    grind [turn_ne]
  · change (c.crossing = c.crossing ∧ c.green = c.red ∧ c.red = c.green) ↔ c.red = c.green
    grind
  · change (c.crossing = c.crossing ∧ c.red = c.red ∧ c.green.turn = c.green) ↔ False
    grind [turn_ne]
  · change (c.crossing = c.crossing ∧ c.green.turn = c.red ∧ c.red.turn = c.green) ↔
      c.red.turn = c.green
    grind
  · change (c.crossing = c.crossing ∧ c.red.turn = c.red ∧ c.green = c.green) ↔ False
    grind [turn_ne]

/-- A coordinate symmetry preserves the *bounded* model globally exactly when it uses no
side change. The mirror bit is unrestricted. At the boundary, a turn can create three twists. -/
theorem preserves_census_iff (g : Symmetry) :
    (∀ c : Configuration, c.InCensus → (g • c).InCensus) ↔
    g.1 = 1 ∨ g.1 = .sr 0 := by
  obtain ⟨g, m⟩ := g
  have hm (c : Configuration) : ((g, m) • c).InCensus ↔ (g • c).InCensus := by
    rcases two m with rfl | rfl
    · rfl
    · exact Configuration.mirror_inCensus _
  simp only [hm]
  constructor
  · intro h
    have hb := h (diagram .R .R .pos (-2) (-2)) (by decide)
    rcases eight g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | exact ((by decide : ¬ _) hb).elim
  · rintro (rfl | rfl) c hc
    · exact hc
    · exact c.exchange_inCensus.mpr hc

/-- Lifting the coordinate action does not identify the two orders of step 3. -/
theorem pathway_equivalence (p q : Pathway) : q ∈ MulAction.orbit Symmetry p ↔
    q.1.fullKey = p.1.fullKey ∧ q.2 = p.2 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(mem_full_orbit_iff_key _ _).mp ⟨g, rfl⟩, rfl⟩
  · rintro ⟨hk, ho⟩
    obtain ⟨g, hg⟩ := (mem_full_orbit_iff_key _ _).mpr hk
    exact ⟨g, Prod.ext hg ho.symm⟩

/-- Number of actual configurations (rather than the number of rows in the enumeration). -/
theorem census_card : census.toFinset.card = 200 := by decide +kernel

/-- Numbers of unrestricted parameter orbits *meeting* the census: with and without reflection.
These are not counts of knot types. -/
theorem census_orbit_counts : (census.map Configuration.fullKey).toFinset.card = 21 ∧
    (census.map Configuration.orbitKey).toFinset.card = 42 := by decide +kernel

/-- Coordinate implication underlying Theorem 1 for arbitrary integer twists. For a knot type
of closed diagrams, `rotate_ok` and `exchange_ok` are the two geometric invariance hypotheses;
`mirror_ok` is compatibility with topological reflection. This theorem propagates those
hypotheses through the generated action; it does not prove them by Reidemeister moves or
ambient isotopy. The eight entries may repeat. If the type is achiral, its mirror is itself. -/
theorem sixteenfold_equivalence {K : Type*} (typeOf : Configuration → K) (mirrorType : K → K)
    (rotate_ok : ∀ c, typeOf ((DihedralGroup.r 1 : DihedralGroup 4) • c) = typeOf c)
    (exchange_ok : ∀ c, typeOf ((DihedralGroup.sr 0 : DihedralGroup 4) • c) = typeOf c)
    (mirror_ok : ∀ c : Configuration, typeOf c.mirror = mirrorType (typeOf c))
    {e : Crossing} {a b : ℤ} {x y : Configuration} (hx : x ∈ family e a b)
    (hy : y ∈ family e a b) : typeOf y = typeOf x ∧ typeOf y.mirror = mirrorType (typeOf x) := by
  have pow_ok (n : ℕ) (c : Configuration) :
      typeOf ((DihedralGroup.r 1 : DihedralGroup 4) ^ n • c) = typeOf c := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, rotate_ok, ih]
  have all_ok (g : DihedralGroup 4) (c : Configuration) : typeOf (g • c) = typeOf c := by
    obtain ⟨i, rfl | rfl⟩ := generator_normal_form g
    · exact pow_ok _ _
    · rw [mul_smul, exchange_ok, pow_ok]
  have same (z : Configuration) (hz : z ∈ family e a b) :
      typeOf z = typeOf (diagram .R .R e a b) := by
    change z ∈ (family e a b : Set Configuration) at hz
    rw [family_eq_orbit] at hz
    obtain ⟨g, rfl⟩ := hz
    exact all_ok g _
  have h := (same y hy).trans (same x hx).symm
  exact ⟨h, (mirror_ok y).trans (congrArg mirrorType h)⟩

/-- All entries of the census have a table identification (including the unknot). -/
theorem census_typed (c : Configuration) (h : c.InCensus) : c.knot.isSome := by
  have allTyped : ∀ d ∈ census, d.knot.isSome := by decide +kernel
  exact allTyped c ((mem_census_iff c).mpr h)

/-- Orbit under the symmetries which globally preserve the two-twist bound: independent
exchange and mirror involutions. Unlike a full family clipped to the census, this is an orbit
of a group acting inside the census. -/
def Configuration.boundedOrbit (c : Configuration) : Finset Configuration :=
  {c, c.exchange, c.mirror, c.exchange.mirror}

theorem mem_boundedOrbit_iff (c d : Configuration) : d ∈ c.boundedOrbit ↔
    ∃ g : Symmetry, (∀ z : Configuration, z.InCensus → (g • z).InCensus) ∧ g • c = d := by
  simp only [Configuration.boundedOrbit, Finset.mem_insert, Finset.mem_singleton,
    preserves_census_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(1, 1), Or.inl rfl, rfl⟩
    · exact ⟨(.sr 0, 1), Or.inr rfl, rfl⟩
    · exact ⟨(1, Multiplicative.ofAdd 1), Or.inl rfl, rfl⟩
    · exact ⟨(.sr 0, Multiplicative.ofAdd 1), Or.inr rfl, rfl⟩
  · rintro ⟨⟨g, m⟩, hg, rfl⟩
    change g = 1 ∨ g = .sr 0 at hg
    rcases hg with rfl | rfl <;> rcases two m with rfl | rfl <;> tauto

/-- The bound-preserving subgroup has 55 orbits on the census, ten of size two and the rest
of size four. -/
theorem bounded_orbit_counts :
    let orbits := (census.map Configuration.boundedOrbit).toFinset
    orbits.card = 55 ∧ (orbits.filter (·.card = 2)).card = 10 ∧
      (orbits.filter (·.card = 4)).card = 45 := by decide +kernel

/-- The full orbit in Theorem 1 consists of exactly the listed family and its pointwise mirrors. -/
theorem full_family_eq_orbit (e : Crossing) (a b : ℤ) :
    ((family e a b ∪ (family e a b).image Configuration.mirror : Finset Configuration) :
      Set Configuration) = MulAction.orbit Symmetry (diagram .R .R e a b) := by
  ext c
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, MulAction.mem_orbit_iff]
  have mem (z : Configuration) : z ∈ family e a b ↔
      ∃ g : DihedralGroup 4, g • diagram .R .R e a b = z := by
    change z ∈ (family e a b : Set Configuration) ↔ _
    rw [family_eq_orbit, MulAction.mem_orbit_iff]
  constructor
  · rintro (hc | ⟨z, hz, rfl⟩)
    · obtain ⟨g, rfl⟩ := (mem _).mp hc
      exact ⟨(g, 1), rfl⟩
    · obtain ⟨g, rfl⟩ := (mem _).mp hz
      exact ⟨(g, Multiplicative.ofAdd 1), rfl⟩
  · rintro ⟨⟨g, m⟩, rfl⟩
    rcases two m with rfl | rfl
    · exact Or.inl ((mem _).mpr ⟨g, rfl⟩)
    · exact Or.inr ⟨_, (mem _).mpr ⟨g, rfl⟩, rfl⟩

/-- For any integer family `family e a b`, if `x ∈ family e a b` has tabulated lookup
`x.knot = some k`, then every `y ∈ family e a b` satisfies `y.knot = some k` and
`y.mirror.knot = some k.mirror`. Here `Configuration.knot` looks up Table 1 by orbit key, so these
labels come from Table 1 by construction and are extrapolated outside the census rather than proved
by ambient isotopy. -/
theorem family_knot {e : Crossing} {a b : ℤ} {x y : Configuration} {k : KnotLabel}
    (hx : x ∈ family e a b) (hy : y ∈ family e a b) (hk : x.knot = some k) :
    y.knot = some k ∧ y.mirror.knot = some k.mirror := by
  obtain ⟨h, hm⟩ := sixteenfold_equivalence Configuration.knot (Option.map KnotLabel.mirror)
    (Configuration.knot_smul _) (Configuration.knot_smul _) Configuration.knot_mirror hx hy
  exact ⟨h.trans hk, hm.trans (congrArg (Option.map KnotLabel.mirror) hk)⟩

/-- Independent exchange and mirror bits, now acting on the bounded census itself. -/
abbrev CensusSymmetry := Multiplicative (ZMod 2 × ZMod 2)

/-- The Klein four-group embedded in the full parameter group. -/
def censusSymmetryHom : CensusSymmetry →* Symmetry where
  toFun k := (if k.toAdd.1 = 0 then 1 else .sr 0, Multiplicative.ofAdd k.toAdd.2)
  map_one' := rfl
  map_mul' := by
    change ∀ x y : ZMod 2 × ZMod 2, _
    decide

theorem censusSymmetryHom_injective : Function.Injective censusSymmetryHom := by
  intro x y
  exact (by decide : ∀ a b : ZMod 2 × ZMod 2,
    censusSymmetryHom (.ofAdd a) = censusSymmetryHom (.ofAdd b) → a = b) x.toAdd y.toAdd

/-- No other elements of the parameter group preserve census validity on every state. -/
theorem censusSymmetryHom_range (g : Symmetry) : g ∈ Set.range censusSymmetryHom ↔
    ∀ c : Configuration, c.InCensus → (g • c).InCensus := by
  rw [preserves_census_iff]
  constructor
  · rintro ⟨k, rfl⟩
    change (if k.toAdd.1 = 0 then 1 else DihedralGroup.sr 0) = (1 : DihedralGroup 4) ∨
      (if k.toAdd.1 = 0 then 1 else DihedralGroup.sr 0) = DihedralGroup.sr 0
    split <;> simp
  · obtain ⟨g, m⟩ := g
    rintro (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (0, m.toAdd), rfl⟩
    · exact ⟨Multiplicative.ofAdd (1, m.toAdd), rfl⟩

instance : MulAction CensusSymmetry {c : Configuration // c.InCensus} where
  smul k c := ⟨censusSymmetryHom k • c.1, (censusSymmetryHom_range _).mp ⟨k, rfl⟩ _ c.2⟩
  one_smul c := Subtype.ext (show censusSymmetryHom 1 • c.1 = c.1 by rw [map_one, one_smul])
  mul_smul k l c := Subtype.ext (show censusSymmetryHom (k * l) • c.1 =
      censusSymmetryHom k • censusSymmetryHom l • c.1 by rw [map_mul, mul_smul])

end Domains.Biology.Biophysics.LoopFlippingSymmetries
