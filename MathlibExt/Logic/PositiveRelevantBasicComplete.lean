/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.PositiveRelevant
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.PrimeSeparator


/-!
# Completeness for the basic positive relevant logic

A canonical frame of prime theories establishes completeness for B⁺ without additional
relational laws. Source: S. B. Knudstorp, *Undecidability in relevant logic*,
[§2.2](https://arxiv.org/abs/2605.29880v2).
-/

namespace MathlibExt.Logic.PositiveRelevant

local infixr:55 " ⟶ " => Formula.imp
local infixr:62 " ⋏ " => Formula.conj
local infixr:60 " ⋎ " => Formula.disj

private theorem identity (a : Formula) : BasicDerives (a ⟶ a) :=
  .ax .id trivial a a a

private theorem projection₁ (a b : Formula) : BasicDerives ((a ⋏ b) ⟶ a) :=
  .ax .proj₁ trivial a b a

private theorem projection₂ (a b : Formula) : BasicDerives ((a ⋏ b) ⟶ b) :=
  .ax .proj₂ trivial a b a

private theorem injection₁ (a b : Formula) : BasicDerives (a ⟶ (a ⋎ b)) :=
  .ax .inj₁ trivial a b a

private theorem injection₂ (a b : Formula) : BasicDerives (b ⟶ (a ⋎ b)) :=
  .ax .inj₂ trivial a b a

private theorem meet_intro {a b c : Formula} (h : BasicDerives (a ⟶ b))
    (k : BasicDerives (a ⟶ c)) : BasicDerives (a ⟶ (b ⋏ c)) :=
  .mp (.adj h k) (.ax .meet trivial a b c)

private theorem join_elim {a b c : Formula} (h : BasicDerives (a ⟶ c))
    (k : BasicDerives (b ⟶ c)) : BasicDerives ((a ⋎ b) ⟶ c) :=
  .mp (.adj h k) (.ax .join trivial a b c)

private theorem meet_mono {a b c d : Formula} (h : BasicDerives (a ⟶ c))
    (k : BasicDerives (b ⟶ d)) : BasicDerives ((a ⋏ b) ⟶ (c ⋏ d)) :=
  meet_intro (.syll (projection₁ a b) h) (.syll (projection₂ a b) k)

private theorem join_mono {a b c d : Formula} (h : BasicDerives (a ⟶ c))
    (k : BasicDerives (b ⟶ d)) : BasicDerives ((a ⋎ b) ⟶ (c ⋎ d)) :=
  join_elim (.syll h (injection₁ c d)) (.syll k (injection₂ c d))

private theorem arrow_mono {a b c d : Formula} (h : BasicDerives (c ⟶ a))
    (k : BasicDerives (b ⟶ d)) : BasicDerives ((a ⟶ b) ⟶ (c ⟶ d)) :=
  .syll (.suffix b h) (.prefixing c k)

private instance formulaPreorder : Preorder Formula where
  le a b := BasicDerives (a ⟶ b)
  le_refl := identity
  le_trans _ _ _ := BasicDerives.syll

private abbrev Algebra := Antisymmetrization Formula (· ≤ ·)

private def q (a : Formula) : Algebra := toAntisymmetrization (· ≤ ·) a

private noncomputable def rep (a : Algebra) : Formula := ofAntisymmetrization (· ≤ ·) a

private theorem q_rep (a : Algebra) : q (rep a) = a :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) a

private theorem q_le {a b : Formula} : q a ≤ q b ↔ BasicDerives (a ⟶ b) :=
  toAntisymmetrization_le_toAntisymmetrization_iff

private theorem rep_q (a : Formula) :
    BasicDerives (rep (q a) ⟶ a) ∧ BasicDerives (a ⟶ rep (q a)) := by
  have h := q_rep (q a)
  exact ⟨q_le.1 (le_of_eq h), q_le.1 (le_of_eq h.symm)⟩

private noncomputable instance algebraInf : Min Algebra := ⟨fun a b => q (rep a ⋏ rep b)⟩
private noncomputable instance algebraSup : Max Algebra := ⟨fun a b => q (rep a ⋎ rep b)⟩

private theorem q_meet (a b : Formula) : q (a ⋏ b) = q a ⊓ q b := by
  apply le_antisymm
  · exact q_le.2 (meet_mono (rep_q a).2 (rep_q b).2)
  · exact q_le.2 (meet_mono (rep_q a).1 (rep_q b).1)

private theorem q_join (a b : Formula) : q (a ⋎ b) = q a ⊔ q b := by
  apply le_antisymm
  · exact q_le.2 (join_mono (rep_q a).2 (rep_q b).2)
  · exact q_le.2 (join_mono (rep_q a).1 (rep_q b).1)

private theorem rep_le {a b : Algebra} (h : a ≤ b) : BasicDerives (rep a ⟶ rep b) :=
  q_le.1 (by simpa only [q_rep] using h)

private noncomputable instance algebraLattice : Lattice Algebra where
  inf a b := q (rep a ⋏ rep b)
  sup a b := q (rep a ⋎ rep b)
  inf_le_left a b := by
    change q (rep a ⋏ rep b) ≤ a
    exact (q_le.2 (projection₁ _ _)).trans (le_of_eq (q_rep a))
  inf_le_right a b := by
    change q (rep a ⋏ rep b) ≤ b
    exact (q_le.2 (projection₂ _ _)).trans (le_of_eq (q_rep b))
  le_inf a b c h k := by
    change a ≤ q (rep b ⋏ rep c)
    exact (le_of_eq (q_rep a).symm).trans (q_le.2 (meet_intro (rep_le h) (rep_le k)))
  le_sup_left a b := by
    change a ≤ q (rep a ⋎ rep b)
    exact (le_of_eq (q_rep a).symm).trans (q_le.2 (injection₁ _ _))
  le_sup_right a b := by
    change b ≤ q (rep a ⋎ rep b)
    exact (le_of_eq (q_rep b).symm).trans (q_le.2 (injection₂ _ _))
  sup_le a b c h k := by
    change q (rep a ⋎ rep b) ≤ c
    exact (q_le.2 (join_elim (rep_le h) (rep_le k))).trans (le_of_eq (q_rep c))

private noncomputable instance algebraDistribLattice : DistribLattice Algebra :=
  .ofInfSupLe fun a b c => by
    induction a using Antisymmetrization.induction_on with | _ a =>
    induction b using Antisymmetrization.induction_on with | _ b =>
    induction c using Antisymmetrization.induction_on with | _ c =>
    change q a ⊓ (q b ⊔ q c) ≤ (q a ⊓ q b) ⊔ (q a ⊓ q c)
    rw [← q_join, ← q_meet, ← q_meet, ← q_meet, ← q_join]
    exact q_le.2 (.ax .distrib trivial a b c)

private structure Theory where
  carrier : Set Algebra
  up : ∀ {a b}, a ≤ b → a ∈ carrier → b ∈ carrier
  meet : ∀ {a b}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  prime : ∀ {a b}, a ⊔ b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

private def Theory.has (x : Theory) (a : Formula) : Prop := q a ∈ x.carrier

private theorem Theory.mono (x : Theory) {a b : Formula} (h : BasicDerives (a ⟶ b)) :
    x.has a → x.has b := x.up (q_le.2 h)

private theorem Theory.conj (x : Theory) (a b : Formula) :
    x.has (a ⋏ b) ↔ x.has a ∧ x.has b := by
  change q (a ⋏ b) ∈ x.carrier ↔ q a ∈ x.carrier ∧ q b ∈ x.carrier
  rw [q_meet]
  exact ⟨fun h => ⟨x.up inf_le_left h, x.up inf_le_right h⟩, fun h => x.meet h.1 h.2⟩

private theorem Theory.disj (x : Theory) (a b : Formula) :
    x.has (a ⋎ b) ↔ x.has a ∨ x.has b := by
  change q (a ⋎ b) ∈ x.carrier ↔ q a ∈ x.carrier ∨ q b ∈ x.carrier
  rw [q_join]
  exact ⟨x.prime, fun h => h.elim (x.up le_sup_left) (x.up le_sup_right)⟩

private theorem separate (G I : Set Algebra)
    (up : ∀ {a b}, a ≤ b → a ∈ G → b ∈ G)
    (meet : ∀ {a b}, a ∈ G → b ∈ G → a ⊓ b ∈ G)
    (down : ∀ {a b}, a ≤ b → b ∈ I → a ∈ I)
    (join : ∀ {a b}, a ∈ I → b ∈ I → a ⊔ b ∈ I)
    (disjoint : Disjoint G I) :
    ∃ x : Theory, G ⊆ x.carrier ∧ Disjoint x.carrier I := by
  classical
  by_cases hG : G.Nonempty
  · by_cases hI : I.Nonempty
    · let F := (Order.IsPFilter.of_def hG
        (fun a ha b hb => ⟨a ⊓ b, meet ha hb, inf_le_left, inf_le_right⟩) up).toPFilter
      let J := (Order.IsIdeal.mk (fun _ _ h => down h) hI
        (fun a ha b hb => ⟨a ⊔ b, join ha hb, le_sup_left, le_sup_right⟩)).toIdeal
      obtain ⟨K, hK, hJK, hFK⟩ :=
        DistribLattice.prime_ideal_of_disjoint_filter_ideal (F := F) (I := J) disjoint
      let P := hK.toPrimePair
      let x : Theory :=
        { carrier := P.F
          up := Order.PFilter.mem_of_le
          meet := Order.PFilter.inf_mem
          prime := by
            intro a b h
            change a ⊔ b ∉ K at h
            change a ∉ K ∨ b ∉ K
            exact not_and_or.mp (fun hab => h (Order.Ideal.sup_mem hab.1 hab.2)) }
      refine ⟨x, ?_, ?_⟩
      · exact fun a ha => Set.disjoint_left.1 hFK ha
      · exact Set.disjoint_left.2 (fun a ha hi => ha (hJK hi))
    · refine ⟨⟨Set.univ, fun _ _ => trivial, fun _ _ => trivial,
        fun _ => Or.inl trivial⟩, fun _ _ => trivial, ?_⟩
      exact Set.disjoint_left.2 (fun a _ hi => hI ⟨a, hi⟩)
  · refine ⟨⟨∅, fun _ h => h.elim, fun h _ => h.elim, fun h => h.elim⟩, ?_, ?_⟩
    · exact fun a ha => (hG ⟨a, ha⟩).elim
    · exact disjoint_bot_left

private def theorems : Set Algebra := {u | ∃ a, BasicDerives a ∧ q a = u}

private theorem theorem_q (a : Formula) : q a ∈ theorems ↔ BasicDerives a := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact .mp hb (q_le.1 (le_of_eq h))
  · exact fun h => ⟨a, h, rfl⟩

private theorem theorems_up {a b : Algebra} (h : a ≤ b) (ha : a ∈ theorems) :
    b ∈ theorems := by
  obtain ⟨c, hc, rfl⟩ := ha
  refine ⟨rep b, .mp hc (q_le.1 ?_), q_rep b⟩
  simpa only [q_rep] using h

private theorem theorems_meet {a b : Algebra} (ha : a ∈ theorems) (hb : b ∈ theorems) :
    a ⊓ b ∈ theorems := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  exact ⟨c ⋏ d, .adj hc hd, q_meet c d⟩

private def relation (x y z : Theory) : Prop :=
  ∀ a b, x.has (a ⟶ b) → y.has a → z.has b

private def normal (x : Theory) : Prop := theorems ⊆ x.carrier

private def bad (x : Theory) : Set Algebra :=
  {u | ∃ a b, x.has a ∧ ¬x.has b ∧ u ≤ q (a ⟶ b)}

private theorem bad_down (x : Theory) {u v : Algebra} (h : u ≤ v) (hv : v ∈ bad x) :
    u ∈ bad x := by
  obtain ⟨a, b, ha, hb, hv⟩ := hv
  exact ⟨a, b, ha, hb, h.trans hv⟩

private theorem bad_join (x : Theory) {u v : Algebra} (hu : u ∈ bad x) (hv : v ∈ bad x) :
    u ⊔ v ∈ bad x := by
  obtain ⟨a, b, ha, hb, hu⟩ := hu
  obtain ⟨c, d, hc, hd, hv⟩ := hv
  refine ⟨a ⋏ c, b ⋎ d, (x.conj _ _).2 ⟨ha, hc⟩,
    fun h => ((x.disj _ _).1 h).elim hb hd, sup_le ?_ ?_⟩
  · exact hu.trans (q_le.2 (arrow_mono (projection₁ _ _) (injection₁ _ _)))
  · exact hv.trans (q_le.2 (arrow_mono (projection₂ _ _) (injection₂ _ _)))

private theorem normal_refl (x : Theory) : ∃ n, normal n ∧ relation n x x := by
  have hd : Disjoint theorems (bad x) := by
    apply Set.disjoint_left.2
    rintro u ⟨c, hc, rfl⟩ ⟨a, b, ha, hb, h⟩
    exact hb (x.mono (.mp hc (q_le.1 h)) ha)
  obtain ⟨n, hn, hnb⟩ := separate theorems (bad x) theorems_up theorems_meet
    (bad_down x) (bad_join x) hd
  refine ⟨n, hn, ?_⟩
  intro a b hab ha
  by_contra hb
  exact Set.disjoint_left.1 hnb hab ⟨a, b, ha, hb, le_rfl⟩

private def canonicalData : FrameData Theory where
  rel := relation
  normal := {x | normal x}

private theorem below_iff (x y : Theory) : canonicalData.below x y ↔ x.carrier ⊆ y.carrier := by
  constructor
  · rintro ⟨n, hn, hr⟩ u hu
    rw [← q_rep u] at hu ⊢
    exact hr _ _ (hn ((theorem_q _).2 (identity _))) hu
  · intro h
    obtain ⟨n, hn, hr⟩ := normal_refl x
    exact ⟨n, hn, fun a b hab ha => h (hr a b hab ha)⟩

private def canonicalFrame : Frame Theory where
  toFrameData := canonicalData
  refl x := (below_iff x x).2 (fun _ h => h)
  trans h k := (below_iff _ _).2 (fun u hu => (below_iff _ _).1 k ((below_iff _ _).1 h hu))
  normal_up hn h := fun u hu => (below_iff _ _).1 h (hn hu)
  weaken hr hx hy hz := by
    intro a b hab ha
    exact (below_iff _ _).1 hz
      (hr a b ((below_iff _ _).1 hx hab) ((below_iff _ _).1 hy ha))

private def antecedents (x : Theory) (b : Formula) : Set Algebra :=
  {u | ∃ a, x.has (a ⟶ b) ∧ u ≤ q a}

private theorem antecedents_q (x : Theory) (a b : Formula) :
    q a ∈ antecedents x b ↔ x.has (a ⟶ b) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact x.mono (arrow_mono (q_le.1 h) (identity b)) hc
  · exact fun h => ⟨a, h, le_rfl⟩

private theorem antecedents_down (x : Theory) (b : Formula) {u v : Algebra}
    (h : u ≤ v) (hv : v ∈ antecedents x b) : u ∈ antecedents x b := by
  obtain ⟨a, ha, hv⟩ := hv
  exact ⟨a, ha, h.trans hv⟩

private theorem antecedents_join (x : Theory) (b : Formula) {u v : Algebra}
    (hu : u ∈ antecedents x b) (hv : v ∈ antecedents x b) : u ⊔ v ∈ antecedents x b := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨a ⋎ c, x.mono (.ax .join trivial a c b) ((x.conj _ _).2 ⟨ha, hc⟩), ?_⟩
  rw [q_join]
  exact sup_le_sup hu hv

private def product (x y : Theory) : Set Algebra :=
  {u | ∃ a b, y.has a ∧ x.has (a ⟶ b) ∧ q b ≤ u}

private theorem product_up (x y : Theory) {u v : Algebra} (h : u ≤ v)
    (hu : u ∈ product x y) : v ∈ product x y := by
  obtain ⟨a, b, ha, hab, hu⟩ := hu
  exact ⟨a, b, ha, hab, hu.trans h⟩

private theorem product_meet (x y : Theory) {u v : Algebra} (hu : u ∈ product x y)
    (hv : v ∈ product x y) : u ⊓ v ∈ product x y := by
  obtain ⟨a, b, ha, hab, hu⟩ := hu
  obtain ⟨c, d, hc, hcd, hv⟩ := hv
  have h₁ := x.mono (arrow_mono (projection₁ a c) (identity b)) hab
  have h₂ := x.mono (arrow_mono (projection₂ a c) (identity d)) hcd
  refine ⟨a ⋏ c, b ⋏ d, (y.conj _ _).2 ⟨ha, hc⟩,
    x.mono (.ax .meet trivial (a ⋏ c) b d) ((x.conj _ _).2 ⟨h₁, h₂⟩), ?_⟩
  rw [q_meet]
  exact inf_le_inf hu hv

private theorem implication_witness (x : Theory) (a b : Formula) (h : ¬x.has (a ⟶ b)) :
    ∃ y z, relation x y z ∧ y.has a ∧ ¬z.has b := by
  have hd : Disjoint (Order.PFilter.principal (q a) : Set Algebra) (antecedents x b) := by
    apply Set.disjoint_left.2
    intro u hu hi
    exact h ((antecedents_q x a b).1 (antecedents_down x b hu hi))
  obtain ⟨y, hy, hyI⟩ := separate (Order.PFilter.principal (q a) : Set Algebra) (antecedents x b)
    Order.PFilter.mem_of_le Order.PFilter.inf_mem
    (antecedents_down x b) (antecedents_join x b) hd
  have hya : y.has a := hy (Order.PFilter.mem_principal.2 le_rfl)
  have hp : Disjoint (product x y) (Order.Ideal.principal (q b) : Set Algebra) := by
    apply Set.disjoint_left.2
    rintro u ⟨c, d, hc, hcd, hdu⟩ hub
    have hcb := x.mono (arrow_mono (identity c) (q_le.1 (hdu.trans hub))) hcd
    exact Set.disjoint_left.1 hyI hc ((antecedents_q x c b).2 hcb)
  obtain ⟨z, hz, hzI⟩ := separate (product x y) (Order.Ideal.principal (q b) : Set Algebra)
    (product_up x y) (product_meet x y) (fun h hu => (Order.Ideal.principal (q b)).lower h hu)
    Order.Ideal.sup_mem hp
  exact ⟨y, z, fun c d hcd hc => hz ⟨c, d, hc, hcd, le_rfl⟩,
    hya, fun hb => Set.disjoint_left.1 hzI hb (Order.Ideal.mem_principal.2 le_rfl)⟩

private def canonicalValuation : canonicalFrame.Valuation where
  atAtom i := {x | x.has (.atom i)}
  up i := by
    intro x y hx hxy
    exact (below_iff _ _).1 hxy hx

private theorem truth (a : Formula) (x : Theory) :
    canonicalFrame.Sat canonicalValuation a x ↔ x.has a := by
  induction a generalizing x with
  | atom i => rfl
  | conj a b ha hb =>
    change (canonicalFrame.Sat canonicalValuation a x ∧
      canonicalFrame.Sat canonicalValuation b x) ↔ x.has (a ⋏ b)
    rw [ha, hb, x.conj]
  | disj a b ha hb =>
    change (canonicalFrame.Sat canonicalValuation a x ∨
      canonicalFrame.Sat canonicalValuation b x) ↔ x.has (a ⋎ b)
    rw [ha, hb, x.disj]
  | imp a b ha hb =>
    constructor
    · intro hs
      by_contra hn
      obtain ⟨y, z, hr, hy, hz⟩ := implication_witness x a b hn
      exact hz ((hb z).1 (hs hr ((ha y).2 hy)))
    · intro h y z hr hy
      exact (hb z).2 (hr a b h ((ha y).1 hy))

/-- **Completeness of B⁺ for all Routley–Meyer frames.**
For B⁺, validity on *all* Routley–Meyer frames implies derivability from the basic schemes and
rules. No TWJ⁺ relational laws are assumed. -/
public theorem basic_complete :
    classLogic.{0} (fun _ => True) ⊆ {a | BasicDerives a} := by
  intro a ha
  by_contra hn
  have hd : Disjoint theorems (Order.Ideal.principal (q a) : Set Algebra) := by
    apply Set.disjoint_left.2
    intro u hu h
    exact hn ((theorem_q a).1 (theorems_up h hu))
  obtain ⟨n, hnD, hnI⟩ := separate theorems (Order.Ideal.principal (q a) : Set Algebra)
    theorems_up theorems_meet (fun h hu => (Order.Ideal.principal (q a)).lower h hu)
    Order.Ideal.sup_mem hd
  have hna := (truth a n).1 (ha canonicalFrame trivial canonicalValuation n hnD)
  exact Set.disjoint_left.1 hnI hna (Order.Ideal.mem_principal.2 le_rfl)

end MathlibExt.Logic.PositiveRelevant
