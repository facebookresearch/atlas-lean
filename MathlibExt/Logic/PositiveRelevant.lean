/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Basic

/-!
# Positive relevant logics and Routley–Meyer frames

The positive language here has no constants, negation or fusion. In §2.1, footnote 2,
Knudstorp distinguishes the two positive E schemes from `(t → a) → a` in a language with
Ackermann's constant `t`, interpreted in §2.2 by the normal points. The row labeled “E axiom”
in Proposition 2.7 does not give a converse for the positive pair on arbitrary frames: with
`x · y = {y}` and a single normal point on a two-point frame, E⁺ is valid but `x ∈ x · N`
fails at the nonnormal point.

In a semilattice frame the *derived frame preorder is equality*, not the semilattice order.
In particular, propositional letters may denote arbitrary subsets of a semilattice.

Source: S. B. Knudstorp, *Undecidability in relevant logic*, §2.1–2.2, in particular
Definitions 2.1–2.5, Proposition 2.7, Definition 2.8 and Example 2.10
([arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2)).
-/

@[expose] public section

namespace MathlibExt.Logic.PositiveRelevant

/-- The positive relevant language on denumerably many letters (Definition 2.1). -/
inductive Formula where
  | atom : ℕ → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  deriving DecidableEq

local infixr:55 " ⟶ " => Formula.imp
local infixr:62 " ⋏ " => Formula.conj
local infixr:60 " ⋎ " => Formula.disj

/-- The abbreviation `□a = (a → a) → a` used in the second E scheme. -/
def Formula.box (a : Formula) : Formula := (a ⟶ a) ⟶ a

/-- Names of the axiom schemes in §2.1. The two E schemes are distinct. -/
inductive Scheme where
  | id | proj₁ | proj₂ | meet | inj₁ | inj₂ | join | distrib
  | syll | prefixing | suffix | pseudoMP | contract | elimE | meetE | assertion
  deriving DecidableEq

/-- Instantiate a scheme with arbitrary formulas, not just propositional letters. -/
def Scheme.form : Scheme → Formula → Formula → Formula → Formula
  | .id, a, _, _ => a ⟶ a
  | .proj₁, a, b, _ => (a ⋏ b) ⟶ a
  | .proj₂, a, b, _ => (a ⋏ b) ⟶ b
  | .meet, a, b, c => ((a ⟶ b) ⋏ (a ⟶ c)) ⟶ (a ⟶ (b ⋏ c))
  | .inj₁, a, b, _ => a ⟶ (a ⋎ b)
  | .inj₂, a, b, _ => b ⟶ (a ⋎ b)
  | .join, a, b, c => ((a ⟶ c) ⋏ (b ⟶ c)) ⟶ ((a ⋎ b) ⟶ c)
  | .distrib, a, b, c => (a ⋏ (b ⋎ c)) ⟶ ((a ⋏ b) ⋎ (a ⋏ c))
  | .syll, a, b, c => ((a ⟶ b) ⋏ (b ⟶ c)) ⟶ (a ⟶ c)
  | .prefixing, a, b, c => (a ⟶ b) ⟶ ((c ⟶ a) ⟶ (c ⟶ b))
  | .suffix, a, b, c => (a ⟶ b) ⟶ ((b ⟶ c) ⟶ (a ⟶ c))
  | .pseudoMP, a, b, _ => (a ⋏ (a ⟶ b)) ⟶ b
  | .contract, a, b, _ => (a ⟶ (a ⟶ b)) ⟶ (a ⟶ b)
  | .elimE, a, b, _ => ((a ⟶ a) ⟶ b) ⟶ b
  | .meetE, a, b, _ => (a.box ⋏ b.box) ⟶ (a ⋏ b).box
  | .assertion, a, b, _ => a ⟶ ((a ⟶ b) ⟶ b)

/-- The eight basic lattice and identity schemes shared with B⁺. -/
def Scheme.basic : Scheme → Prop
  | .id | .proj₁ | .proj₂ | .meet | .inj₁ | .inj₂ | .join | .distrib => True
  | _ => False

/-- In B⁺, syllogism, prefixing and suffixing are rules, not axiom schemes (§2.1).
The syllogism rule is redundant but is included as in the source presentation. -/
inductive BasicDerives : Formula → Prop where
  | ax (s : Scheme) (hs : s.basic) (a b c : Formula) : BasicDerives (s.form a b c)
  | mp {a b : Formula} : BasicDerives a → BasicDerives (a ⟶ b) → BasicDerives b
  | adj {a b : Formula} : BasicDerives a → BasicDerives b → BasicDerives (a ⋏ b)
  | syll {a b c : Formula} : BasicDerives (a ⟶ b) → BasicDerives (b ⟶ c) → BasicDerives (a ⟶ c)
  | prefixing {a b : Formula} (c : Formula) : BasicDerives (a ⟶ b) →
      BasicDerives ((c ⟶ a) ⟶ (c ⟶ b))
  | suffix {a b : Formula} (c : Formula) : BasicDerives (a ⟶ b) →
      BasicDerives ((b ⟶ c) ⟶ (a ⟶ c))

/-- The systems from TWJ⁺ to R⁺, in increasing order. -/
inductive System where
  | twj | c | t | e | r
  deriving DecidableEq

/-- Whether a scheme occurs in the cumulative axiomatization of a system. -/
def System.includes (L : System) : Scheme → Prop
  | .pseudoMP => L ≠ .twj
  | .contract => L = .t ∨ L = .e ∨ L = .r
  | .elimE | .meetE => L = .e ∨ L = .r
  | .assertion => L = .r
  | _ => True

/-- Derivation from the specified axiom instances by modus ponens and adjunction only. -/
inductive Derives (L : System) : Formula → Prop where
  | ax (s : Scheme) (hs : L.includes s) (a b c : Formula) : Derives L (s.form a b c)
  | mp {a b : Formula} : Derives L a → Derives L (a ⟶ b) → Derives L b
  | adj {a b : Formula} : Derives L a → Derives L b → Derives L (a ⋏ b)

/-- Increasing the set of axiom schemes preserves all derivations. -/
theorem Derives.mono {L M : System} (h : ∀ s, L.includes s → M.includes s)
    {a : Formula} (ha : Derives L a) : Derives M a := by
  induction ha with
  | ax s hs a b c => exact .ax s (h s hs) a b c
  | mp _ _ ha hab => exact .mp ha hab
  | adj _ _ ha hb => exact .adj ha hb

/-- The B⁺ rules for composition, prefixing and suffixing are admissible in TWJ⁺. -/
theorem BasicDerives.twj {a : Formula} (ha : BasicDerives a) : Derives .twj a := by
  induction ha with
  | ax s hs a b c => exact .ax s (by cases s <;> simp_all [Scheme.basic, System.includes]) a b c
  | mp _ _ ha hab => exact .mp ha hab
  | adj _ _ ha hb => exact .adj ha hb
  | syll _ _ hab hbc => exact .mp (.adj hab hbc) (.ax .syll trivial _ _ _)
  | prefixing c _ hab => exact .mp hab (.ax .prefixing trivial _ _ c)
  | suffix c _ hab => exact .mp hab (.ax .suffix trivial _ _ c)

/-- The syntactic logic is the set of all theorems of the indicated Hilbert system. -/
def System.logic (L : System) : Set Formula := {a | Derives L a}

/-- Cumulative adjunction of schemes gives inclusions of theorem sets. -/
theorem system_inclusions : System.twj.logic ⊆ System.c.logic ∧ System.c.logic ⊆ System.t.logic ∧
    System.t.logic ⊆ System.e.logic ∧ System.e.logic ⊆ System.r.logic := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a ha <;> apply Derives.mono _ ha <;>
    intro s <;> cases s <;> simp [System.includes]

/-- Raw frame data. `rel x y z` means `z ∈ x · y` (not `x ∈ y · z`). -/
structure FrameData (K : Type*) where
  rel : K → K → K → Prop
  normal : Set K

/-- The order of a frame is induced by its normal points and its ternary relation. -/
def FrameData.below {K : Type*} (D : FrameData K) (x y : K) : Prop :=
  ∃ n ∈ D.normal, D.rel n x y

/-- Definition 2.2: a ternary frame satisfying the four laws for its *derived* relation. -/
structure Frame (K : Type*) extends FrameData K where
  refl (x : K) : toFrameData.below x x
  trans {x y z : K} : toFrameData.below x y → toFrameData.below y z → toFrameData.below x z
  normal_up {x y : K} : x ∈ normal → toFrameData.below x y → y ∈ normal
  weaken {x y z x' y' z' : K} : rel x y z → toFrameData.below x' x → toFrameData.below y' y →
    toFrameData.below z z' → rel x' y' z'

namespace Frame

variable {K : Type*} (F : Frame K)

/-- A valuation assigns an upset of the derived preorder to each letter. -/
structure Valuation where
  atAtom : ℕ → Set K
  up (i : ℕ) {x y : K} : x ∈ atAtom i → F.below x y → y ∈ atAtom i

/-- Local satisfaction (Definitions 2.4–2.5). -/
def Sat (V : F.Valuation) : Formula → K → Prop
  | .atom i, x => x ∈ V.atAtom i
  | .conj a b, x => Sat V a x ∧ Sat V b x
  | .disj a b, x => Sat V a x ∨ Sat V b x
  | .imp a b, x => ∀ ⦃y z⦄, F.rel x y z → Sat V a y → Sat V b z

/-- All formulas, including implications, persist along the derived preorder (Remark 2.6). -/
theorem persistent (V : F.Valuation) (a : Formula) {x y : K} (h : F.below x y) :
    F.Sat V a x → F.Sat V a y := by
  induction a with
  | atom i => exact fun ha => V.up i ha h
  | conj _ _ ha hb => exact fun ⟨hx, hy⟩ => ⟨ha hx, hb hy⟩
  | disj _ _ ha hb => exact Or.imp ha hb
  | imp a b _ _ =>
    intro hx u v huv hu
    exact hx (F.weaken huv h (F.refl u) (F.refl v)) hu

/-- Frame validity quantifies over valuations and normal points only. -/
def Valid (a : Formula) : Prop := ∀ (V : F.Valuation) (n : K), n ∈ F.normal → F.Sat V a n

/-- An implication is valid exactly when its antecedent entails its consequent at every point. -/
theorem valid_imp_iff (a b : Formula) : F.Valid (a ⟶ b) ↔
    ∀ (V : F.Valuation) (x : K), F.Sat V a x → F.Sat V b x := by
  constructor
  · intro h V x ha
    obtain ⟨n, hn, hr⟩ := F.refl x
    exact h V n hn hr ha
  · intro h V n hn y z hr ha
    exact F.persistent V b ⟨n, hn, hr⟩ (h V y ha)

/-- A frame validates every instance of the indicated axiom scheme. -/
def ValidScheme (s : Scheme) : Prop := ∀ a b c, F.Valid (s.form a b c)

/-- `x · y ⊆ x · (x · y)` (hypothetical syllogism). -/
def Syll : Prop := ∀ ⦃x y z⦄, F.rel x y z → ∃ u, F.rel x y u ∧ F.rel x u z

/-- `(x · y) · z ⊆ x · (y · z)` (prefixing). -/
def Prefix : Prop := ∀ ⦃x y u z w⦄, F.rel x y u → F.rel u z w → ∃ v, F.rel y z v ∧ F.rel x v w

/-- `(x · y) · z ⊆ y · (x · z)` (suffixing). -/
def Suffix : Prop := ∀ ⦃x y u z w⦄, F.rel x y u → F.rel u z w → ∃ v, F.rel x z v ∧ F.rel y v w

/-- Structural classes sufficient for soundness. For E⁺ the right normal witness is an extra
restriction on frames, not a consequence of validating the two positive E schemes. -/
structure ForSystem (L : System) : Prop where
  syll : F.Syll
  prefixing : F.Prefix
  suffix : F.Suffix
  pseudoMP : L.includes .pseudoMP → ∀ x, F.rel x x x
  contract : L.includes .contract → ∀ ⦃x y z⦄, F.rel x y z → ∃ u, F.rel x y u ∧ F.rel u y z
  rightNormal : L.includes .elimE → ∀ x, ∃ n ∈ F.normal, F.rel x n x
  exchange : L.includes .assertion → ∀ ⦃x y z⦄, F.rel x y z → F.rel y x z

/-- Normal points preserve each formula when they act as the first coordinate of the relation. -/
private theorem normal_id (V : F.Valuation) (a : Formula) {n : K} (hn : n ∈ F.normal) :
    F.Sat V (a ⟶ a) n := fun _ _ hr ha => F.persistent V a ⟨n, hn, hr⟩ ha

/-- The frame condition sufficient for an individual axiom. The eight basic schemes require no
extra law. For the E meet scheme we use the right normal witness together with suffixing. -/
def Condition : Scheme → Prop
  | .syll => F.Syll
  | .prefixing => F.Prefix
  | .suffix => F.Suffix
  | .pseudoMP => ∀ x, F.rel x x x
  | .contract => ∀ ⦃x y z⦄, F.rel x y z → ∃ u, F.rel x y u ∧ F.rel u y z
  | .elimE => ∀ x, ∃ n ∈ F.normal, F.rel x n x
  | .meetE => F.Suffix ∧ ∀ x, ∃ n ∈ F.normal, F.rel x n x
  | .assertion => ∀ ⦃x y z⦄, F.rel x y z → F.rel y x z
  | _ => True

/-- Each axiom instance follows from its relational law alone. For the E meet case, suffixing
moves a normal witness for the output past the two inputs; exchange is not assumed. -/
theorem validScheme_of_condition (s : Scheme) (h : F.Condition s) : F.ValidScheme s := by
  intro a b c
  cases s <;> apply (F.valid_imp_iff _ _).2 <;> intro V x hx
  case id => exact hx
  case proj₁ => exact hx.1
  case proj₂ => exact hx.2
  case meet => exact fun _ _ hr ha => ⟨hx.1 hr ha, hx.2 hr ha⟩
  case inj₁ => exact Or.inl hx
  case inj₂ => exact Or.inr hx
  case join => exact fun _ _ hr ha => ha.elim (hx.1 hr) (hx.2 hr)
  case distrib => exact hx.2.elim (fun hb => Or.inl ⟨hx.1, hb⟩) (fun hc => Or.inr ⟨hx.1, hc⟩)
  case syll =>
    intro y z hr ha
    obtain ⟨u, hu, hz⟩ := h hr
    exact hx.2 hz (hx.1 hu ha)
  case prefixing =>
    intro y u hu hy z w hw hz
    obtain ⟨v, hv, hvw⟩ := h hu hw
    exact hx hvw (hy hv hz)
  case suffix =>
    intro y u hu hy z w hw hz
    obtain ⟨v, hv, hvw⟩ := h hu hw
    exact hy hvw (hx hv hz)
  case pseudoMP => exact hx.2 (h x) hx.1
  case contract =>
    intro y z hr hy
    obtain ⟨u, hu, hz⟩ := h hr
    exact hx hu hy hz hy
  case elimE =>
    obtain ⟨n, hn, hr⟩ := h x
    exact hx hr (F.normal_id V a hn)
  case meetE =>
    intro y z hr hy
    obtain ⟨n, hn, hzn⟩ := h.2 z
    obtain ⟨v, hv, hz⟩ := h.1 hr hzn
    exact hy hz ⟨hx.1 hv (F.normal_id V a hn), hx.2 hv (F.normal_id V b hn)⟩
  case assertion => exact fun _ _ hr hy => hy (h hr) hx

/-- The class for each cumulative system validates all its axiom schemes. -/
theorem validScheme_of_forSystem {L : System} (h : F.ForSystem L) (s : Scheme)
    (hs : L.includes s) : F.ValidScheme s := by
  apply F.validScheme_of_condition
  cases s <;> try exact True.intro
  case syll => exact h.syll
  case prefixing => exact h.prefixing
  case suffix => exact h.suffix
  case pseudoMP => exact h.pseudoMP hs
  case contract => exact fun _ _ _ hr => h.contract hs hr
  case elimE => exact h.rightNormal hs
  case meetE => exact ⟨h.suffix, h.rightNormal hs⟩
  case assertion => exact fun _ _ _ hr => h.exchange hs hr

/-- Frame validity is closed under Hilbert derivation once it contains the indicated schemes. -/
theorem valid_of_derives {L : System} (h : ∀ s, L.includes s → F.ValidScheme s)
    {a : Formula} (d : Derives L a) : F.Valid a := by
  induction d with
  | ax s hs a b c => exact h s hs a b c
  | mp _ _ ha hab => exact fun V n hn => (F.valid_imp_iff _ _).1 hab V n (ha V n hn)
  | adj _ _ ha hb => exact fun V n hn => ⟨ha V n hn, hb V n hn⟩

/-- Each Hilbert system is sound on its stated structural class. This direction does not
require that every frame validating the system belong to that class. -/
theorem sound {L : System} (h : F.ForSystem L) {a : Formula} (d : Derives L a) : F.Valid a :=
  F.valid_of_derives (F.validScheme_of_forSystem h) d

/-- B⁺ is sound on every frame, without the three TWJ⁺ frame conditions. Its prefixing and
suffixing *rules* use global entailment, not the corresponding axiom instances at a point. -/
theorem basic_sound {a : Formula} (d : BasicDerives a) : F.Valid a := by
  induction d with
  | ax s hs a b c =>
    apply F.validScheme_of_condition s _ a b c
    cases s <;> simp_all [Scheme.basic, Condition]
  | mp _ _ ha hab => exact fun V n hn => (F.valid_imp_iff _ _).1 hab V n (ha V n hn)
  | adj _ _ ha hb => exact fun V n hn => ⟨ha V n hn, hb V n hn⟩
  | syll _ _ hab hbc =>
    exact (F.valid_imp_iff _ _).2 fun V x ha =>
      (F.valid_imp_iff _ _).1 hbc V x ((F.valid_imp_iff _ _).1 hab V x ha)
  | prefixing c _ hab =>
    apply (F.valid_imp_iff _ _).2
    intro V x hca y z hr hc
    exact (F.valid_imp_iff _ _).1 hab V z (hca hr hc)
  | suffix c _ hab =>
    apply (F.valid_imp_iff _ _).2
    intro V x hbc y z hr ha
    exact hbc hr ((F.valid_imp_iff _ _).1 hab V y ha)

/-- A set frame is an R⁺-frame with `x · x ⊆ N · x` at every point. -/
def IsSetFrame : Prop := F.ForSystem .r ∧ ∀ ⦃x z⦄, F.rel x x z → F.below x z

end Frame

/-- The logic of a class of frames, on carriers in a fixed universe. -/
def classLogic (C : ∀ {K : Type*}, Frame K → Prop) : Set Formula :=
  {a | ∀ {K} (F : Frame K), C F → F.Valid a}

/-- The semilattice frame data: fusion is single-valued join, and only bottom is normal. -/
def semilatticeData (K : Type*) [SemilatticeSup K] [OrderBot K] : FrameData K where
  rel x y z := x ⊔ y = z
  normal := {⊥}

/-- The semilattice order need not be discrete, but the frame preorder always is. -/
@[simp] theorem semilattice_below_iff {K : Type*} [SemilatticeSup K] [OrderBot K] {x y : K} :
    (semilatticeData K).below x y ↔ x = y := by
  change (∃ n : K, n ∈ ({⊥} : Set K) ∧ n ⊔ x = y) ↔ x = y
  simp

/-- A join-semilattice with bottom as a Routley–Meyer frame (Remark 2.9). -/
def semilatticeFrame (K : Type*) [SemilatticeSup K] [OrderBot K] : Frame K where
  toFrameData := semilatticeData K
  refl _ := semilattice_below_iff.2 rfl
  trans h₁ h₂ := semilattice_below_iff.2 ((semilattice_below_iff.1 h₁).trans
    (semilattice_below_iff.1 h₂))
  normal_up hn h := semilattice_below_iff.1 h ▸ hn
  weaken hr hx hy hz := by
    obtain rfl := semilattice_below_iff.1 hx
    obtain rfl := semilattice_below_iff.1 hy
    obtain rfl := semilattice_below_iff.1 hz
    exact hr

section Semilattice

variable {K : Type*} [SemilatticeSup K] [OrderBot K]

/-- Every assignment of subsets, even ones not upward closed for the join order, is admissible. -/
def semilatticeValuation (v : ℕ → Set K) : (semilatticeFrame K).Valuation where
  atAtom := v
  up _ := fun ha h => semilattice_below_iff.1 h ▸ ha

/-- Implication on a semilattice tests the consequent at the join with each antecedent point. -/
theorem semilattice_sat_imp (V : (semilatticeFrame K).Valuation) (a b : Formula) (x : K) :
    (semilatticeFrame K).Sat V (a ⟶ b) x ↔
      ∀ y, (semilatticeFrame K).Sat V a y → (semilatticeFrame K).Sat V b (x ⊔ y) := by
  constructor
  · exact fun h y hy => h (y := y) rfl hy
  · rintro h y z (rfl : x ⊔ y = z) hy
    exact h y hy

/-- Semilattice validity is truth at bottom under all ordinary set assignments. -/
theorem semilattice_valid_iff (a : Formula) : (semilatticeFrame K).Valid a ↔
    ∀ v : ℕ → Set K, (semilatticeFrame K).Sat (semilatticeValuation v) a ⊥ := by
  constructor
  · exact fun h v => h (semilatticeValuation v) ⊥ rfl
  · rintro h V n (rfl : n = ⊥)
    exact h V.atAtom

/-- Every semilattice frame satisfies all seven structural conditions and the extra set-frame
condition: idempotence gives `x · x ⊆ N · x`. -/
theorem semilattice_isSetFrame (K : Type*) [SemilatticeSup K] [OrderBot K] :
    (semilatticeFrame K).IsSetFrame := by
  change (semilatticeFrame K).ForSystem .r ∧ _
  constructor
  · constructor
    · rintro x y z (rfl : x ⊔ y = z)
      exact ⟨x ⊔ y, rfl, by change x ⊔ (x ⊔ y) = x ⊔ y; rw [← sup_assoc, sup_idem]⟩
    · rintro x y u z w (rfl : x ⊔ y = u) (rfl : (x ⊔ y) ⊔ z = w)
      exact ⟨y ⊔ z, rfl, (sup_assoc ..).symm⟩
    · rintro x y u z w (rfl : x ⊔ y = u) (rfl : (x ⊔ y) ⊔ z = w)
      exact ⟨x ⊔ z, rfl, by change y ⊔ (x ⊔ z) = (x ⊔ y) ⊔ z; ac_rfl⟩
    · exact fun _ x => sup_idem x
    · rintro _ x y z (rfl : x ⊔ y = z)
      exact ⟨x ⊔ y, rfl, by change (x ⊔ y) ⊔ y = x ⊔ y; rw [sup_assoc, sup_idem]⟩
    · exact fun _ x => ⟨⊥, rfl, sup_bot_eq x⟩
    · rintro _ x y z (rfl : x ⊔ y = z)
      exact sup_comm y x
  · rintro x z (rfl : x ⊔ x = z)
    exact semilattice_below_iff.2 (sup_idem x).symm

end Semilattice

/-- SetFr is the logic of all Routley–Meyer set frames. -/
def setFrameLogic : Set Formula := classLogic.{0} Frame.IsSetFrame

/-- The semilattice logic S, taken over all small join-semilattices with least element. -/
def semilatticeLogic : Set Formula := {a | ∀ (K : Type) [SemilatticeSup K] [OrderBot K],
  (semilatticeFrame K).Valid a}

/-- The logic of the single frame of finite subsets of ℕ with union and empty set. -/
def finsetLogic : Set Formula := {a | (semilatticeFrame (Finset ℕ)).Valid a}

/-- The semantic inclusions `R⁺ ⊆ SetFr ⊆ S ⊆ Log(Pfin(ℕ))`. -/
theorem logic_inclusions : System.r.logic ⊆ setFrameLogic ∧ setFrameLogic ⊆ semilatticeLogic ∧
    semilatticeLogic ⊆ finsetLogic := by
  refine ⟨fun a ha K F hF => F.sound hF.1 ha, ?_, fun a ha => ha (Finset ℕ)⟩
  exact fun a ha K _ _ => ha (semilatticeFrame K) (semilattice_isSetFrame K)

end MathlibExt.Logic.PositiveRelevant
