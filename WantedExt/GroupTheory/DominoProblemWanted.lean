/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

namespace DominoProblem

/-- Reparameterize Mathlib's shift to obtain the left action in the sources. -/
def translate (G A : Type*) [Group G] (g : G) (x : G → A) : G → A :=
  SymbolicDynamics.FullShift.mulShift g⁻¹ x

@[instance_reducible]
def translationAction (G A : Type*) [Group G] : MulAction G (G → A) where
  smul := translate G A
  one_smul x := by
    change translate G A 1 x = x
    funext h
    simp [translate, SymbolicDynamics.FullShift.mulShift]
  mul_smul g k x := by
    change translate G A (g * k) x = translate G A g (translate G A k x)
    funext h
    simp [translate, SymbolicDynamics.FullShift.mulShift, mul_assoc]

/-- Unlike Mathlib's totalized patterns, this also allows an empty alphabet. -/
abbrev FinitePattern (G A : Type*) := Σ F : Finset G, F → A

def patternAppears (G A : Type*) [Group G] (p : FinitePattern G A) (x : G → A) : Prop :=
  ∃ g : G, ∀ h : p.1, translate G A g x h = p.2 h

def patternSubshift (G A : Type*) [Group G] (F : List (FinitePattern G A)) : Set (G → A) :=
  { x | ∀ p ∈ F, ¬patternAppears G A p x }

/-- Lists enumerate finite sets; repeated pairs impose the same constraint. -/
abbrev PatternCoding (n : ℕ) (A : Type*) := List (List (Fin n × Bool) × A)

def codingOccurs (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) (x : G → A) : Prop :=
  ∃ g : G, ∀ wa ∈ c, x (g * FreeGroup.lift s (FreeGroup.mk wa.1)) = wa.2

def consistent (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) : Prop :=
  ∀ u ∈ c, ∀ v ∈ c,
    FreeGroup.lift s (FreeGroup.mk u.1) = FreeGroup.lift s (FreeGroup.mk v.1) → u.2 = v.2

def codesPattern (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) (p : FinitePattern G A) : Prop :=
  (∀ h : G, h ∈ p.1 ↔ ∃ wa ∈ c, FreeGroup.lift s (FreeGroup.mk wa.1) = h) ∧
    ∀ wa ∈ c, ∀ hm : FreeGroup.lift s (FreeGroup.mk wa.1) ∈ p.1,
      p.2 ⟨FreeGroup.lift s (FreeGroup.mk wa.1), hm⟩ = wa.2

theorem consistent_iff_codesPattern (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) :
    consistent G A n s c ↔ ∃ p : FinitePattern G A, codesPattern G A n s c p := by
  classical
  constructor
  · intro hc
    let F := (c.map fun wa => FreeGroup.lift s (FreeGroup.mk wa.1)).toFinset
    have hF (h : F) : ∃ wa ∈ c, FreeGroup.lift s (FreeGroup.mk wa.1) = h := by
      simpa [F] using h.property
    let p : FinitePattern G A := ⟨F, fun h => (Classical.choose (hF h)).2⟩
    refine ⟨p, ?_, ?_⟩
    · intro h
      simp [p, F]
    · intro wa hwa hm
      have hchosen := Classical.choose_spec (hF ⟨FreeGroup.lift s (FreeGroup.mk wa.1), hm⟩)
      exact hc _ hchosen.1 wa hwa hchosen.2
  · rintro ⟨p, hsupport, hletters⟩
    intro u hu v hv huv
    have hmu := (hsupport (FreeGroup.lift s (FreeGroup.mk u.1))).2 ⟨u, hu, rfl⟩
    have hmv := (hsupport (FreeGroup.lift s (FreeGroup.mk v.1))).2 ⟨v, hv, rfl⟩
    calc
      u.2 = p.2 ⟨FreeGroup.lift s (FreeGroup.mk u.1), hmu⟩ := (hletters u hu hmu).symm
      _ = p.2 ⟨FreeGroup.lift s (FreeGroup.mk v.1), hmv⟩ :=
        congrArg p.2 (Subtype.ext huv)
      _ = v.2 := hletters v hv hmv

theorem codingOccurs_implies_consistent (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) (x : G → A) (h : codingOccurs G A n s c x) :
    consistent G A n s c := by
  obtain ⟨g, hg⟩ := h
  intro u hu v hv huv
  calc
    u.2 = x (g * FreeGroup.lift s (FreeGroup.mk u.1)) := (hg u hu).symm
    _ = x (g * FreeGroup.lift s (FreeGroup.mk v.1)) := by rw [huv]
    _ = v.2 := hg v hv

theorem codingOccurs_iff_patternAppears (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (c : PatternCoding n A) (x : G → A) :
    codingOccurs G A n s c x ↔
      ∃ p : FinitePattern G A, codesPattern G A n s c p ∧ patternAppears G A p x := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    let F := (c.map fun wa => FreeGroup.lift s (FreeGroup.mk wa.1)).toFinset
    let p : FinitePattern G A := ⟨F, fun h => x (g * h)⟩
    refine ⟨p, ⟨?_, ?_⟩, g⁻¹, ?_⟩
    · intro h
      simp [p, F]
    · intro wa hwa hm
      exact hg wa hwa
    · intro h
      simp [translate, SymbolicDynamics.FullShift.mulShift, p]
  · rintro ⟨p, ⟨hsupport, hletters⟩, g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    intro wa hwa
    have hm := (hsupport (FreeGroup.lift s (FreeGroup.mk wa.1))).2 ⟨wa, hwa, rfl⟩
    exact (hg ⟨FreeGroup.lift s (FreeGroup.mk wa.1), hm⟩).trans (hletters wa hwa hm)

def codingSubshift (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (C : List (PatternCoding n A)) : Set (G → A) :=
  { x | ∀ c ∈ C, ¬codingOccurs G A n s c x }

theorem codingSubshift_eq_consistent (G A : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (C : List (PatternCoding n A)) :
    codingSubshift G A n s C =
      { x | ∀ c ∈ C, consistent G A n s c → ¬codingOccurs G A n s c x } := by
  ext x
  constructor
  · intro hx c hc _
    exact hx c hc
  · intro hx c hc hoccurs
    exact hx c hc (codingOccurs_implies_consistent G A n s c x hoccurs) hoccurs

/-- The alphabet is numbered `0, …, m - 1`; validity checks only letter bounds. -/
abbrev RawInstance (n : ℕ) := ℕ × List (PatternCoding n ℕ)

def validInstance (n : ℕ) (I : RawInstance n) : Prop :=
  ∀ c ∈ I.2, ∀ wa ∈ c, wa.2 < I.1

instance (n : ℕ) : DecidablePred (validInstance n) := fun I =>
  inferInstanceAs (Decidable (∀ c ∈ I.2, ∀ wa ∈ c, wa.2 < I.1))

abbrev Instance (n : ℕ) := { I : RawInstance n // validInstance n I }

instance (n : ℕ) : Primcodable (Instance n) := by
  have h : PrimrecRel (fun (wa : List (Fin n × Bool) × ℕ) (m : ℕ) => wa.2 < m) :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primcodable.subtype <|
    PrimrecRel.comp (PrimrecRel.forall_mem_list (PrimrecRel.forall_mem_list h))
      Primrec.snd Primrec.fst

def instanceSubshift (G : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (I : Instance n) : Set (G → Fin I.1.1) :=
  { x | (fun g => (x g).val) ∈ codingSubshift G ℕ n s I.1.2 }

def HasDecidableDominoProblem (G : Type*) [Group G] (n : ℕ) (s : Fin n → G) : Prop :=
  Cslib.Decidability.TM2Decidable (fun I : Instance n => instanceSubshift G n s I = ∅)

def HasUndecidableDominoProblem (G : Type*) [Group G] (n : ℕ) (s : Fin n → G) : Prop :=
  ¬HasDecidableDominoProblem G n s

/-- **Domino problem of a finitely generated group.** For the finite generating family `s`,
construct the set of finite-alphabet forbidden-coding instances with empty subshift.
The subtype specifies this set exactly, without asking for a membership algorithm.
`HasDecidableDominoProblem` requires one multi-stack machine for all alphabet sizes;
`HasUndecidableDominoProblem` is its negation. Alphabets are represented by numbered lists
of letters, and lists of codings enumerate finite sets. Empty alphabets are included.
Signed words use `true` for a generator and `false` for its inverse. There is no consistency
promise and no assumption on the word problem: inconsistent codings occur nowhere.

Sources: N. Aubrun, S. Barbieri and E. Moutot, *The domino problem is undecidable on surface
groups*, MFCS 2019, §2.1, https://doi.org/10.4230/LIPIcs.MFCS.2019.46
(arXiv:1811.08420v1); N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for
subshifts on finitely generated groups*, TCS 661 (2017), §§2.1 and 3.1,
https://doi.org/10.1016/j.tcs.2016.11.033 (arXiv:1412.2582v3). -/
public def_wanted dominoProblem (G : Type*) [Group G] (n : ℕ) (s : Fin n → G)
    (hgenerates : Subgroup.closure (Set.range s) = ⊤) :
    { D : Set (Instance n) // ∀ I, I ∈ D ↔ instanceSubshift G n s I = ∅ }

end DominoProblem
