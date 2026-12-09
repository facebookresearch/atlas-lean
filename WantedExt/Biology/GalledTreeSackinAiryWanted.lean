/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Airy limit law of the Sackin indices of random galled trees -/

@[expose] public section

namespace WantedExt.Biology.GalledTreeSackinAiryWanted

open Filter Topology Asymptotics MeasureTheory
open scoped Asymptotics ENNReal

inductive GalledKind
  | general | simplex | normal

inductive LabelMode
  | labeled | unlabeled

inductive PathMode
  | longest | shortest

abbrev Vert (V : ℕ) := Option (Fin V)

abbrev Adj (V : ℕ) := Vert V → Vert V → Prop

noncomputable def indeg {V : ℕ} (G : Adj V) (v : Vert V) : ℕ :=
  Nat.card { u : Vert V // G u v }

noncomputable def outdeg {V : ℕ} (G : Adj V) (v : Vert V) : ℕ :=
  Nat.card { w : Vert V // G v w }

noncomputable def IsAcyclicNet {V : ℕ} (G : Adj V) : Prop :=
  ∀ v : Vert V, ¬ Relation.TransGen G v v

noncomputable def Reaches {V : ℕ} (G : Adj V) (u v : Vert V) : Prop :=
  Relation.ReflTransGen G u v

noncomputable def IsLeaf {V : ℕ} (G : Adj V) (v : Vert V) : Prop :=
  indeg G v = 1 ∧ outdeg G v = 0

noncomputable def IsTreeNode {V : ℕ} (G : Adj V) (v : Vert V) : Prop :=
  indeg G v = 1 ∧ outdeg G v = 2

noncomputable def IsReticulation {V : ℕ} (G : Adj V) (v : Vert V) : Prop :=
  indeg G v = 2 ∧ outdeg G v = 1

noncomputable def IsPhyloNetwork {V : ℕ} (G : Adj V) : Prop :=
  IsAcyclicNet G ∧
    indeg G none = 0 ∧ outdeg G none = 2 ∧
    (∀ v, Reaches G none v) ∧
    ∀ v, v ≠ none → IsLeaf G v ∨ IsTreeNode G v ∨ IsReticulation G v

noncomputable def IsPath {V : ℕ} (G : Adj V) (u v : Vert V) (k : ℕ) : Prop :=
  ∃ p : Fin (k + 1) → Vert V,
    p 0 = u ∧ p (Fin.last k) = v ∧ ∀ i : Fin k, G (p i.castSucc) (p i.succ)

noncomputable def lengthSet {V : ℕ} (G : Adj V) (x : Vert V) : Finset ℕ := by
  classical
  exact Finset.filter (fun k => IsPath G none x k) (Finset.range (V + 1))

noncomputable def heightMax {V : ℕ} (G : Adj V) (x : Vert V) : ℕ :=
  match Finset.max (lengthSet G x) with | none => 0 | some k => k

noncomputable def heightMin {V : ℕ} (G : Adj V) (x : Vert V) : ℕ :=
  match Finset.min (lengthSet G x) with | none => 0 | some k => k

noncomputable def heightByMode {V : ℕ} (G : Adj V) (x : Vert V) : PathMode → ℕ
  | .longest => heightMax G x
  | .shortest => heightMin G x

noncomputable def leafFinset {V : ℕ} (G : Adj V) : Finset (Vert V) := by
  classical
  exact Finset.univ.filter (fun v => outdeg G v = 0)

noncomputable def IsGall {V : ℕ} (G : Adj V) (S : Finset (Vert V)) : Prop :=
  ∃ (s t : Vert V) (k l : ℕ) (p : Fin (k + 1) → Vert V) (q : Fin (l + 1) → Vert V),
    (s = none ∨ IsTreeNode G s) ∧ IsReticulation G t ∧
      p 0 = s ∧ p (Fin.last k) = t ∧ (∀ i : Fin k, G (p i.castSucc) (p i.succ)) ∧
      q 0 = s ∧ q (Fin.last l) = t ∧ (∀ j : Fin l, G (q j.castSucc) (q j.succ)) ∧
      (∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → IsTreeNode G (p i)) ∧
      (∀ j : Fin (l + 1), j ≠ 0 → j ≠ Fin.last l → IsTreeNode G (q j)) ∧
      Disjoint (Finset.image (fun i : Fin k => (p i.castSucc, p i.succ)) Finset.univ)
        (Finset.image (fun j : Fin l => (q j.castSucc, q j.succ)) Finset.univ) ∧
      S = Finset.image p Finset.univ ∪ Finset.image q Finset.univ

noncomputable def IsGalledTree {V : ℕ} (G : Adj V) : Prop :=
  IsPhyloNetwork G ∧
    (∀ t, IsReticulation G t → ∃ S, IsGall G S ∧ t ∈ S) ∧
    ∀ S T, IsGall G S → IsGall G T → S ≠ T → Disjoint S T

noncomputable def IsSimplex {V : ℕ} (G : Adj V) : Prop :=
  IsGalledTree G ∧ ∀ t, IsReticulation G t → ∃ x, G t x ∧ IsLeaf G x

noncomputable def IsNormal {V : ℕ} (G : Adj V) : Prop :=
  IsGalledTree G ∧
    ∀ t, IsReticulation G t → ∀ u w, G u t → G w t → u ≠ w →
      ¬ Reaches G u w ∧ ¬ Reaches G w u

noncomputable def ClassPred (kind : GalledKind) (V : ℕ) (G : Adj V) : Prop :=
  match kind with
  | .general => IsGalledTree G
  | .simplex => IsSimplex G
  | .normal => IsNormal G

noncomputable def Presentation (kind : GalledKind) (n : ℕ) : Type :=
  { p : Σ V : ℕ, Adj V × (Fin n ↪ Vert V) //
    ClassPred kind p.1 p.2.1 ∧ ∀ v, v ∈ leafFinset p.2.1 ↔ ∃ i, p.2.2 i = v }

noncomputable def labeledSetoid (kind : GalledKind) (n : ℕ) :
    Setoid (Presentation kind n) where
  r p q :=
    ∃ e : Vert p.val.1 ≃ Vert q.val.1,
      e none = none ∧
        (∀ i, e (p.val.2.2 i) = q.val.2.2 i) ∧
        ∀ u v, p.val.2.1 u v ↔ q.val.2.1 (e u) (e v)
  iseqv :=
    { refl := fun p =>
        ⟨Equiv.refl _, by simp, fun i => by simp, fun u v => by simp⟩
      symm := by
        rintro p q ⟨e, he0, helab, hadj⟩
        refine ⟨e.symm, ?_, ?_, ?_⟩
        · have hcon := congrArg e.symm he0
          rw [Equiv.symm_apply_apply] at hcon
          exact hcon.symm
        · intro i
          have hcon := congrArg e.symm (helab i)
          rw [Equiv.symm_apply_apply] at hcon
          exact hcon.symm
        · intro u v
          have h := hadj (e.symm u) (e.symm v)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          exact h.symm
      trans := by
        rintro p q _ ⟨e₁, h10, h1lab, h1adj⟩ ⟨e₂, h20, h2lab, h2adj⟩
        refine ⟨e₁.trans e₂, ?_, ?_, ?_⟩
        · rw [Equiv.trans_apply, h10, h20]
        · intro i
          rw [Equiv.trans_apply, h1lab i, h2lab i]
        · intro u v
          rw [Equiv.trans_apply, Equiv.trans_apply]
          exact (h1adj u v).trans (h2adj _ _) }

noncomputable def unlabeledSetoid (kind : GalledKind) (n : ℕ) :
    Setoid (Presentation kind n) where
  r p q :=
    ∃ e : Vert p.val.1 ≃ Vert q.val.1,
      e none = none ∧ ∀ u v, p.val.2.1 u v ↔ q.val.2.1 (e u) (e v)
  iseqv :=
    { refl := fun p => ⟨Equiv.refl _, by simp, fun u v => by simp⟩
      symm := by
        rintro p q ⟨e, he0, hadj⟩
        refine ⟨e.symm, ?_, ?_⟩
        · have hcon := congrArg e.symm he0
          rw [Equiv.symm_apply_apply] at hcon
          exact hcon.symm
        · intro u v
          have h := hadj (e.symm u) (e.symm v)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          exact h.symm
      trans := by
        rintro p q _ ⟨e₁, h10, h1adj⟩ ⟨e₂, h20, h2adj⟩
        refine ⟨e₁.trans e₂, ?_, ?_⟩
        · rw [Equiv.trans_apply, h10, h20]
        · intro u v
          rw [Equiv.trans_apply, Equiv.trans_apply]
          exact (h1adj u v).trans (h2adj _ _) }

noncomputable def netSetoid (kind : GalledKind) (lab : LabelMode) (n : ℕ) :
    Setoid (Presentation kind n) :=
  match lab with
  | .labeled => labeledSetoid kind n
  | .unlabeled => unlabeledSetoid kind n

noncomputable def NetClass (kind : GalledKind) (lab : LabelMode) (n : ℕ) : Type :=
  Quotient (netSetoid kind lab n)

theorem pathTransGen {V : ℕ} {G : Adj V} {k : ℕ} {r : Fin (k + 1) → Vert V}
    (hstep : ∀ i : Fin k, G (r i.castSucc) (r i.succ)) :
    ∀ (a b : Fin (k + 1)), a < b → Relation.TransGen G (r a) (r b) := by
  have natVer : ∀ (bv av : ℕ) (hab : av < bv) (hlt : bv < k + 1),
      Relation.TransGen G (r ⟨av, Nat.lt_trans hab hlt⟩) (r ⟨bv, hlt⟩) := by
    intro bv
    induction bv with
    | zero => intro av hab _; exact absurd hab (Nat.not_lt_zero av)
    | succ bv ih =>
      intro av hab hlt
      by_cases heq : av = bv
      · subst heq
        have e1 : G (r ⟨av, Nat.lt_of_succ_lt hlt⟩) (r ⟨av + 1, hlt⟩) :=
          hstep ⟨av, Nat.lt_of_succ_lt_succ hlt⟩
        exact Relation.TransGen.single e1
      · have h1 := ih av (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hab) heq)
          (Nat.lt_of_succ_lt hlt)
        have e2 : G (r ⟨bv, Nat.lt_of_succ_lt hlt⟩) (r ⟨bv + 1, hlt⟩) :=
          hstep ⟨bv, Nat.lt_of_succ_lt_succ hlt⟩
        exact h1.tail e2
  intro a b hlt
  have h := natVer b.val a.val hlt b.isLt
  exact h

theorem pathLengthLeCard {V : ℕ} {G : Adj V} (hac : IsAcyclicNet G)
    {k : ℕ} {x : Vert V} (h : IsPath G none x k) : k ≤ V := by
  obtain ⟨r, -, -, hstep⟩ := h
  have hinj : Function.Injective r := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hT := pathTransGen hstep a b hlt
      rw [hab] at hT
      exact hac (r b) hT
    · have hT := pathTransGen hstep b a hlt
      rw [← hab] at hT
      exact hac (r a) hT
  have hcard := Fintype.card_le_of_injective r hinj
  simp only [Fintype.card_fin, Fintype.card_option] at hcard
  exact Nat.le_of_succ_le_succ hcard

theorem isPath_congr {V W : ℕ} {G : Adj V} {H : Adj W} (e : Vert V ≃ Vert W)
    (he0 : e none = none) (hadj : ∀ u v, G u v ↔ H (e u) (e v)) :
    ∀ (y : Vert V) (k : ℕ), IsPath G none y k ↔ IsPath H none (e y) k := by
  intro y k
  constructor
  · rintro ⟨r, hr0, hrlast, hstep⟩
    refine ⟨fun j => e (r j), ?_, ?_, ?_⟩
    · change e (r 0) = none
      rw [hr0, he0]
    · change e (r (Fin.last k)) = e y
      rw [hrlast]
    · intro i
      exact (hadj _ _).mp (hstep i)
  · rintro ⟨s, hs0, hslast, hstep⟩
    refine ⟨fun j => e.symm (s j), ?_, ?_, ?_⟩
    · change e.symm (s 0) = none
      rw [hs0]
      have hcon := congrArg e.symm he0
      rw [Equiv.symm_apply_apply] at hcon
      exact hcon.symm
    · change e.symm (s (Fin.last k)) = y
      rw [hslast, Equiv.symm_apply_apply]
    · intro i
      have h2 : H (e (e.symm (s i.castSucc))) (e (e.symm (s i.succ))) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hstep i
      exact (hadj _ _).mpr h2

theorem lengthSet_congr {V W : ℕ} {G : Adj V} {H : Adj W}
    (hacG : IsAcyclicNet G) (hacH : IsAcyclicNet H) (e : Vert V ≃ Vert W)
    (he0 : e none = none) (hadj : ∀ u v, G u v ↔ H (e u) (e v)) (y : Vert V) :
    lengthSet G y = lengthSet H (e y) := by
  apply Finset.ext
  intro k
  classical
  unfold lengthSet
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨-, hPk⟩
    have hPW := (isPath_congr e he0 hadj y k).mp hPk
    have hle := pathLengthLeCard hacH hPW
    exact ⟨Nat.lt_succ_of_le hle, hPW⟩
  · rintro ⟨-, hPk'⟩
    have hPG := (isPath_congr e he0 hadj y k).mpr hPk'
    have hle := pathLengthLeCard hacG hPG
    exact ⟨Nat.lt_succ_of_le hle, hPG⟩

theorem height_congr {V W : ℕ} {G : Adj V} {H : Adj W}
    (hacG : IsAcyclicNet G) (hacH : IsAcyclicNet H) (e : Vert V ≃ Vert W)
    (he0 : e none = none) (hadj : ∀ u v, G u v ↔ H (e u) (e v)) (y : Vert V)
    (pm : PathMode) : heightByMode G y pm = heightByMode H (e y) pm := by
  have hL := lengthSet_congr hacG hacH e he0 hadj y
  cases pm <;> simp only [heightByMode, heightMax, heightMin, hL]

theorem outdeg_congr {V W : ℕ} {G : Adj V} {H : Adj W} (e : Vert V ≃ Vert W)
    (hadj : ∀ u v, G u v ↔ H (e u) (e v)) (y : Vert V) :
    outdeg H (e y) = outdeg G y := by
  unfold outdeg
  apply Nat.card_congr
  refine Equiv.mk (fun w => ⟨e.symm w.val, ?_⟩) (fun v => ⟨e v.val, ?_⟩) ?_ ?_
  · have h2 : H (e y) (e (e.symm w.val)) := by
      rw [Equiv.apply_symm_apply]
      exact w.2
    exact (hadj y (e.symm w.val)).mpr h2
  · exact (hadj y v.val).mp v.2
  · intro w
    apply Subtype.ext
    change e (e.symm w.val) = w.val
    exact Equiv.apply_symm_apply e w.val
  · intro v
    apply Subtype.ext
    change e.symm (e v.val) = v.val
    exact Equiv.symm_apply_apply e v.val

noncomputable def presSackin {kind : GalledKind} {n : ℕ} (p : Presentation kind n)
    (pm : PathMode) : ℕ :=
  ∑ x ∈ leafFinset p.val.2.1, heightByMode p.val.2.1 x pm

theorem presSackin_invariant {V W : ℕ} {G : Adj V} {H : Adj W}
    (hacG : IsAcyclicNet G) (hacH : IsAcyclicNet H) (e : Vert V ≃ Vert W)
    (he0 : e none = none) (hadj : ∀ u v, G u v ↔ H (e u) (e v)) (pm : PathMode) :
    (∑ x ∈ leafFinset G, heightByMode G x pm) =
      ∑ x ∈ leafFinset H, heightByMode H x pm := by
  have himg : leafFinset H = (leafFinset G).image e := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have hx' : outdeg H x = 0 := (Finset.mem_filter.mp hx).2
      have hoc := outdeg_congr e hadj (e.symm x)
      rw [Equiv.apply_symm_apply] at hoc
      exact Finset.mem_image.mpr ⟨e.symm x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoc.symm.trans hx'⟩,
        Equiv.apply_symm_apply e x⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy' : outdeg G y = 0 := (Finset.mem_filter.mp hy).2
      have hoc := outdeg_congr e hadj y
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoc.trans hy'⟩
  have hInj : Set.InjOn e ↑(leafFinset G) := fun y _ z _ h => e.injective h
  rw [himg, Finset.sum_image hInj]
  apply Finset.sum_congr rfl
  intro y _
  exact height_congr hacG hacH e he0 hadj y pm

theorem acyclic_of_classPred {kind : GalledKind} {V : ℕ} {G : Adj V}
    (h : ClassPred kind V G) : IsAcyclicNet G := by
  cases kind <;> simp_all only [ClassPred, IsSimplex, IsNormal, IsGalledTree,
    IsPhyloNetwork]

theorem presSackin_resp {kind : GalledKind} {lab : LabelMode} {n : ℕ}
    (p q : Presentation kind n) (h : (netSetoid kind lab n).r p q) (pm : PathMode) :
    presSackin p pm = presSackin q pm := by
  cases lab
  · obtain ⟨e, he0, -, hadj⟩ := h
    exact presSackin_invariant (acyclic_of_classPred p.2.1)
      (acyclic_of_classPred q.2.1) e he0 hadj pm
  · obtain ⟨e, he0, hadj⟩ := h
    exact presSackin_invariant (acyclic_of_classPred p.2.1)
      (acyclic_of_classPred q.2.1) e he0 hadj pm

noncomputable def sackin {kind : GalledKind} {lab : LabelMode} {n : ℕ}
    (x : NetClass kind lab n) (pm : PathMode) : ℕ :=
  Quotient.liftOn x (fun p => presSackin p pm) (fun p q h => presSackin_resp p q h pm)

noncomputable def normalCR (ρ τ : ℝ) : ℝ :=
  Real.sqrt (ρ / (2 * (1 + 3 * τ / (1 - τ) ^ 4)))

noncomputable def normalCRp (ρ τ : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * ρ * (1 + 3 * τ / (1 - τ) ^ 4)))

noncomputable def normalS (τ CR : ℝ) : ℝ :=
  τ * (2 * τ ^ 5 - 4 * τ ^ 4 - 2 * τ ^ 3 + 5 * τ ^ 2 + τ + 2) /
    (2 * (1 + τ) ^ 3 * (1 - τ) ^ 4 *
      (6 * CR / (1 - τ) - τ * (6 * CR * τ ^ 2 - 10 * CR * τ + 3 * CR) / (1 - τ) ^ 3 +
        2 * CR / τ))

noncomputable def valSpec (kind : GalledKind) (lab : LabelMode) (pm : PathMode)
    (ρ τ μ : ℝ) : Prop :=
  match kind, lab, pm with
  | .general, .labeled, .longest => μ = 47 / 32 + 39 * Real.sqrt 17 / 544
  | .general, .labeled, .shortest => μ = 49 / 32 - 7 * Real.sqrt 17 / 544
  | .simplex, .labeled, .longest => μ = Real.sqrt ((2 + Real.sqrt 2) / 2)
  | .simplex, .labeled, .shortest => μ = Real.sqrt ((2 + Real.sqrt 2) / 2)
  | .normal, .labeled, .longest =>
      μ = ρ * normalCRp ρ τ * normalS τ (normalCR ρ τ) / normalCR ρ τ
  | .normal, .labeled, .shortest => |μ - 0.60628| < 5e-6
  | .general, .unlabeled, .longest => |μ - 1.70991| < 5e-6
  | .general, .unlabeled, .shortest => |μ - 1.43507| < 5e-6
  | .simplex, .unlabeled, .longest => |μ - 1.25148| < 5e-6
  | .simplex, .unlabeled, .shortest => |μ - 1.25148| < 5e-6
  | .normal, .unlabeled, .longest => |μ - 1.12554| < 5e-6
  | .normal, .unlabeled, .shortest => |μ - 1.06326| < 5e-6

noncomputable def classMean {kind : GalledKind} {lab : LabelMode} {n : ℕ}
    (E : Finset (NetClass kind lab n)) (pm : PathMode) : ℝ :=
  (∑ x ∈ E, (sackin x pm : ℝ)) / (E.card : ℝ)

noncomputable def classLaw {kind : GalledKind} {lab : LabelMode} {n : ℕ}
    (E : Finset (NetClass kind lab n)) (pm : PathMode) (μ : ℝ) : Measure ℝ :=
  (E.card : ℝ≥0∞)⁻¹ • ∑ x ∈ E,
    Measure.dirac ((sackin x pm : ℝ) / (μ * (n : ℝ) ^ (3 / 2 : ℝ)))

/-- **Airy limit law of the Sackin indices of random galled trees.** In every case — general,
simplex and normal galled trees, with labeled or unlabeled leaves, using longest or shortest
root-to-leaf paths — there are constants `μ > 0`, one per case, such that the mean Sackin
index of a network drawn uniformly from its class with `n` leaves satisfies
`E S_n ~ √π μ n^{3/2}` as `n → ∞`, and the normalized index `S_n / (μ n^{3/2})` converges
weakly and with all moments to the Airy distribution `S`, characterized by
`E S^m = 2√π / Γ((3m-1)/2) · Ω_m` for `m ≥ 1`, where `Ω_1 = 1/2` and
`Ω_m = m(3m-4)/2 · Ω_{m-1} + 1/2 · Σ_{ℓ=1}^{m-1} C(m,ℓ) Ω_ℓ Ω_{m-ℓ}` for `m ≥ 2`
(so `E S = √π`). All twelve constants are stated formally in `valSpec`: labeled galled trees
`μ = 47/32 + 39√17/544 ≈ 1.76434` (longest) and `μ = 49/32 − 7√17/544 ≈ 1.47820` (shortest);
labeled simplex galled trees `μ = √((2+√2)/2) ≈ 1.30656` (both); labeled normal galled trees
`μ = ρ * normalCRp ρ τ * normalS τ (normalCR ρ τ) / normalCR ρ τ ≈ 0.64342` (longest) and
`|μ − 0.60628| < 5e-6` (shortest); unlabeled galled trees `|μ − 1.70991| < 5e-6` (longest) and
`|μ − 1.43507| < 5e-6` (shortest); unlabeled simplex galled trees `|μ − 1.25148| < 5e-6` (both);
unlabeled normal galled trees `|μ − 1.12554| < 5e-6` (longest) and `|μ − 1.06326| < 5e-6`
(shortest). The interval bounds match the source Tables 1–2 at the page's precision. The
unlabeled simplex longest-path and shortest-path constants are equal.

Following the source's symbolic specification, a gall may start at the root, including galled
trees with a root inside the gall: `IsGall` allows its top node to be `none` or a tree node.
Both side paths are nontrivial since the top differs from the reticulation node. Weak
convergence is encoded against bounded continuous test functions. Uniform sampling is over the
complete finite-class enumeration `E`. The pair `(ρ, τ)` is the dominant singularity data
for labeled normal galled trees from the source §5.2. The source's display of its Theorem 2
omits the factor `n^{3/2}` in the normalization; the statement here follows the proved
proposition in its §4.

Sources: Michael Fuchs and Bernhard Gittenberger, "Sackin indices for labeled and unlabeled
classes of galled trees", Journal of Mathematical Biology 90 (2025), 42,
https://doi.org/10.1007/s00285-025-02205-0; arXiv:2407.13892,
https://doi.org/10.48550/arXiv.2407.13892, Definitions 1–5 and Theorems 1–2 with Tables 1–2.
Airy moments and uniqueness: P. Flajolet and G. Louchard, "Analytic variations on the Airy
distribution", Algorithmica 31 (2001), 361–377. -/
public theorem_wanted galledTree_sackin_airyLimit
    (E : ∀ kind lab n, Finset (NetClass kind lab n))
    (hmem : ∀ kind lab n (x : NetClass kind lab n), x ∈ E kind lab n)
    (airy : Measure ℝ) [IsProbabilityMeasure airy]
    (Ω : ℕ → ℝ) (hΩ1 : Ω 1 = 1 / 2)
    (hΩrec : ∀ m : ℕ, 2 ≤ m → Ω m =
      ((m : ℝ) * (3 * (m : ℝ) - 4) / 2) * Ω (m - 1) +
      (1 / 2) * ∑ ℓ ∈ Finset.Icc 1 (m - 1), (m.choose ℓ : ℝ) * Ω ℓ * Ω (m - ℓ))
    (h_airy : ∀ m : ℕ, 1 ≤ m → ∫ x, (x ^ m : ℝ) ∂airy =
      2 * Real.sqrt Real.pi / Real.Gamma ((3 * (m : ℝ) - 1) / 2) * Ω m)
    (ρ τ : ℝ)
    (hρτ1 : τ = ρ + τ ^ 2 / 2 + τ / 2 * (τ / (1 - τ)) ^ 2)
    (hρτ2 : 1 = τ + (1 / 2) * (τ / (1 - τ)) ^ 2 + τ ^ 2 / (1 - τ) ^ 3)
    (hρτ : 0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧ τ < 1) :
    ∃ μ : GalledKind → LabelMode → PathMode → ℝ,
      (∀ kind lab pm, 0 < μ kind lab pm ∧ valSpec kind lab pm ρ τ (μ kind lab pm) ∧
        (fun n : ℕ => classMean (E kind lab n) pm) ~[atTop]
          (fun n : ℕ => Real.sqrt Real.pi * μ kind lab pm * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
        (∀ f : ℝ → ℝ, Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
          Tendsto (fun n : ℕ => ∫ x, f x ∂(classLaw (E kind lab n) pm (μ kind lab pm)))
            atTop (𝓝 (∫ x, f x ∂airy))) ∧
        ∀ m : ℕ, 1 ≤ m → Tendsto
          (fun n : ℕ => ∫ x, (x ^ m : ℝ) ∂(classLaw (E kind lab n) pm (μ kind lab pm)))
          atTop (𝓝 (2 * Real.sqrt Real.pi / Real.Gamma ((3 * (m : ℝ) - 1) / 2) * Ω m))) ∧
      μ GalledKind.simplex LabelMode.unlabeled PathMode.longest =
        μ GalledKind.simplex LabelMode.unlabeled PathMode.shortest

end WantedExt.Biology.GalledTreeSackinAiryWanted
