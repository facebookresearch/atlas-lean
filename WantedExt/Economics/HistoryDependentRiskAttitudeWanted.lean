/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace WantedExt.Economics.HistoryDependentRiskAttitudeWanted

open Convexity

inductive Surprise | elation | disappointment deriving DecidableEq

abbrev History := List Surprise

abbrev OneLottery (w b : ℝ) :=
  { p : StdSimplex ℝ ℝ // ∀ x ∈ p.weights.support, x ∈ Set.Icc w b }

def lotteryExpect (w b : ℝ) (g : ℝ → ℝ) (p : OneLottery w b) : ℝ :=
  p.val.weights.sum (fun x a => a * g x)

instance (w b : ℝ) : TopologicalSpace (OneLottery w b) :=
  TopologicalSpace.generateFrom
    { s : Set (OneLottery w b) |
      ∃ (g : ℝ → ℝ) (_ : Continuous g) (U : Set ℝ) (_ : IsOpen U),
        s = { p | lotteryExpect w b g p ∈ U } }

def diracLottery (w b : ℝ) (x : ℝ) (hx : x ∈ Set.Icc w b) : OneLottery w b :=
  ⟨StdSimplex.single x, fun y hy => by
    have hsupp : (StdSimplex.single x (R := ℝ) (X := ℝ)).weights.support = {x} :=
      StdSimplex.support_weights_eq_singleton.mpr rfl
    rw [hsupp] at hy
    simp only [Finset.mem_singleton] at hy
    rw [hy]
    exact hx⟩

theorem lotteryExpect_dirac (w b : ℝ) (g : ℝ → ℝ) (x : ℝ) (hx : x ∈ Set.Icc w b) :
    lotteryExpect w b g (diracLottery w b x hx) = g x := by
  have hsingle : (StdSimplex.single x (R := ℝ) (X := ℝ)).weights =
      Finsupp.single x (1 : ℝ) := rfl
  simp only [lotteryExpect, diracLottery, hsingle,
    Finsupp.sum_single_index (a := x) (b := 1) (h := fun x a => a * g x) (by simp),
    one_mul]

theorem continuous_diracLottery (w b : ℝ) :
    Continuous fun x : Set.Icc w b => diracLottery w b x x.property := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s ⟨g, hg, U, hU, rfl⟩
  have hpre : (fun x : Set.Icc w b => diracLottery w b x x.property) ⁻¹'
      { p | lotteryExpect w b g p ∈ U } = { x | g x.val ∈ U } := by
    ext x
    simp [lotteryExpect_dirac]
  rw [hpre]
  exact hU.preimage (hg.comp continuous_subtype_val)

def lotteryMix (w b : ℝ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (p q : OneLottery w b) : OneLottery w b :=
  ⟨convexCombPair α (1 - α) h0 (sub_nonneg.mpr h1) (by ring) p.val q.val, by
    intro y hy
    rw [StdSimplex.weights_convexCombPair] at hy
    have hsub : (α • p.val.weights + (1 - α) • q.val.weights).support ⊆
        p.val.weights.support ∪ q.val.weights.support :=
      Finset.Subset.trans Finsupp.support_add
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    have hymem := hsub hy
    simp only [Finset.mem_union] at hymem
    rcases hymem with h | h
    · exact p.property y h
    · exact q.property y h⟩

open Classical in
def lotteryCDF (w b : ℝ) (p : OneLottery w b) (t : ℝ) : ℝ :=
  p.val.weights.sum (fun x a => a * (if x ≤ t then (1 : ℝ) else 0))

def FirstOrderDominates (w b : ℝ) (p q : OneLottery w b) : Prop :=
  ∀ t : ℝ, lotteryCDF w b p t ≤ lotteryCDF w b q t

theorem lotteryCDF_nonneg (w b : ℝ) (p : OneLottery w b) (t : ℝ) :
    0 ≤ lotteryCDF w b p t := by
  classical
  unfold lotteryCDF
  apply Finsupp.sum_nonneg
  intro x _
  apply mul_nonneg (p.val.weights_nonneg x)
  split_ifs <;> simp

theorem lotteryCDF_le_one (w b : ℝ) (p : OneLottery w b) (t : ℝ) :
    lotteryCDF w b p t ≤ 1 := by
  classical
  have hle : p.val.weights.sum (fun x a => a * (if x ≤ t then (1 : ℝ) else 0)) ≤
      p.val.weights.sum (fun _ a => a) := by
    apply Finsupp.sum_le_sum
    intro x _
    split_ifs with h
    · simp
    · simp [p.val.weights_nonneg x]
  rw [p.val.total] at hle
  exact hle

theorem lotteryCDF_dirac (w b : ℝ) (x : ℝ) (hx : x ∈ Set.Icc w b) (t : ℝ) :
    lotteryCDF w b (diracLottery w b x hx) t = (if x ≤ t then (1 : ℝ) else 0) := by
  classical
  have hsingle : (StdSimplex.single x (R := ℝ) (X := ℝ)).weights =
      Finsupp.single x (1 : ℝ) := rfl
  simp only [lotteryCDF, diracLottery, hsingle,
    Finsupp.sum_single_index (a := x) (b := 1)
      (h := fun x a => a * (if x ≤ t then (1 : ℝ) else 0)) (by simp), one_mul]

theorem fosd_dirac (w b : ℝ) (x y : ℝ) (hx : x ∈ Set.Icc w b)
    (hy : y ∈ Set.Icc w b) (hle : x ≤ y) :
    FirstOrderDominates w b (diracLottery w b y hy) (diracLottery w b x hx) := by
  classical
  intro t
  rw [lotteryCDF_dirac, lotteryCDF_dirac]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hle.trans h1) h2
  · exact zero_le_one
  · exact le_rfl

theorem fosd_dirac_of_mem (w b : ℝ) (hwb : w ≤ b) (p : OneLottery w b) :
    FirstOrderDominates w b p (diracLottery w b w ⟨le_rfl, hwb⟩) := by
  classical
  intro t
  rw [lotteryCDF_dirac]
  by_cases h : w ≤ t
  · rw [ite_eq_left h]
    exact lotteryCDF_le_one w b p t
  · rw [ite_eq_right h]
    have hzero : lotteryCDF w b p t = 0 := by
      unfold lotteryCDF
      apply Finset.sum_eq_zero
      intro x hx
      have hxw : w ≤ x := (Set.mem_Icc.mp (p.property x hx)).1
      have hxt : ¬ x ≤ t := fun hxt => h (hxw.trans hxt)
      simp [hxt]
    rw [hzero]

theorem fosd_of_mem_dirac (w b : ℝ) (hwb : w ≤ b) (p : OneLottery w b) :
    FirstOrderDominates w b (diracLottery w b b ⟨hwb, le_rfl⟩) p := by
  classical
  intro t
  rw [lotteryCDF_dirac]
  by_cases h : b ≤ t
  · rw [ite_eq_left h]
    have hone : lotteryCDF w b p t = 1 := by
      unfold lotteryCDF
      have hcong : p.val.weights.sum (fun x a => a * (if x ≤ t then (1 : ℝ) else 0)) =
          p.val.weights.sum (fun _ a => a) := by
        apply Finsupp.sum_congr
        intro x hx
        have hxb : x ≤ b := (Set.mem_Icc.mp (p.property x hx)).2
        simp [hxb.trans h]
      rw [hcong, p.val.total]
    rw [hone]
  · rw [ite_eq_right h]
    exact lotteryCDF_nonneg w b p t

def StrictFOSDMonotone (w b : ℝ) (V : OneLottery w b → ℝ) : Prop :=
  ∀ p q : OneLottery w b, FirstOrderDominates w b p q → p ≠ q → V p > V q

def Betweenness (w b : ℝ) (V : OneLottery w b → ℝ) : Prop :=
  ∀ p q : OneLottery w b, V p = V q →
    ∀ (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1), V (lotteryMix w b α h0 h1 p q) = V p

def IsOneNondegenerate (w b : ℝ) (p : OneLottery w b) : Prop :=
  p.val.weights.support.card ≠ 1

theorem existsUnique_certaintyEquiv (w b : ℝ) (hwb : w ≤ b)
    (V : OneLottery w b → ℝ) (hcont : Continuous V)
    (hmono : StrictFOSDMonotone w b V) (p : OneLottery w b) :
    ∃! x : { x : ℝ // x ∈ Set.Icc w b },
      V (diracLottery w b x.val x.property) = V p := by
  classical
  have hstrict : StrictMono
      (fun x : Set.Icc w b => V (diracLottery w b x x.property)) := by
    intro x y hxy
    have hle : x.val ≤ y.val := le_of_lt hxy
    have hne : diracLottery w b x.val x.property ≠
        diracLottery w b y.val y.property := by
      intro heq
      have hsing : StdSimplex.single (R := ℝ) (X := ℝ) x.val =
          StdSimplex.single (R := ℝ) (X := ℝ) y.val :=
        congrArg Subtype.val heq
      have hval : x.val = y.val := StdSimplex.single_injective hsing
      exact hxy.ne (Subtype.ext hval)
    exact hmono _ _ (fosd_dirac w b x.val y.val x.property y.property hle) (Ne.symm hne)
  set c : ℝ → ℝ := fun x => max w (min x b) with hc
  have hcmem : ∀ x : ℝ, c x ∈ Set.Icc w b := by
    intro x
    refine Set.mem_Icc.mpr ⟨le_max_left w (min x b), max_le hwb (min_le_right x b)⟩
  have hcIcc : ∀ x : ℝ, x ∈ Set.Icc w b → c x = x := by
    intro x hx
    obtain ⟨hxw, hxb⟩ := Set.mem_Icc.mp hx
    rw [hc]
    change max w (min x b) = x
    rw [min_eq_left hxb, max_eq_right hxw]
  have hccont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  set G : ℝ → ℝ := fun x => V (diracLottery w b (c x) (hcmem x)) with hG
  have hGcont : Continuous G := by
    have hsub : Continuous (fun x : ℝ => (⟨c x, hcmem x⟩ : Set.Icc w b)) :=
      hccont.subtype_mk _
    exact hcont.comp ((continuous_diracLottery w b).comp hsub)
  have hcw : c w = w := by
    rw [hc]
    change max w (min w b) = w
    rw [min_eq_left hwb]
    exact max_eq_left le_rfl
  have hcb : c b = b := by
    rw [hc]
    change max w (min b b) = b
    rw [min_eq_left le_rfl]
    exact max_eq_right hwb
  have hGw : G w = V (diracLottery w b w ⟨le_rfl, hwb⟩) := by simp [hG, hcw]
  have hGb : G b = V (diracLottery w b b ⟨hwb, le_rfl⟩) := by simp [hG, hcb]
  have hVp_mem : V p ∈ Set.Icc (G w) (G b) := by
    rw [hGw, hGb]
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · by_cases heq : p = diracLottery w b w ⟨le_rfl, hwb⟩
      · rw [heq]
      · exact (hmono p _ (fosd_dirac_of_mem w b hwb p) heq).le
    · by_cases heq : p = diracLottery w b b ⟨hwb, le_rfl⟩
      · rw [heq]
      · exact (hmono _ p (fosd_of_mem_dirac w b hwb p) (Ne.symm heq)).le
  obtain ⟨cval, hc_mem, hc_eq⟩ := intermediate_value_Icc hwb hGcont.continuousOn hVp_mem
  have hcc : c cval = cval := hcIcc cval hc_mem
  have hc_eq' : V (diracLottery w b cval hc_mem) = V p := by
    have htmp := hc_eq
    simp only [hG, hcc] at htmp
    exact htmp
  refine ⟨⟨cval, hc_mem⟩, hc_eq', ?_⟩
  intro y₂ h2
  exact hstrict.injective (h2.trans hc_eq'.symm)

def certaintyEquiv (w b : ℝ) (hwb : w ≤ b) (V : OneLottery w b → ℝ)
    (hcont : Continuous V) (hmono : StrictFOSDMonotone w b V)
    (p : OneLottery w b) : { x : ℝ // x ∈ Set.Icc w b } :=
  Classical.choose (existsUnique_certaintyEquiv w b hwb V hcont hmono p).exists

theorem certaintyEquiv_spec (w b : ℝ) (hwb : w ≤ b) (V : OneLottery w b → ℝ)
    (hcont : Continuous V) (hmono : StrictFOSDMonotone w b V)
    (p : OneLottery w b) :
    V (diracLottery w b (certaintyEquiv w b hwb V hcont hmono p).val
      (certaintyEquiv w b hwb V hcont hmono p).property) = V p :=
  Classical.choose_spec
    (existsUnique_certaintyEquiv w b hwb V hcont hmono p).exists

theorem certaintyEquiv_unique (w b : ℝ) (hwb : w ≤ b) (V : OneLottery w b → ℝ)
    (hcont : Continuous V) (hmono : StrictFOSDMonotone w b V)
    (p : OneLottery w b) (x : ℝ) (hx : x ∈ Set.Icc w b)
    (heq : V (diracLottery w b x hx) = V p) :
    x = (certaintyEquiv w b hwb V hcont hmono p).val := by
  have hex := (existsUnique_certaintyEquiv w b hwb V hcont hmono p).exists
  have hsub : (⟨x, hx⟩ : { x : ℝ // x ∈ Set.Icc w b }) =
      certaintyEquiv w b hwb V hcont hmono p :=
    (existsUnique_certaintyEquiv w b hwb V hcont hmono p).unique
      (y₁ := (⟨x, hx⟩ : { x : ℝ // x ∈ Set.Icc w b }))
      (y₂ := Classical.choose hex) heq (Classical.choose_spec hex)
  exact congrArg Subtype.val hsub

def StageLottery (w b : ℝ) : ℕ → Type
  | 0 => OneLottery w b
  | Nat.succ n => StdSimplex ℝ (StageLottery w b n)

inductive SubPath (w b : ℝ) : (s m : ℕ) → StageLottery w b m → StageLottery w b s → Type
  | root (m : ℕ) (p : StageLottery w b m) : SubPath w b m m p p
  | step {n m : ℕ} {pTop : StageLottery w b m} {q : StageLottery w b (Nat.succ n)}
    (c : SubPath w b (Nat.succ n) m pTop q) (r : StageLottery w b n)
    (h : r ∈ q.weights.support) : SubPath w b n m pTop r

def IsDegenerateTo {w b : ℝ} {n : ℕ} (q : StageLottery w b (Nat.succ n))
    (r : StageLottery w b n) : Prop :=
  q.weights r = 1

def IsNondegenerate {w b : ℝ} {n : ℕ} (q : StageLottery w b (Nat.succ n)) : Prop :=
  ∀ r : StageLottery w b n, q.weights r ≠ 1

structure HistoryAssignment (w b : ℝ) (m : ℕ) where
  assign : ∀ (pTop : StageLottery w b m) (s : ℕ) (v : StageLottery w b s)
    (_c : SubPath w b s m pTop v), History
  root_eq : ∀ (pTop : StageLottery w b m),
    assign pTop m pTop (SubPath.root m pTop) = []
  extension : ∀ (pTop : StageLottery w b m) (n : ℕ) (q : StageLottery w b (Nat.succ n))
    (c : SubPath w b (Nat.succ n) m pTop q) (r : StageLottery w b n)
    (h : r ∈ q.weights.support),
    (IsNondegenerate q →
      assign pTop n r (SubPath.step c r h) =
        assign pTop (Nat.succ n) q c ++ [Surprise.elation] ∨
      assign pTop n r (SubPath.step c r h) =
        assign pTop (Nat.succ n) q c ++ [Surprise.disappointment]) ∧
    (IsDegenerateTo q r →
      assign pTop n r (SubPath.step c r h) = assign pTop (Nat.succ n) q c)
  mem : ∀ (pTop : StageLottery w b m) (s : ℕ) (v : StageLottery w b s)
    (c : SubPath w b s m pTop v), (assign pTop s v c).length ≤ m

open Classical in
def reducedLottery (w b : ℝ) {n : ℕ}
    {q : StageLottery w b (Nat.succ n)}
    (f : ∀ r : StageLottery w b n, r ∈ q.weights.support → { x : ℝ // x ∈ Set.Icc w b }) :
    OneLottery w b :=
  ⟨{ weights :=
        q.weights.support.sum (fun r =>
          dite (r ∈ q.weights.support)
            (fun h => Finsupp.single (f r h).val (q.weights r))
            (fun _ => 0)),
      nonneg := by
        apply Finset.sum_nonneg
        intro r _
        by_cases hr : r ∈ q.weights.support
        · simp only [dite_eq_left hr]
          rw [Finsupp.single_nonneg]
          exact q.weights_nonneg r
        · simp only [dite_eq_right hr]
          exact le_rfl,
      total := by
        have h1 := Finsupp.sum_finsetSum
          (fun r => dite (r ∈ q.weights.support)
            (fun h => Finsupp.single (f r h).val (q.weights r)) (fun _ => 0))
          q.weights.support (fun _ v => v) (fun a => rfl) (fun a m₁ m₂ => rfl)
        have h2 : ∀ r ∈ q.weights.support,
            (dite (r ∈ q.weights.support)
              (fun h => Finsupp.single (f r h).val (q.weights r)) (fun _ => 0)).sum
              (fun _ v => v) = q.weights r := by
          intro r hr
          simp only [dite_eq_left hr]
          exact Finsupp.sum_single_index (a := (f r hr).val) (b := q.weights r)
            (h := fun _ v => v) rfl
        have h3 : (∑ r ∈ q.weights.support,
              (dite (r ∈ q.weights.support)
                (fun h => Finsupp.single (f r h).val (q.weights r)) (fun _ => 0)).sum
                (fun _ v => v)) = q.weights.support.sum (fun r => q.weights r) :=
          Finset.sum_congr rfl h2
        have h4 : q.weights.support.sum (fun r => q.weights r) =
            q.weights.sum (fun _ v => v) :=
          (Finsupp.sum_of_support_subset q.weights Finset.Subset.rfl
            (fun _ v => v) (fun i _ => rfl)).symm
        calc (q.weights.support.sum (fun r => dite (r ∈ q.weights.support)
                (fun h => Finsupp.single (f r h).val (q.weights r)) (fun _ => 0))).sum
                (fun _ v => v)
            = (∑ r ∈ q.weights.support, (dite (r ∈ q.weights.support)
              (fun h => Finsupp.single (f r h).val (q.weights r)) (fun _ => 0)).sum
              (fun _ v => v)) := h1
          _ = q.weights.support.sum (fun r => q.weights r) := h3
          _ = q.weights.sum (fun _ v => v) := h4
          _ = 1 := q.total },
    by
      intro y hy
      have hy' : y ∈ (∑ c ∈ q.weights.support, dite (c ∈ q.weights.support)
          (fun h => Finsupp.single (f c h).val (q.weights c)) (fun _ => 0)).support := hy
      obtain ⟨r, hrs, hyr⟩ := Finsupp.mem_support_finsetSum y hy'
      simp only [dite_eq_left hrs] at hyr
      have hsub := Finsupp.support_single_subset
        (a := (f r hrs).val) (b := q.weights r)
      have hyy : y ∈ ({(f r hrs).val} : Finset ℝ) := hsub hyr
      simp only [Finset.mem_singleton] at hyy
      rw [hyy]
      exact (f r hrs).property⟩

def recCertaintyEquiv (w b : ℝ) (hwb : w ≤ b) (m : ℕ)
    (V : History → OneLottery w b → ℝ)
    (hV : ∀ h : History, h.length ≤ m → Continuous (V h) ∧ StrictFOSDMonotone w b (V h))
    (A : HistoryAssignment w b m) (pTop : StageLottery w b m) :
    ∀ (s : ℕ) (v : StageLottery w b s) (_c : SubPath w b s m pTop v),
      { x : ℝ // x ∈ Set.Icc w b }
  | 0, v, c =>
    certaintyEquiv w b hwb (V (A.assign pTop 0 v c))
      (hV (A.assign pTop 0 v c) (A.mem pTop 0 v c)).1
      (hV (A.assign pTop 0 v c) (A.mem pTop 0 v c)).2 v
  | Nat.succ n, v, c =>
    certaintyEquiv w b hwb (V (A.assign pTop (Nat.succ n) v c))
      (hV (A.assign pTop (Nat.succ n) v c) (A.mem pTop (Nat.succ n) v c)).1
      (hV (A.assign pTop (Nat.succ n) v c) (A.mem pTop (Nat.succ n) v c)).2
      (reducedLottery w b (n := n) (q := v) (fun r hr =>
        recCertaintyEquiv w b hwb m V hV A pTop n r (SubPath.step c r hr)))

def hdraUtility (w b : ℝ) (hwb : w ≤ b) (m : ℕ)
    (V : History → OneLottery w b → ℝ)
    (hV : ∀ h : History, h.length ≤ m → Continuous (V h) ∧ StrictFOSDMonotone w b (V h))
    (A : HistoryAssignment w b m) (pTop : StageLottery w b m) : ℝ :=
  (recCertaintyEquiv w b hwb m V hV A pTop m pTop (SubPath.root m pTop)).val

def IsThresholdRule (w b : ℝ) (m : ℕ) (τ : History → OneLottery w b → ℝ) : Prop :=
  ∀ h : History, h.length < m →
    Continuous (τ h) ∧ StrictFOSDMonotone w b (τ h) ∧ Betweenness w b (τ h) ∧
    (∀ p : OneLottery w b, τ h p ∈ Set.Icc w b) ∧
    ∀ x : ℝ, ∀ hx : x ∈ Set.Icc w b, τ h (diracLottery w b x hx) = x

def IsExogenousThreshold (w b : ℝ) (hwb : w ≤ b) (m : ℕ)
    (τ : History → OneLottery w b → ℝ) : Prop :=
  ∃ f : OneLottery w b → ℝ, ∃ hcont : Continuous f,
    ∃ hmono : StrictFOSDMonotone w b f,
      Betweenness w b f ∧
      ∀ h : History, h.length < m → ∀ p : OneLottery w b,
        τ h p = (certaintyEquiv w b hwb f hcont hmono p).val

def IsEndogenousThreshold (w b : ℝ) (hwb : w ≤ b) (m : ℕ)
    (V : History → OneLottery w b → ℝ)
    (hV : ∀ h : History, h.length ≤ m → Continuous (V h) ∧ StrictFOSDMonotone w b (V h))
    (τ : History → OneLottery w b → ℝ) : Prop :=
  ∀ h : History, ∀ hh : h.length < m, ∀ p : OneLottery w b,
    τ h p = (certaintyEquiv w b hwb (V h) (hV h (le_of_lt hh)).1
      (hV h (le_of_lt hh)).2 p).val

def InternallyConsistent (w b : ℝ) (hwb : w ≤ b) (m : ℕ)
    (V : History → OneLottery w b → ℝ)
    (hV : ∀ h : History, h.length ≤ m → Continuous (V h) ∧ StrictFOSDMonotone w b (V h))
    (A : HistoryAssignment w b m) (τ : History → OneLottery w b → ℝ) : Prop :=
  ∀ (pTop : StageLottery w b m) (n : ℕ) (q : StageLottery w b (Nat.succ n))
    (c : SubPath w b (Nat.succ n) m pTop q) (h : History),
    A.assign pTop (Nat.succ n) q c = h → h.length < m →
    ∀ (r : StageLottery w b n) (hr : r ∈ q.weights.support),
      (A.assign pTop n r (SubPath.step c r hr) = h ++ [Surprise.elation] →
        (recCertaintyEquiv w b hwb m V hV A pTop n r
          (SubPath.step c r hr)).val ≥
        τ h (reducedLottery w b (n := n) (q := q) (fun r' hr' =>
          recCertaintyEquiv w b hwb m V hV A pTop n r' (SubPath.step c r' hr')))) ∧
      (A.assign pTop n r (SubPath.step c r hr) = h ++ [Surprise.disappointment] →
        (recCertaintyEquiv w b hwb m V hV A pTop n r
          (SubPath.step c r hr)).val <
        τ h (reducedLottery w b (n := n) (q := q) (fun r' hr' =>
          recCertaintyEquiv w b hwb m V hV A pTop n r' (SubPath.step c r' hr'))))

def StrictlyMoreRiskAverse (w b : ℝ) (Vh Vh' : OneLottery w b → ℝ) : Prop :=
  ∀ (x : ℝ) (hx : x ∈ Set.Icc w b) (p : OneLottery w b),
    IsOneNondegenerate w b p → Vh p ≥ Vh (diracLottery w b x hx) →
    Vh' p > Vh' (diracLottery w b x hx)

def RankedInRiskAversion (w b : ℝ) (m : ℕ) (V : History → OneLottery w b → ℝ) : Prop :=
  ∀ h h' : History, h.length ≤ m → h'.length ≤ m → h ≠ h' →
    StrictlyMoreRiskAverse w b (V h) (V h') ∨ StrictlyMoreRiskAverse w b (V h') (V h)

def HasReinforcementEffect (w b : ℝ) (m : ℕ) (V : History → OneLottery w b → ℝ) : Prop :=
  ∀ h : History, h.length + 1 ≤ m →
    StrictlyMoreRiskAverse w b (V (h ++ [Surprise.disappointment]))
      (V (h ++ [Surprise.elation]))

def HasPrimacyEffect (w b : ℝ) (m : ℕ) (V : History → OneLottery w b → ℝ) : Prop :=
  ∀ (h : History) (t : ℕ), h.length + 1 + t ≤ m →
    StrictlyMoreRiskAverse w b
      (V (h ++ [Surprise.disappointment] ++ List.replicate t Surprise.elation))
      (V (h ++ [Surprise.elation] ++ List.replicate t Surprise.disappointment))

/-- **History-dependent risk attitude exists iff reinforcement and primacy hold.**
Let `[w, b] ⊂ ℝ` be an interval of prizes with `w ≤ b`, and index lottery stages from
`0`, so a stage-`m` lottery with `1 ≤ m` is the paper's `T`-stage lottery for `T = m+1`.
One-stage lotteries are finitely supported probability distributions on `ℝ` supported in
`[w, b]`, with the initial topology with respect to expectations against continuous test
functions; a stage-`n+1` lottery is a finitely supported distribution over stage-`n`
lotteries. Histories are lists of elations and disappointments (`[]` is the root `0`),
valid when of length at most `m` and nonterminal when of length below `m`. A history
assignment labels every sublottery occurrence of every stage-`m` lottery with a valid
history, starting at `[]` and appending one surprise after each genuinely risky stage.
Each `V h` is continuous, strictly first-order-stochastically monotone and satisfies
betweenness; `CE` is its (unique) certainty equivalent and `RCE` the recursive certainty
equivalent folding `CE` up the lottery tree. A threshold rule assigns each nonterminal
history a continuous, strictly monotone, betweenness map into `[w, b]` fixing Dirac
masses; it is exogenous if every component is the certainty equivalent of one fixed
`f`, and endogenous if each component is that history's own `CE`. An assignment is
internally consistent when every elation- (respectively disappointment-) labelled
child has recursive certainty equivalent above (respectively below) the threshold
applied to the reduced lottery of recursive certainty equivalents. `V h` is strictly
more risk averse than `V h'` when every nondegenerate lottery it weakly prefers to a
sure prize is strictly preferred by `V h'`; `V` is ranked when any two distinct valid
histories compare, displays reinforcement when disappointment histories are strictly
more risk averse than elation histories, and displays primacy when early
disappointment outweighs early elation. Then, for `V` ranked in risk aversion and `τ`
an exogenous or endogenous threshold rule, some history assignment is internally
consistent (an HDRA representation exists) if and only if `V` displays the
reinforcement and primacy effects. The reinforcement and primacy quantifications carry
the explicit side conditions that the compared histories be valid; ranking is over
distinct histories and FOSD-monotonicity is strict, so certainty equivalents are
unique.

Source: D. Dillenberger and K. Rozen, "History-dependent risk attitude", Journal of
Economic Theory 157 (2015), 445–477, https://doi.org/10.1016/j.jet.2015.01.020,
Sections 2–3 (multi-stage lotteries, history assignments, recursive certainty
equivalents, threshold rules, Definitions 1–7, Theorem 1). -/
theorem_wanted historyDependentRiskAttitude_exists_iff_reinforcementAndPrimacy
    (w b : ℝ) (hwb : w ≤ b) (m : ℕ) (hm : 1 ≤ m)
    (V : History → OneLottery w b → ℝ)
    (hV : ∀ h : History, h.length ≤ m →
      Continuous (V h) ∧ StrictFOSDMonotone w b (V h) ∧ Betweenness w b (V h))
    (hRanked : RankedInRiskAversion w b m V)
    (τ : History → OneLottery w b → ℝ)
    (hτ : IsThresholdRule w b m τ)
    (hτex : IsExogenousThreshold w b hwb m τ ∨
      IsEndogenousThreshold w b hwb m V
        (fun h hh => ⟨(hV h hh).1, (hV h hh).2.1⟩) τ) :
    (∃ A : HistoryAssignment w b m,
      InternallyConsistent w b hwb m V
        (fun h hh => ⟨(hV h hh).1, (hV h hh).2.1⟩) A τ) ↔
    (HasReinforcementEffect w b m V ∧ HasPrimacyEffect w b m V)

end WantedExt.Economics.HistoryDependentRiskAttitudeWanted
