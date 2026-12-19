/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.LightProfinite.Sequence
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Positive indices and the extra point
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ

@[expose]
def label : ℕ ≃ L where
  toFun | 0 => ∞ | n+1 => (n : L)
  invFun := fun p => p.elim 0 Nat.succ
  left_inv n := by cases n <;> rfl
  right_inv p := by induction p using OnePoint.rec <;> rfl

lemma zero_read : label 0 = ∞ := rfl
lemma succ_read (n : ℕ) : label (n+1) = (n : L) := rfl

lemma pos_limit {A : Type*} {l : Filter A} {s : A → ℕ} {a : ℕ} (ha : 0 < a) :
    Tendsto (fun i => label (s i)) l (𝓝 (label a)) ↔ ∀ᶠ i in l, s i = a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [succ_read, OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure, tendsto_pure]
  exact eventually_congr (Eventually.of_forall fun i =>
    show label (s i) = label (n+1) ↔ _ from label.injective.eq_iff)

lemma zero_limit {A : Type*} {l : Filter A} {s : A → ℕ} :
    Tendsto (fun i => label (s i)) l (𝓝 (label 0)) ↔
      ∀ B : ℕ, ∀ᶠ i in l, s i = 0 ∨ B ≤ s i := by
  constructor
  · intro h B; let F : Set L := label '' (Ico 1 B)
    have cl : IsClosed F := ((Set.finite_Ico 1 B).image label).isClosed
    have no : label 0 ∉ F := by rintro ⟨n, hn, e⟩; exact (Nat.ne_of_gt hn.1) (label.injective e)
    filter_upwards [h (cl.isOpen_compl.mem_nhds no)] with i hi
    by_contra! bad; exact hi ⟨s i, ⟨by omega, bad.2⟩, rfl⟩
  · intro h; apply OnePoint.le_nhds_infty.mpr; intro K _ compact
    obtain ⟨B, hB⟩ := (isCompact_iff_finite.mp compact).bddAbove
    change ∀ᶠ i in l, label (s i) ∈ _
    filter_upwards [h (B+2)] with i hi
    cases eq : s i with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl ⟨n, fun hn => by have := hB hn; omega, rfl⟩

lemma escape {s : ℕ → ℕ} (h : ∀ k, k ≤ s k) : Tendsto (fun k => label (s k)) atTop (𝓝 (label 0)) :=
  zero_limit.mpr fun B => (eventually_ge_atTop B).mono fun k hk => Or.inr (hk.trans (h k))

@[expose]
def codeOp (op : ℕ → ℕ → ℕ) (p : L × L) : L := label (op (label.symm p.1) (label.symm p.2))

lemma code_read (op : ℕ → ℕ → ℕ) (a b : ℕ) : codeOp op (label a, label b) = label (op a b) := by
  simp [codeOp]

@[expose]
def finiteGraph (op : ℕ → ℕ → ℕ) : Set ((L × L) × L) :=
  {p | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = ((label a, label b), label (op a b))}

@[expose]
def Realized (op : ℕ → ℕ → ℕ) (a b c : ℕ) : Prop :=
  ∃ s t : ℕ → ℕ, (∀ k, 0 < s k ∧ 0 < t k) ∧
    Tendsto (fun k => label (s k)) atTop (𝓝 (label a)) ∧
    Tendsto (fun k => label (t k)) atTop (𝓝 (label b)) ∧
    Tendsto (fun k => label (op (s k) (t k))) atTop (𝓝 (label c))

/-- **Finite-input graph closure on a convergent sequence is equivalent to sequential realization.**
Give the positive integer labels the discrete topology and adjoin one point, denoted by label
zero, with cofinite neighborhoods. A triple lies in the closure of the positive-input graph
of a binary label operation exactly when a sequence of positive pairs converges to the inputs
and its outputs converge to the marked output.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, for context on the circle as a quotient group only.
The statement here is derived. -/
theorem graph_iff (op : ℕ → ℕ → ℕ) (a b c : ℕ) :
    ((label a, label b), label c) ∈ closure (finiteGraph op) ↔ Realized op a b c := by
  rw [mem_closure_iff_seq_limit]; constructor
  · rintro ⟨u, hu, lim⟩; choose s t hs ht eq using hu
    refine ⟨s, t, fun k => ⟨hs k, ht k⟩, ?_, ?_, ?_⟩
    · have proj := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp lim
      simpa only [show u = _ from funext eq, comp_def] using proj
    · have proj := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp lim
      simpa only [show u = _ from funext eq, comp_def] using proj
    · have proj := continuous_snd.continuousAt.tendsto.comp lim
      simpa only [show u = _ from funext eq, comp_def] using proj
  · rintro ⟨s, t, pos, ls, lt, lv⟩
    exact ⟨_, fun k => ⟨s k, t k, (pos k).1, (pos k).2, rfl⟩, (ls.prodMk_nhds lt).prodMk_nhds lv⟩

end Topology.IntegerCircleChabauty
