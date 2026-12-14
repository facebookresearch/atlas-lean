/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.OrderArcs
import Mathlib.Tactic

open Set Function TopologicalSpace Topology VietorisGrowth
open scoped unitInterval

namespace VietorisGrowthTest

local notation "K(" X ")" => NonemptyCompacts X
private noncomputable def left : K(ℝ) := {0}
private noncomputable def pair : K(ℝ) := ({0} : K(ℝ)) ⊔ {1}
private noncomputable def segment : K(ℝ) := ⟨⟨Icc 0 1, isCompact_Icc⟩, ⟨0, le_rfl, zero_le_one⟩⟩
private lemma jump : left < pair := by
  apply lt_of_le_not_ge le_sup_left; intro le
  exact one_ne_zero (le (show (1:ℝ) ∈ pair from Or.inr rfl))

-- The missing component is a real obstruction inside the upper set, but not to an
-- ambient path which may visit sets outside it. No compact set fits strictly between
-- these endpoints, so an unrestricted maximal chain containing them really has a jump.
example : (∃ p : Path left pair, ∀ t, p t = ({0} : K(ℝ)) ⊔ {t.val}) ∧
    (¬ ∃ p : Path left pair, ∀ t, p t ≤ pair) ∧
    ∃ c : Set K(ℝ), IsMaxChain (· ≤ ·) c ∧ left ∈ c ∧ pair ∈ c ∧
      ¬ ∃ M : K(ℝ), left < M ∧ M < pair := by
  let f : C(I, K(ℝ)) := ⟨fun t ↦ ({0} : K(ℝ)) ⊔ {t.val},
    continuous_const.sup (NonemptyCompacts.isometry_singleton.continuous.comp continuous_subtype_val)⟩
  have gap : ¬ ∃ M : K(ℝ), left < M ∧ M < pair := by
    rintro ⟨M, l, m⟩; obtain ⟨x, xm, nx⟩ := Set.exists_of_ssubset (show (left : Set ℝ) ⊂ M from l)
    have eq : x = 1 := (show x = 0 ∨ x = 1 from m.le xm).resolve_left nx
    apply m.not_ge; intro y hy; rcases hy with h | h
    · exact l.le h
    · exact (show y = 1 from h) ▸ (eq ▸ xm)
  refine ⟨⟨⟨f, by change _ ⊔ _ = _; simp [left], rfl⟩, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro bounded; have anc := (criterion jump).2.mp bounded
    obtain ⟨M, l, m, _⟩ := intermediate (A := left) le_rfl jump
      (fun x h ↦ ⟨x, h, mem_connectedComponentIn h⟩) anc
    exact gap ⟨M, l, m⟩
  · have chain : IsChain (· ≤ ·) ({left, pair} : Set K(ℝ)) := by
      intro x hx y hy ne; rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (ne rfl).elim
      · exact Or.inl ((show y = pair from hy) ▸ jump.le)
      · exact Or.inr ((show x = pair from hx) ▸ jump.le)
      · exact (ne ((show x = pair from hx).trans (show y = pair from hy).symm)).elim
    obtain ⟨c, m, sub⟩ := chain.exists_maxChain
    exact ⟨c, m, sub (by simp), sub (by simp), gap⟩

-- A connected upper endpoint does allow growth through continua even though an
-- unrestricted maximal chain between comparable sets can contain the above jump.
example : ∃ f : C(I, K(ℝ)), f 0 = left ∧ f 1 = segment ∧ StrictMono f ∧
    ∀ t, IsConnected (f t : Set ℝ) := by
  have lt : left < segment := by
    apply lt_of_le_not_ge (fun x hx ↦ (show x = 0 from hx) ▸ ⟨le_rfl, zero_le_one⟩)
    intro le; exact one_ne_zero (le (show (1:ℝ) ∈ segment from ⟨zero_le_one, le_rfl⟩))
  exact continuum_arc lt isPreconnected_singleton isPreconnected_Icc

-- Two disjoint copies of the interval. Starting with one point on each is enough,
-- but one point on just one copy is not. The same Whitney size clocks the entire arc.
local notation "Z" => Bool × I
private noncomputable def allCopies : K(Z) := ⟨⟨univ, isCompact_univ⟩, univ_nonempty⟩
private noncomputable def marks : K(Z) := ({(false, 0)} : K(Z)) ⊔ {(true, 0)}
example : (∃ w : C(K(Z), ℝ), ∃ f : C(I, K(Z)), f 0 = marks ∧ f 1 = allCopies ∧ StrictMono f ∧
      (∀ x, w {x} = 0) ∧ ∀ t : I, w (f t) = (1-t.val)*w marks + t.val*w allCopies) ∧
    ¬ anchored ({(false, 0)} : Set Z) allCopies := by
  let := metrizableSpaceMetric Bool
  have lt : marks < allCopies := lt_of_le_not_ge (fun _ _ ↦ trivial) (fun h ↦ by
    rcases (h (show (true, (1:I)) ∈ allCopies from trivial)) with l | r
    · exact (Ne.symm Bool.false_ne_true) (congrArg Prod.fst (show (true,(1:I)) = (false,0) from l))
    · exact one_ne_zero (congrArg Prod.snd (show (true, (1:I)) = (true, 0) from r)))
  have anc : anchored (marks : Set Z) allCopies := by
    intro ⟨b, t⟩ _; have con := isPreconnected_range (continuous_const.prodMk continuous_id :
      Continuous (fun v : I ↦ (b, v)))
    refine ⟨(b, 0), by cases b <;> simp [marks], ?_⟩
    exact con.subset_connectedComponentIn (mem_range_self t) (subset_univ _) (mem_range_self 0)
  have sep := (NonemptyCompacts.isCompact_subsets_of_isCompact allCopies.isCompact).isSeparable
  obtain ⟨w, sw, _, sing⟩ := whitney_size (Iic allCopies) sep
  obtain ⟨f, h₀, h₁, inc, levels⟩ := affine_arc lt anc w (sw.mono Icc_subset_Iic_self)
  refine ⟨⟨w, f, h₀, h₁, inc, sing, fun t ↦ (levels t).2⟩, ?_⟩
  intro h; obtain ⟨p, eq, mem⟩ := h (true, 0) trivial
  have img := isPreconnected_connectedComponentIn.image Prod.fst
    (continuous_fst.continuousOn (s := connectedComponentIn (allCopies : Set Z) (true, 0)))
  have both := img.subsingleton (mem_image_of_mem Prod.fst mem)
    (mem_image_of_mem Prod.fst (mem_connectedComponentIn (show (true,(0:I)) ∈ allCopies from trivial)))
  exact Bool.false_ne_true ((congrArg Prod.fst (show p = (false, 0) from eq)).symm.trans both)

-- Equal endpoints permit a constant path but not a strict arc, even for a singleton.
example (A : K(ℝ)) : (∃ p : Path A A, ∀ t, p t ≤ A) ∧
    ¬ ∃ f : C(I, K(ℝ)), f 0 = A ∧ f 1 = A ∧ StrictMono f := by
  refine ⟨⟨Path.refl A, fun _ ↦ le_rfl⟩, ?_⟩
  rintro ⟨f,h₀,h₁,g⟩; have lt := g (show (0:I) < 1 from zero_lt_one); rwa [h₀,h₁,lt_self_iff_false] at lt

-- Diameter is not itself a Whitney size: the two endpoints of the interval have
-- the same diameter as the whole interval, but every Whitney size separates them.
example : Metric.diam (pair : Set ℝ) = Metric.diam (segment : Set ℝ) ∧
    ∃ w : C(K(ℝ), ℝ), w pair < w segment ∧ ∀ x, w {x} = 0 := by
  have sub : pair ≤ segment := by
    intro x h; rcases h with l | r
    · exact (show x = 0 from l) ▸ (show (0:ℝ) ∈ segment from ⟨le_rfl, zero_le_one⟩)
    · exact (show x = 1 from r) ▸ (show (1:ℝ) ∈ segment from ⟨zero_le_one, le_rfl⟩)
  have lt : pair < segment := sub.lt_of_not_ge fun le ↦ by
    have mem : (1/2 : ℝ) ∈ segment := by constructor <;> norm_num
    rcases (le mem) with h | h
    · have eq : (1/2:ℝ) = 0 := h; norm_num at eq
    · have eq : (1/2:ℝ) = 1 := h; norm_num at eq
  obtain ⟨w, sw, _, sing⟩ := whitney_size (univ : Set K(ℝ)) (IsSeparable.of_separableSpace _)
  refine ⟨le_antisymm (Metric.diam_mono sub segment.isCompact.isBounded) ?_,
    ⟨w, sw (mem_univ _) (mem_univ _) lt, sing⟩⟩
  have lower := Metric.dist_le_diam_of_mem pair.isCompact.isBounded
    (show (0:ℝ) ∈ pair from Or.inl rfl) (show (1:ℝ) ∈ pair from Or.inr rfl)
  apply le_trans (b := (1 : ℝ)) _ (by simpa [Real.dist_eq] using lower)
  apply Metric.diam_le_of_forall_dist_le zero_le_one
  intro x hx y hy; rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

-- A totally disconnected upper compactum can only be reached from itself by a
-- confined path, even if it has no isolated points (e.g. the Cantor space).
example {X : Type*} [MetricSpace X] [TotallyDisconnectedSpace X] (A B : K(X)) (h : A < B) :
    ¬ ∃ p : Path A B, ∀ t, p t ≤ B := by
  intro ex; have anc := (criterion h).2.mp ex; apply h.not_ge
  intro x hx; obtain ⟨a, ha, ca⟩ := anc x hx
  have eq := isPreconnected_connectedComponentIn.subsingleton ca (mem_connectedComponentIn hx)
  exact eq ▸ ha

end VietorisGrowthTest
