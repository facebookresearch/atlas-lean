/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Separation.NiemytzkiTrace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-! # Closed neighborhoods and continuous separation of boundary marks -/

public noncomputable section

open Filter Set Topology TopologicalSpace

namespace Niemytzki

local notation "H" => ℝ × Ioi (0 : ℝ)
local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))

private lemma exhaust {S : Set ℝ} (s : IsGδ Sᶜ) :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ Monotone F ∧ S = ⋃ n, F n := by
  obtain ⟨U, ou, e⟩ := s.eq_iInter_nat
  let F (n : ℕ) := ⋃ j ∈ Finset.range n, (U j)ᶜ
  refine ⟨F, fun _ ↦ isClosed_biUnion_finset fun i _ ↦ (ou i).isClosed_compl,
    fun _ _ le ↦ biUnion_subset_biUnion_left (Finset.range_mono le), ?_⟩
  have eq : S = ⋃ j, (U j)ᶜ := by rw [← compl_iInter, ← e, compl_compl]
  rw [eq]; ext x; simp only [F, mem_iUnion, Finset.mem_range, exists_prop]; constructor
  · rintro ⟨j, h⟩; exact ⟨j + 1, j, Nat.lt_succ_self _, h⟩
  · rintro ⟨_, j, _, h⟩; exact ⟨j, h⟩

-- Split the cover by the complements of two disjoint Gδ sets. Assign each point
-- to the first closed layer containing it, breaking a tie in favor of F.
private lemma binary_separator {G J : Set ℝ} (g : IsGδ G) (j : IsGδ J) (dj : Disjoint G J) :
    ∃ h : ℝ → ℝ, IsBaireOne h ∧ EqOn h 0 G ∧ EqOn h 1 J := by
  classical
  obtain ⟨F, fc, fm, fe⟩ := exhaust (S := Gᶜ) (by simpa using g)
  obtain ⟨K, kc, km, ke⟩ := exhaust (S := Jᶜ) (by simpa using j)
  have cov (x : ℝ) : ∃ n, x ∈ F n ∪ K n := by
    by_cases gx : x ∈ G
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, K n by rw [← ke]; exact disjoint_left.mp dj gx)
      exact ⟨n, Or.inr hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, F n by rw [← fe]; exact gx)
      exact ⟨n, Or.inl hn⟩
  let earlier (n : ℕ) := ⋃ i ∈ Finset.range n, F i ∪ K i
  have ec (n) : IsClosed (earlier n) := isClosed_biUnion_finset fun i _ ↦ (fc i).union (kc i)
  let S := ⋃ n, F n \ earlier n
  let T := ⋃ n, K n \ (F n ∪ earlier n)
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; intro x hx hy
    obtain ⟨m, fx, old⟩ := mem_iUnion.mp hx; obtain ⟨n, kx, notF⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy m n with lt | eq | lt
    · exact notF (Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr lt, Or.inl fx⟩))
    · exact notF (Or.inl (eq ▸ fx))
    · exact old (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr lt, Or.inr kx⟩)
  have both (x : ℝ) : x ∈ S ∪ T := by
    let n := Nat.find (cov x); have mem := Nat.find_spec (cov x)
    have notOld : x ∉ earlier n := by
      intro hx; obtain ⟨m, lt, hit⟩ := mem_iUnion₂.mp hx
      exact (Nat.find_min (cov x) (Finset.mem_range.mp lt)) hit
    by_cases fx : x ∈ F n
    · exact Or.inl (mem_iUnion.mpr ⟨n, fx, notOld⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨n, mem.resolve_left fx, fun p ↦ p.elim fx notOld⟩)
  have layer {A B : Set ℝ} (a : IsClosed A) (b : IsClosed B) : IsGδ (A \ B)ᶜ := by
    rw [Set.sdiff_eq, compl_inter, compl_compl]; exact a.isOpen_compl.isGδ.union b.isGδ
  have ss : IsGδ Sᶜ := by dsimp [S]; rw [compl_iUnion]; exact .iInter fun n ↦ layer (fc n) (ec n)
  have tt : IsGδ Tᶜ := by
    dsimp [T]; rw [compl_iUnion]; exact .iInter fun n ↦ layer (kc n) ((fc n).union (ec n))
  obtain ⟨U, uc, um, ue⟩ := exhaust ss; obtain ⟨V, vc, vm, ve⟩ := exhaust tt
  have us (n) : U n ⊆ S := ue ▸ subset_iUnion U n
  have vt (n) : V n ⊆ T := ve ▸ subset_iUnion V n
  choose q q₀ q₁ _ using fun n ↦ exists_continuous_zero_one_of_isClosed (vc n) (uc n)
    (dis.symm.mono (vt n) (us n))
  let h (x : ℝ) : ℝ := if x ∈ S then 1 else 0
  refine ⟨h, ⟨fun n ↦ q n, fun n ↦ (q n).continuous, fun x ↦ ?_⟩, ?_, ?_⟩
  · apply tendsto_nhds_of_eventually_eq; by_cases xs : x ∈ S
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (ue ▸ xs)
      filter_upwards [eventually_ge_atTop n] with m le; simpa [h, xs] using q₁ m (um le hn)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (ve ▸ (both x).resolve_left xs)
      filter_upwards [eventually_ge_atTop n] with m le; simpa [h, xs] using q₀ m (vm le hn)
  · intro x gx; have xs : x ∉ S := by
      intro hx; obtain ⟨n, hn, _⟩ := mem_iUnion.mp hx
      exact (show x ∈ Gᶜ from fe ▸ mem_iUnion.mpr ⟨n, hn⟩) gx
    simp [h, xs]
  · intro x jx; have xt : x ∉ T := by
      intro hx; obtain ⟨n, hn, _⟩ := mem_iUnion.mp hx
      exact (show x ∈ Jᶜ from ke ▸ mem_iUnion.mpr ⟨n, hn⟩) jx
    simp [h, (both x).resolve_right xt]

/-- **Closed neighborhoods of boundary marks versus functional separation.**

For two sets of real boundary labels, the following conditions are equivalent: the
marked sets in the Niemytzki plane have open neighborhoods with disjoint closures;
a continuous real function on the whole plane is zero on the first marked set and one
on the second; the two label sets lie in disjoint ordinary real $G_\delta$ sets.

Source: The separation equivalences are derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, for tangent-disc terminology. -/
theorem closed_marks (A B : Set ℝ) :
    ((∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ mark '' A ⊆ U ∧ mark '' B ⊆ V ∧
      Disjoint (closure U) (closure V)) ↔
      ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint G J) ∧
    ((∃ F : C(P, ℝ), EqOn (F ∘ mark) 0 A ∧ EqOn (F ∘ mark) 1 B) ↔
      ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint G J) := by
  have forward {U V : Set P} (ou : IsOpen U) (ov : IsOpen V) (au : mark '' A ⊆ U)
      (bv : mark '' B ⊆ V) (dis : Disjoint (closure U) (closure V)) :=
    And.intro (closure_trace ou) (And.intro (closure_trace ov) (And.intro
      (show A ⊆ mark ⁻¹' closure U from fun x h ↦ subset_closure (au ⟨x, h, rfl⟩)) (And.intro
      (show B ⊆ mark ⁻¹' closure V from fun x h ↦ subset_closure (bv ⟨x, h, rfl⟩))
      (dis.preimage mark))))
  have lift {G J : Set ℝ} (g : IsGδ G) (j : IsGδ J) (a : A ⊆ G) (b : B ⊆ J) (dj : Disjoint G J) :
      ∃ F : C(P, ℝ), EqOn (F ∘ mark) 0 A ∧ EqOn (F ∘ mark) 1 B := by
    obtain ⟨h, one, zero, one'⟩ := binary_separator g j dj; obtain ⟨F, eq⟩ := (trace_iff h).mpr one
    exact ⟨F, fun x hx ↦ (eq x).trans (zero (a hx)), fun x hx ↦ (eq x).trans (one' (b hx))⟩
  have apart {F : C(P, ℝ)} (z : EqOn (F ∘ mark) 0 A) (o : EqOn (F ∘ mark) 1 B) :
      ∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ mark '' A ⊆ U ∧ mark '' B ⊆ V ∧
        Disjoint (closure U) (closure V) := by
    refine ⟨F ⁻¹' Iio (1 / 3), F ⁻¹' Ioi (2 / 3), isOpen_Iio.preimage F.continuous,
      isOpen_Ioi.preimage F.continuous, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; change F (mark x) < 1 / 3; rw [show F (mark x) = 0 from z hx]; norm_num
    · rintro _ ⟨x, hx, rfl⟩; change 2 / 3 < F (mark x); rw [show F (mark x) = 1 from o hx]; norm_num
    · exact (disjoint_left.mpr fun x (h : F x ≤ 1 / 3) (k : 2 / 3 ≤ F x) ↦ by linarith).mono
        (closure_minimal (preimage_mono Iio_subset_Iic_self) (isClosed_Iic.preimage F.continuous))
        (closure_minimal (preimage_mono Ioi_subset_Ici_self) (isClosed_Ici.preimage F.continuous))
  refine ⟨⟨fun ⟨_, _, u, v, a, b, d⟩ ↦ ⟨_, _, forward u v a b d⟩, fun ⟨_, _, g, j, a, b, d⟩ ↦ ?_⟩,
    ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨_, _, g, j, a, b, d⟩ ↦ lift g j a b d⟩⟩
  · obtain ⟨_, z, o⟩ := lift g j a b d; exact apart z o
  · rename_i F z o; obtain ⟨_, _, u, v, a, b, d⟩ := apart z o; exact ⟨_, _, forward u v a b d⟩

/-- **Two dense countable colors force a dense set of common adherence.**

Let two disjoint countable sets of boundary labels both be dense in the ordinary real
line. Their marked points in the Niemytzki plane admit disjoint open neighborhoods.
Yet for every pair of open neighborhoods of the respective colors, the boundary labels
belonging to both closures form a dense $G_\delta$ set in the ordinary real line.

Source: Derived here. W. Bielas, [*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707),
abstract only, for tangent-disc terminology. -/
theorem dense_marks {A B : Set ℝ} (a : A.Countable) (b : B.Countable) (d : Disjoint A B)
    (da : Dense A) (db : Dense B) : SeparatedNhds (mark '' A) (mark '' B) ∧
      ∀ U V : Set P, IsOpen U → IsOpen V → mark '' A ⊆ U → mark '' B ⊆ V →
        Dense (mark ⁻¹' (closure U ∩ closure V)) ∧ IsGδ (mark ⁻¹' (closure U ∩ closure V)) := by
  refine ⟨(open_marks ..).1.mpr ⟨Bᶜ, Aᶜ, b.isGδ_compl, a.isGδ_compl, d.subset_compl_right,
    d.symm.subset_compl_right, disjoint_compl_right, disjoint_compl_right⟩, ?_⟩
  intro U V ou ov au bv
  have du : Dense (mark ⁻¹' closure U) := da.mono fun x h ↦ subset_closure (au ⟨x, h, rfl⟩)
  have dv : Dense (mark ⁻¹' closure V) := db.mono fun x h ↦ subset_closure (bv ⟨x, h, rfl⟩)
  exact ⟨du.inter_of_Gδ (closure_trace ou) (closure_trace ov) dv,
    (closure_trace ou).inter (closure_trace ov)⟩

end Niemytzki
