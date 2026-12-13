/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Maps.FiberComponents
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! # Compact fibers alone do not give a Hausdorff middle space -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval

namespace FiberComponent

local notation "D" => Subtype (fun p : ℝ × I ↦ Prod.fst p ≠ 0 ∨ Prod.snd p = 0 ∨ Prod.snd p = 1)
local notation "pr" => (fun a : D ↦ Prod.fst (Subtype.val a))
local notation "q" => Quotient.mk (relation pr)

private def rail (i : I) (hi : i = 0 ∨ i = 1) : C(ℝ, D) :=
  ⟨fun t ↦ ⟨(t,i),Or.inr hi⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩

private def cross (t : ℝ) (ht : t ≠ 0) : C(I, D) :=
  ⟨fun i ↦ ⟨(t,i),Or.inl ht⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩

private lemma through (a : D) : ∃ s : C(ℝ,D), (∀ t, pr (s t) = t) ∧ s (pr a) = a := by
  rcases a with ⟨⟨t,i⟩,h⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨rail i (h.resolve_left (not_not_intro rfl)),fun _ ↦ rfl,rfl⟩
  let v (z : ℝ) : I := projIcc 0 1 zero_le_one (z / t * i)
  have hv (z : ℝ) : z ≠ 0 ∨ v z = 0 ∨ v z = 1 := by
    rcases eq_or_ne z 0 with rfl | hn; · exact Or.inr (.inl (by simp [v]))
    exact Or.inl hn
  have c : Continuous v :=
    continuous_projIcc.comp ((continuous_id.div_const t).mul continuous_const)
  refine ⟨⟨fun z ↦ ⟨(z,v z),hv z⟩,(continuous_id.prodMk c).subtype_mk _⟩,fun _ ↦ rfl,?_⟩
  apply Subtype.ext; change (t,v t) = (t,i); rw [show v t = i by simp [v,ht]]

private lemma fiber_zero : pr ⁻¹' {(0 : ℝ)} =
    {rail 0 (.inl rfl) 0, rail 1 (.inr rfl) 0} := by
  ext a; constructor
  · rintro (ha : a.val.1 = 0)
    rcases a.prop.resolve_left (not_not_intro ha) with h | h
    · exact Or.inl (Subtype.ext (Prod.ext ha h))
    · exact Or.inr (Subtype.ext (Prod.ext ha h))
  · rintro (rfl | rfl) <;> rfl

private lemma agree (t : ℝ) (ht : t ≠ 0) : q (rail 0 (.inl rfl) t) = q (rail 1 (.inr rfl) t) := by
  apply (same_class _).mpr
  have c : IsPreconnected (range (cross t ht)) := isPreconnected_range (cross t ht).continuous
  exact c.subset_connectedComponentIn (x := rail 1 (.inr rfl) t) (mem_range_self 1)
    (by rintro _ ⟨i,rfl⟩; rfl) (mem_range_self 0)

private lemma apart : q (rail 0 (.inl rfl) 0) ≠ q (rail 1 (.inr rfl) 0) := by
  intro eq; have hx := (same_class _).mp eq
  let b := rail 1 (.inr rfl) 0; let a := rail 0 (.inl rfl) 0
  let C := connectedComponentIn (pr ⁻¹' {0}) b
  have sub : C ⊆ {a,b} := fiber_zero ▸ connectedComponentIn_subset _ _
  have finite := (((finite_singleton b).insert a).subset sub).isDiscrete
  have singleton := isPreconnected_connectedComponentIn.isDiscrete_iff_subsingleton.mp finite
  have he : a = b := singleton hx (mem_connectedComponentIn rfl)
  exact zero_ne_one (congrArg (fun z : D ↦ (z.val.2 : ℝ)) he)

/-- **An open map with compact fibers and a non-Hausdorff component quotient.**

In the strip $\mathbb R\times[0,1]$ remove precisely the interior of the vertical segment at
zero, retaining its endpoints. The first projection is a continuous open surjection with
compact fibers, but its fiber-component quotient is not Hausdorff. Its two endpoint sections
give the same class at every nonzero parameter and distinct classes at zero. In particular
the projection is not proper.

Source: Example derived here to test the properness hypothesis in the fiber-component
factorization. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov, *Elementary Topology:
Problem Textbook*, §21, 21.M, p. 114, gives the general saturated-neighborhood criterion
for a Hausdorff quotient, not this example. -/
theorem split_zero : Continuous pr ∧ Surjective pr ∧ IsOpenMap pr ∧
    (∀ t : ℝ, IsCompact (pr ⁻¹' {t})) ∧ ¬ T2Space (Quotient (relation pr)) ∧ ¬ IsProperMap pr ∧
    ∃ l r : C(ℝ, D), (∀ t, pr (l t) = t ∧ pr (r t) = t) ∧
      (∀ t : ℝ, t ≠ 0 → q (l t) = q (r t)) ∧ q (l 0) ≠ q (r 0) := by
  have fail : ¬ T2Space (Quotient (relation pr)) := by
    intro h
    have hc := (isQuotientMap_quotient_mk' (s := relation pr)).continuous
    let l := rail 0 (.inl rfl); let r := rail 1 (.inr rfl)
    have eq : EqOn (q ∘ l) (q ∘ r) ({0}ᶜ : Set ℝ) := fun t ht ↦ agree t ht
    apply apart; apply eq.closure (hc.comp l.continuous) (hc.comp r.continuous)
    simp
  refine ⟨continuous_fst.comp continuous_subtype_val,fun t ↦ ⟨rail 0 (.inl rfl) t,rfl⟩,?_,?_,
    fail,fun hp ↦ fail (factorization _ hp).1,rail 0 (.inl rfl),rail 1 (.inr rfl),fun _ ↦ ⟨rfl,rfl⟩,
    agree,apart⟩
  · intro U hu; apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨a,ha,rfl⟩; obtain ⟨s,id',at'⟩ := through a
    have mem : pr a ∈ s ⁻¹' U := by change s (pr a) ∈ U; rwa [at']
    exact mem_of_superset ((hu.preimage s.continuous).mem_nhds mem) fun t ht ↦ ⟨s t,ht,id' t⟩
  · intro t; rcases eq_or_ne t 0 with rfl | ht
    · rw [fiber_zero]; exact ((finite_singleton _).insert _).isCompact
    · have eq : range (cross t ht) = pr ⁻¹' {t} := by
        ext a; constructor
        · rintro ⟨i,rfl⟩; rfl
        · intro e; exact ⟨a.val.2,Subtype.ext (Prod.ext (Eq.symm e) rfl)⟩
      rw [← eq]; exact isCompact_range (cross t ht).continuous

private lemma at_nonzero (a : D) (hn : pr a ≠ 0) (i : I) (hi : i = 0 ∨ i = 1) :
    q a = q (rail i hi (pr a)) := by
  apply (same_class _).mpr
  have c := isPreconnected_range (cross (pr a) hn).continuous
  exact c.subset_connectedComponentIn (x := rail i hi (pr a)) (mem_range_self i)
    (by rintro _ ⟨u,rfl⟩; rfl) ⟨a.val.2,Subtype.ext rfl⟩

/-- **Two real charts on the middle space of the split-zero projection.**

In the strip with only the two endpoints retained over zero, the fiber-component quotient
is covered by two open embedded copies of the real line. In each chart the value map is the
coordinate. A point from each chart represents the same class exactly when their coordinates
are equal and nonzero. Thus this middle space is the line with two origins.

Source: Chart calculation derived here for the counterexample. Viro et al., *Elementary
Topology: Problem Textbook*, §21, 21.M, p. 114, concerns saturated neighborhoods in general. -/
theorem split_charts : ∃ l r : ℝ → Quotient (relation pr), IsOpenEmbedding l ∧ IsOpenEmbedding r ∧
    range l ∪ range r = univ ∧ (∀ t, value pr (l t) = t ∧ value pr (r t) = t) ∧
    ∀ u v, l u = r v ↔ u = v ∧ u ≠ 0 := by
  let l := rail 0 (.inl rfl); let r := rail 1 (.inr rfl)
  have quot : IsQuotientMap q := isQuotientMap_quotient_mk'
  have valc : Continuous (value pr) :=
    quot.continuous_iff.mpr (continuous_fst.comp continuous_subtype_val)
  have cross_eq (u v : ℝ) : q (l u) = q (r v) ↔ u = v ∧ u ≠ 0 := by
    constructor
    · intro eq; have uv : u = v := congrArg (value pr) eq; subst v
      exact ⟨rfl,fun e ↦ apart (e ▸ eq)⟩
    · rintro ⟨rfl,ne⟩; exact agree _ ne
  have cov : range (q ∘ l) ∪ range (q ∘ r) = univ := by
    apply eq_univ_of_forall; rintro ⟨a⟩
    rcases eq_or_ne (pr a) 0 with he | he
    · have hm : a ∈ pr ⁻¹' {(0 : ℝ)} := he; rw [fiber_zero] at hm
      rcases hm with e | e
      · exact Or.inl ⟨0,(congrArg q e).symm⟩
      · exact Or.inr ⟨0,(congrArg q e).symm⟩
    · exact Or.inl ⟨_,(at_nonzero a he 0 (.inl rfl)).symm⟩
  have emb (i j : I) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (ne : i ≠ j) :
      IsOpenEmbedding (q ∘ rail i hi) := by
    let a := rail i hi; let b := rail j hj
    have nod : q (a 0) ≠ q (b 0) := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first | exact (ne rfl).elim | exact apart | exact apart.symm
    have eq : q ⁻¹' range (q ∘ a) = {b 0}ᶜ := by
      ext x; constructor
      · rintro ⟨t,e⟩ he; have eq : q (a t) = q (b 0) := e.trans (congrArg q he)
        have zero : t = 0 := congrArg (value pr) eq; exact nod (zero ▸ eq)
      · intro hn; rcases eq_or_ne (pr x) 0 with h | h
        · refine ⟨0,congrArg q (Subtype.ext (Prod.ext h.symm ?_))⟩
          have vals := x.prop.resolve_left (not_not_intro h)
          have other : x.val.2 ≠ j := fun he ↦ hn (Subtype.ext (Prod.ext h he))
          change i = x.val.2; rcases vals with v | v <;> rcases hi with u | u <;>
            rcases hj with w | w <;> grind
        · exact ⟨_,(at_nonzero x h i hi).symm⟩
    have op := quot.isOpen_preimage.mpr (eq ▸ isOpen_compl_singleton)
    exact ⟨(show LeftInverse (value pr) (q ∘ a) from fun _ ↦ rfl).isEmbedding
      valc (quot.continuous.comp a.continuous),op⟩
  exact ⟨_,_,emb 0 1 (.inl rfl) (.inr rfl) zero_ne_one,
    emb 1 0 (.inr rfl) (.inl rfl) one_ne_zero,cov,fun _ ↦ ⟨rfl,rfl⟩,cross_eq⟩

end FiberComponent
