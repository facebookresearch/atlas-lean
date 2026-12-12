/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas


/-!
# Undirected minimum-ratio cycles

Signed circulations, weighted length and ratio, and exact and approximate minima for finite
endpoint-map multigraphs. A nonzero signed circulation exists exactly when the multigraph has an
undirected circuit. For strictly positive edge lengths, the normalized feasible set is compact,
so when a circuit exists a minimum is attained at weighted length one. A forest has only the
zero circulation and no minimum-ratio cycle.

Sources: Li Chen et al., *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*, FOCS
(2022), arXiv:2203.00671; Jan van den Brand et al., *A Deterministic Almost-Linear Time
Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629.
-/

@[expose] public section

set_option autoImplicit false

namespace EndpointMapMultigraph

open Matrix

/-- A nonzero signed real edge vector satisfying incidence conservation. -/
def IsNonzeroCirculation {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (Δ : E → ℝ) : Prop :=
  orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧ Δ ≠ 0

/-- The weighted ℓ₁ denominator, with `ℓ` giving the edge lengths. -/
noncomputable def circulationLength {E : Type*} [Fintype E] (ℓ Δ : E → ℝ) : ℝ :=
  ∑ e, |ℓ e * Δ e|

/-- The minimum-ratio objective `(∑ e, g e * Δ e) / (∑ e, |ℓ e * Δ e|)`, used only for nonzero
circulations with positive lengths. -/
noncomputable def circulationRatio {E : Type*} [Fintype E] (g ℓ Δ : E → ℝ) : ℝ :=
  (∑ e, g e * Δ e) / circulationLength ℓ Δ

/-- An attained minimum of the ratio over all nonzero signed circulations. -/
noncomputable def IsMinimumRatioCycle {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ Δ : E → ℝ) : Prop :=
  IsNonzeroCirculation end₁ end₂ Δ ∧
    IsLeast (circulationRatio g ℓ '' {δ | IsNonzeroCirculation end₁ end₂ δ})
      (circulationRatio g ℓ Δ)

/-- For `0 < κ ≤ 1`, a feasible nonzero circulation with ratio at most `κ` times the minimum. -/
noncomputable def IsApproximateMinimumRatioCycle {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ : E → ℝ) (κ : ℝ) (Δ : E → ℝ) : Prop :=
  0 < κ ∧ κ ≤ 1 ∧ IsNonzeroCirculation end₁ end₂ Δ ∧
    ∃ Δstar : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δstar ∧
      circulationRatio g ℓ Δ ≤ κ * circulationRatio g ℓ Δstar

open Function

private theorem orbit_step {V : Type*} (f : V → V) (x : V)
    (hp : 0 < minimalPeriod f x) (i : Fin (minimalPeriod f x)) :
    f^[(finRotate _ i).val] x = f (f^[i.val] x) := by
  let : NeZero (minimalPeriod f x) := ⟨hp.ne'⟩
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  rw [Nat.add_mod_mod, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem orbit_circuit {V E : Type*} (a b : E → V) (pick : V → E)
    (hpick : ∀ v, a (pick v) = v)
    (x : V) (hx : 0 < minimalPeriod (b ∘ pick) x) :
    ∃ F : Finset E, IsCircuit a b F := by
  classical
  let f := b ∘ pick
  let n := minimalPeriod f x
  let w : Fin n → V := fun i => f^[i.val] x
  have hw : Function.Injective w := by
    intro i j hij
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  let edge : Fin n → E := pick ∘ w
  have he : Function.Injective edge := by
    intro i j hij
    apply hw
    have h := congrArg a hij
    simpa [edge, Function.comp_def, hpick] using h
  have ht (i : Fin n) : a (edge i) = w i := hpick _
  have hh (i : Fin n) : b (edge i) = w (finRotate n i) := (orbit_step f x hx i).symm
  let F := Finset.univ.image edge
  have hmem (v : V) : v ∈ support a b F ↔ ∃ i, w i = v := by
    constructor
    · rintro ⟨e, heF, hv⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp heF
      rcases hv with hv | hv
      · exact ⟨i, (ht i).symm.trans hv⟩
      · exact ⟨finRotate n i, (hh i).symm.trans hv⟩
    · rintro ⟨i, rfl⟩
      exact ⟨edge i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, Or.inl (ht i)⟩
  have hcount (u : Fin n → V) (hu : Function.Injective u) (v : V) (hv : ∃ i, u i = v) :
      (Finset.univ.filter (fun i => u i = v)).card = 1 := by
    obtain ⟨i, rfl⟩ := hv
    have hset : Finset.univ.filter (fun j => u j = u i) = {i} := by
      ext j
      simp [hu.eq_iff]
    rw [hset, Finset.card_singleton]
  refine ⟨F, ?_, ?_, ?_⟩
  · exact ⟨edge ⟨0, hx⟩, Finset.mem_image.mpr ⟨⟨0, hx⟩, Finset.mem_univ _, rfl⟩⟩
  · have hadj (i : Fin n) : AdjacentUsing a b F (w i) (w (finRotate n i)) :=
      ⟨edge i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, Or.inl ⟨ht i, hh i⟩⟩
    have hreach (m : ℕ) : Relation.ReflTransGen (AdjacentUsing a b F) x (f^[m] x) := by
      induction m with
      | zero => exact .refl
      | succ m ih =>
        have hstep := hadj ⟨m % n, Nat.mod_lt _ hx⟩
        have hvertex : w ⟨m % n, Nat.mod_lt _ hx⟩ = f^[m] x :=
          iterate_mod_minimalPeriod_eq
        rw [← hh, ← ht] at hstep
        have hnext : b (edge ⟨m % n, Nat.mod_lt _ hx⟩) = f (f^[m] x) := by
          change f (w _) = _
          rw [hvertex]
        rw [ht, hvertex, hnext] at hstep
        simpa only [iterate_succ_apply'] using ih.tail hstep
    intro u hu v hv
    obtain ⟨i, rfl⟩ := (hmem u).mp hu
    obtain ⟨j, rfl⟩ := (hmem v).mp hv
    let : Std.Symm (AdjacentUsing a b F) := ⟨fun _ _ h => (adjacentUsing_symm a b F).mp h⟩
    exact (Std.Symm.symm _ _ (hreach i.val)).trans (hreach j.val)
  · intro v hv
    obtain ⟨i, hi⟩ := (hmem v).mp hv
    have h₁ : (F.filter (fun e => a e = v)).card = 1 := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ he]
      simpa only [ht] using hcount w hw v ⟨i, hi⟩
    have h₂ : (F.filter (fun e => b e = v)).card = 1 := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ he]
      simpa only [hh, Function.comp_apply] using
        hcount (w ∘ finRotate n) (hw.comp (finRotate n).injective) v
          ⟨(finRotate n).symm i, by
            simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩
    rw [degreeWithin, h₁, h₂]

private theorem outgoing {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (Δ : E → ℝ) (hc : orientedIncidence end₁ end₂ *ᵥ Δ = 0)
    (v : V) (hv : ∃ e, Δ e ≠ 0 ∧ (end₁ e = v ∨ end₂ e = v)) :
    ∃ e, Δ e ≠ 0 ∧ (if 0 ≤ Δ e then end₁ e else end₂ e) = v := by
  classical
  by_contra! h
  let w := fun e => orientedIncidence end₁ end₂ v e * Δ e
  have hw (e : E) : w e ≤ 0 := by
    by_cases he : Δ e = 0
    · simp [w, he]
    have ha := h e he
    by_cases hs : 0 ≤ Δ e
    · simp only [ite_eq_left hs] at ha
      simp only [w, orientedIncidence_apply, ite_eq_right ha, zero_sub]
      split_ifs <;> linarith
    · simp only [ite_eq_right hs] at ha
      simp only [w, orientedIncidence_apply, ite_eq_right ha, sub_zero]
      split_ifs <;> linarith
  have hsum : ∑ e, w e = 0 := congrFun hc v
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => hw e)).mp hsum
  obtain ⟨e, he, hv⟩ := hv
  have ha := h e he
  have hwzero := hz e (Finset.mem_univ e)
  by_cases hs : 0 ≤ Δ e
  · simp only [ite_eq_left hs] at ha
    have hb : end₂ e = v := hv.resolve_left ha
    simp only [orientedIncidence_apply, ha, ↓reduceIte, hb, zero_sub, neg_mul, one_mul, neg_eq_zero,
      w] at hwzero
    exact he hwzero
  · simp only [ite_eq_right hs] at ha
    have hb : end₁ e = v := hv.resolve_right ha
    simp only [orientedIncidence_apply, hb, ↓reduceIte, ha, sub_zero, one_mul, w] at hwzero
    exact he hwzero

private theorem periodic_exists {V : Type*} [Finite V] [Nonempty V] (f : V → V) :
    ∃ x, 0 < minimalPeriod f x := by
  classical
  let x := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨m, n, heq, hne⟩ : ∃ m n, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Function.Injective] using not_injective_infinite_finite (f^[·] x)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hp : IsPeriodicPt f (n - m) (f^[m] x) := by
      change f^[n - m] (f^[m] x) = f^[m] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq.symm
    exact ⟨_, hp.minimalPeriod_pos (Nat.sub_pos_of_lt hlt)⟩
  · have hp : IsPeriodicPt f (m - n) (f^[n] x) := by
      change f^[m - n] (f^[n] x) = f^[n] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq
    exact ⟨_, hp.minimalPeriod_pos (Nat.sub_pos_of_lt hlt)⟩

private theorem circuit_lift {V V' E E' : Type*} [DecidableEq E]
    (end₁ end₂ : E → V) (a b : E' → V') (t : V' → V) (f : E' → E)
    (ht : Function.Injective t) (hf : Function.Injective f)
    (hend : ∀ e, (end₁ (f e) = t (a e) ∧ end₂ (f e) = t (b e)) ∨
      (end₁ (f e) = t (b e) ∧ end₂ (f e) = t (a e)))
    (J : Finset E') (hJ : IsCircuit a b J) : IsCircuit end₁ end₂ (J.image f) := by
  classical
  have hs (v : V) : v ∈ support end₁ end₂ (J.image f) ↔
      ∃ u ∈ support a b J, t u = v := by
    constructor
    · rintro ⟨e, he, hv⟩
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      rcases hend e' with h | h <;> rcases hv with hv | hv
      · exact ⟨a e', ⟨e', he', Or.inl rfl⟩, h.1.symm.trans hv⟩
      · exact ⟨b e', ⟨e', he', Or.inr rfl⟩, h.2.symm.trans hv⟩
      · exact ⟨b e', ⟨e', he', Or.inr rfl⟩, h.1.symm.trans hv⟩
      · exact ⟨a e', ⟨e', he', Or.inl rfl⟩, h.2.symm.trans hv⟩
    · rintro ⟨u, ⟨e, he, hu⟩, rfl⟩
      refine ⟨f e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
      rcases hend e with h | h <;> rcases hu with hu | hu
      · exact Or.inl (h.1.trans (congrArg t hu))
      · exact Or.inr (h.2.trans (congrArg t hu))
      · exact Or.inr (h.2.trans (congrArg t hu))
      · exact Or.inl (h.1.trans (congrArg t hu))
  have hadj {u v : V'} (h : AdjacentUsing a b J u v) :
      AdjacentUsing end₁ end₂ (J.image f) (t u) (t v) := by
    obtain ⟨e, he, huv⟩ := h
    refine ⟨f e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    rcases hend e with h | h <;> rcases huv with huv | huv
    · exact Or.inl ⟨h.1.trans (congrArg t huv.1), h.2.trans (congrArg t huv.2)⟩
    · exact Or.inr ⟨h.1.trans (congrArg t huv.1), h.2.trans (congrArg t huv.2)⟩
    · exact Or.inr ⟨h.1.trans (congrArg t huv.2), h.2.trans (congrArg t huv.1)⟩
    · exact Or.inl ⟨h.1.trans (congrArg t huv.2), h.2.trans (congrArg t huv.1)⟩
  refine ⟨hJ.1.image f, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := (hs u).mp hu
    obtain ⟨v', hv', rfl⟩ := (hs v).mp hv
    have hpath := hJ.2.1 u' hu' v' hv'
    clear hv hv'
    induction hpath with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail (hadj hxy)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (hs v).mp hv
    have hd : degreeWithin end₁ end₂ (J.image f) (t u) = degreeWithin a b J u := by
      simp only [degreeWithin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_image (fun _ _ _ _ h => hf h)]
      apply Finset.sum_congr rfl
      intro e _
      rcases hend e with h | h
      · simp [h.1, h.2, ht.eq_iff]
      · simp [h.1, h.2, ht.eq_iff, Nat.add_comm]
    rw [hd]
    exact hJ.2.2 u hu

private theorem circulation_circuit {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (end₁ end₂ : E → V) (Δ : E → ℝ)
    (hΔ : IsNonzeroCirculation end₁ end₂ Δ) : ∃ F : Finset E, IsCircuit end₁ end₂ F := by
  let : Fintype V := Fintype.ofFinite V
  classical
  let F := Finset.univ.filter (fun e => Δ e ≠ 0)
  let S := (support end₁ end₂ F).toFinset
  have hs (v : V) : v ∈ S ↔ v ∈ support end₁ end₂ F := Set.mem_toFinset
  let a : F → S := fun e => if 0 ≤ Δ e then
    ⟨end₁ e, (hs _).mpr ⟨e, e.property, Or.inl rfl⟩⟩ else
    ⟨end₂ e, (hs _).mpr ⟨e, e.property, Or.inr rfl⟩⟩
  let b : F → S := fun e => if 0 ≤ Δ e then
    ⟨end₂ e, (hs _).mpr ⟨e, e.property, Or.inr rfl⟩⟩ else
    ⟨end₁ e, (hs _).mpr ⟨e, e.property, Or.inl rfl⟩⟩
  have hpick (v : S) : ∃ e : F, a e = v := by
    have hv : ∃ e, Δ e ≠ 0 ∧ (end₁ e = v.val ∨ end₂ e = v.val) := by
      obtain ⟨e, he, hev⟩ := (hs v).mp v.property
      exact ⟨e, (Finset.mem_filter.mp he).2, hev⟩
    obtain ⟨e, he, hev⟩ := outgoing end₁ end₂ Δ hΔ.1 v hv
    refine ⟨⟨e, by simp [F, he]⟩, ?_⟩
    apply Subtype.ext
    by_cases hsign : 0 ≤ Δ e
    · simpa [a, hsign] using hev
    · simpa [a, hsign] using hev
  let pick : S → F := fun v => Classical.choose (hpick v)
  have ha (v : S) : a (pick v) = v := Classical.choose_spec (hpick v)
  obtain ⟨e, he⟩ : ∃ e, Δ e ≠ 0 := by
    by_contra! h
    exact hΔ.2 (funext h)
  have heF : e ∈ F := by simp [F, he]
  let : Nonempty S := ⟨⟨end₁ e, (hs _).mpr ⟨e, heF, Or.inl rfl⟩⟩⟩
  obtain ⟨x, hx⟩ := periodic_exists (b ∘ pick)
  obtain ⟨J, hJ⟩ := orbit_circuit a b pick ha x hx
  refine ⟨J.image Subtype.val, circuit_lift end₁ end₂ a b Subtype.val Subtype.val
    Subtype.val_injective Subtype.val_injective ?_ J hJ⟩
  intro e
  by_cases he : 0 ≤ Δ e
  · exact Or.inl ⟨by simp [a, he], by simp [b, he]⟩
  · exact Or.inr ⟨by simp [b, he], by simp [a, he]⟩

private theorem sum_degreeWithin {V E : Type*} [Fintype V] (end₁ end₂ : E → V)
    (F : Finset E) : ∑ v : V, degreeWithin end₁ end₂ F v = 2 * F.card := by
  classical
  have hi (a : V) : (∑ v : V, if a = v then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  simp only [degreeWithin, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_add_distrib]
  conv_lhs =>
    lhs
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [hi]
  omega

private theorem circuit_circulation {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (end₁ end₂ : E → V) (F : Finset E) (hF : IsCircuit end₁ end₂ F) :
    ∃ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ := by
  let : Fintype V := Fintype.ofFinite V
  classical
  let S := (support end₁ end₂ F).toFinset
  have hs (v : V) : v ∈ S ↔ v ∈ support end₁ end₂ F := Set.mem_toFinset
  have hdegree (v : V) : degreeWithin end₁ end₂ F v = if v ∈ S then 2 else 0 := by
    split_ifs with hv
    · exact hF.2.2 v ((hs v).mp hv)
    · have hv' := (hs v).not.mp hv
      simp only [mem_support, not_exists, not_and, not_or] at hv'
      simp only [degreeWithin, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact ⟨fun e he => (hv' e he).1, fun e he => (hv' e he).2⟩
  have hsum : ∑ v : V, degreeWithin end₁ end₂ F v = 2 * F.card := sum_degreeWithin end₁ end₂ F
  have hcard : S.card = F.card := by
    have hsum' : ∑ v : V, degreeWithin end₁ end₂ F v = 2 * S.card := by
      simp only [hdegree]
      rw [← Finset.sum_filter]
      simp
      omega
    omega
  let a : F → S := fun e => ⟨end₁ e, (hs _).mpr ⟨e, e.property, Or.inl rfl⟩⟩
  let b : F → S := fun e => ⟨end₂ e, (hs _).mpr ⟨e, e.property, Or.inr rfl⟩⟩
  let A := orientedIncidence a b
  have hdim : Module.finrank ℝ (F → ℝ) = Module.finrank ℝ (S → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  have hsumzero (δ : F → ℝ) : ∑ v : S, (A *ᵥ δ) v = 0 := by
    have hx : (fun _ : S => (1 : ℝ)) ᵥ* A = 0 := by
      funext e
      simp [A, vecMul_orientedIncidence_apply]
    have h := congrArg (fun x : F → ℝ => x ⬝ᵥ δ) hx
    rw [← dotProduct_mulVec] at h
    simpa [dotProduct] using h
  obtain ⟨e, he⟩ := hF.1
  let v₀ : S := a ⟨e, he⟩
  have hnotSurj : ¬ Function.Surjective A.mulVecLin := by
    intro h
    obtain ⟨δ, hδ⟩ := h (Pi.single v₀ 1)
    have hz := hsumzero δ
    change A *ᵥ δ = Pi.single v₀ 1 at hδ
    rw [hδ] at hz
    simp at hz
  have hnotInj : ¬ Function.Injective A.mulVecLin := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim]
    exact hnotSurj
  obtain ⟨δ, hδ, hδne⟩ : ∃ δ : F → ℝ, A *ᵥ δ = 0 ∧ δ ≠ 0 := by
    by_contra! h
    exact hnotInj (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
  let Δ : E → ℝ := fun e => if he : e ∈ F then δ ⟨e, he⟩ else 0
  refine ⟨Δ, ?_, ?_⟩
  · funext v
    by_cases hv : v ∈ S
    · have h := congrFun hδ ⟨v, hv⟩
      simpa [Matrix.mulVec, dotProduct, A, orientedIncidence_apply, a, b, Δ,
        Finset.sum_dite_irrel, Finset.sum_attach_eq_sum_dite] using h
    · have hv' := (hs v).not.mp hv
      simp only [mem_support, not_exists, not_and, not_or] at hv'
      change (∑ e, orientedIncidence end₁ end₂ v e * Δ e) = 0
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : e ∈ F
      · simp [orientedIncidence_apply, (hv' e he).1, (hv' e he).2]
      · simp [Δ, he]
  · intro hΔ
    apply hδne
    funext e
    have h := congrFun hΔ e
    simpa [Δ, e.property] using h

private theorem length_pos {E : Type*} [Fintype E] (ℓ Δ : E → ℝ)
    (hℓ : ∀ e, 0 < ℓ e) (hΔ : Δ ≠ 0) : 0 < circulationLength ℓ Δ := by
  classical
  obtain ⟨e, he⟩ : ∃ e, Δ e ≠ 0 := by
    by_contra! h
    exact hΔ (funext h)
  exact (Finset.sum_pos_iff_of_nonneg (fun e _ => abs_nonneg (ℓ e * Δ e))).2
    ⟨e, Finset.mem_univ e, abs_pos.mpr (mul_ne_zero (hℓ e).ne' he)⟩

private theorem length_neg {E : Type*} [Fintype E] (ℓ Δ : E → ℝ) :
    circulationLength ℓ (-Δ) = circulationLength ℓ Δ := by
  simp [circulationLength]

private theorem length_smul {E : Type*} [Fintype E] (ℓ Δ : E → ℝ)
    (c : ℝ) (hc : 0 < c) : circulationLength ℓ (c • Δ) = c * circulationLength ℓ Δ := by
  simp only [circulationLength, Pi.smul_apply, smul_eq_mul, mul_left_comm (ℓ _) c,
    abs_mul, abs_of_pos hc, Finset.mul_sum]

private theorem neg_circulation {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ Δ : E → ℝ) (hΔ : IsNonzeroCirculation end₁ end₂ Δ) :
    IsNonzeroCirculation end₁ end₂ (-Δ) ∧
      circulationRatio g ℓ (-Δ) = -circulationRatio g ℓ Δ := by
  refine ⟨⟨?_, neg_ne_zero.mpr hΔ.2⟩, ?_⟩
  · simpa [Matrix.mulVec_neg] using congrArg Neg.neg hΔ.1
  · simp [circulationRatio, length_neg, Finset.sum_neg_distrib, neg_div]

private theorem smul_circulation {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ Δ : E → ℝ) (c : ℝ)
    (hΔ : IsNonzeroCirculation end₁ end₂ Δ) (hc : 0 < c) :
    IsNonzeroCirculation end₁ end₂ (c • Δ) ∧
      circulationRatio g ℓ (c • Δ) = circulationRatio g ℓ Δ := by
  refine ⟨⟨?_, smul_ne_zero hc.ne' hΔ.2⟩, ?_⟩
  · rw [Matrix.mulVec_smul, hΔ.1, smul_zero]
  · simp only [circulationRatio, length_smul ℓ Δ c hc, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (g _) c, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'

private theorem normalized_compact {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (end₁ end₂ : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    IsCompact {Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧
      circulationLength ℓ Δ = 1} := by
  let : Fintype V := Fintype.ofFinite V
  classical
  have hclosed : IsClosed {Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧
      circulationLength ℓ Δ = 1} := by
    change IsClosed ({Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0} ∩
      {Δ | circulationLength ℓ Δ = 1})
    apply IsClosed.inter
    · exact isClosed_eq (by unfold Matrix.mulVec dotProduct; fun_prop) continuous_const
    · exact isClosed_eq (by unfold circulationLength; fun_prop) continuous_const
  apply (isCompact_Icc (a := fun e => -(ℓ e)⁻¹) (b := fun e => (ℓ e)⁻¹)).of_isClosed_subset
    hclosed
  intro Δ hΔ
  have hb (e : E) : |Δ e| ≤ (ℓ e)⁻¹ := by
    have h := Finset.single_le_sum (fun e _ => abs_nonneg (ℓ e * Δ e)) (Finset.mem_univ e)
    rw [← circulationLength, hΔ.2, abs_mul, abs_of_pos (hℓ e)] at h
    rw [← one_div (ℓ e)]
    exact (le_div_iff₀ (hℓ e)).2 (by simpa [mul_comm] using h)
  exact ⟨fun e => (abs_le.mp (hb e)).1, fun e => (abs_le.mp (hb e)).2⟩

private theorem normalize {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ Δ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (hΔ : IsNonzeroCirculation end₁ end₂ Δ) :
    IsNonzeroCirculation end₁ end₂ ((circulationLength ℓ Δ)⁻¹ • Δ) ∧
      circulationLength ℓ ((circulationLength ℓ Δ)⁻¹ • Δ) = 1 ∧
      circulationRatio g ℓ ((circulationLength ℓ Δ)⁻¹ • Δ) = circulationRatio g ℓ Δ := by
  have hpos := length_pos ℓ Δ hℓ hΔ.2
  obtain ⟨hf, hr⟩ := smul_circulation end₁ end₂ g ℓ Δ _ hΔ (inv_pos.mpr hpos)
  refine ⟨hf, ?_, hr⟩
  rw [length_smul ℓ Δ _ (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private theorem attained {V E : Type*} [Finite V] [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (hne : ∃ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ) :
    ∃ Δstar : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δstar ∧
      circulationLength ℓ Δstar = 1 ∧ circulationRatio g ℓ Δstar ≤ 0 ∧
      ∀ (κ : ℝ) (Δ : E → ℝ), 0 < κ → κ ≤ 1 →
        (IsApproximateMinimumRatioCycle end₁ end₂ g ℓ κ Δ ↔
          IsNonzeroCirculation end₁ end₂ Δ ∧
            circulationRatio g ℓ Δ ≤ κ * circulationRatio g ℓ Δstar) := by
  let : Fintype V := Fintype.ofFinite V
  classical
  let S := {Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧ circulationLength ℓ Δ = 1}
  have hnonempty : S.Nonempty := by
    obtain ⟨Δ, hΔ⟩ := hne
    obtain ⟨hf, hl, -⟩ := normalize end₁ end₂ g ℓ Δ hℓ hΔ
    exact ⟨_, hf.1, hl⟩
  have hcont : ContinuousOn (circulationRatio g ℓ) S := by
    apply ContinuousOn.div
    · exact (by fun_prop : Continuous (fun Δ : E → ℝ => ∑ e, g e * Δ e)).continuousOn
    · exact (by unfold circulationLength; fun_prop : Continuous (circulationLength ℓ)).continuousOn
    · intro Δ hΔ
      rw [hΔ.2]
      exact one_ne_zero
  obtain ⟨Δstar, hstar, hmin⟩ := (normalized_compact end₁ end₂ ℓ hℓ).exists_isMinOn hnonempty hcont
  have hf : IsNonzeroCirculation end₁ end₂ Δstar := by
    refine ⟨hstar.1, ?_⟩
    intro hz
    have hl := hstar.2
    simp [hz, circulationLength] at hl
  have hm : IsMinimumRatioCycle end₁ end₂ g ℓ Δstar := by
    refine ⟨hf, Set.mem_image_of_mem _ hf, ?_⟩
    rintro r ⟨Δ, hΔ, rfl⟩
    obtain ⟨hn, hl, hr⟩ := normalize end₁ end₂ g ℓ Δ hℓ hΔ
    have hnorm : (circulationLength ℓ Δ)⁻¹ • Δ ∈ S := ⟨hn.1, hl⟩
    have hbound := hmin hnorm
    change circulationRatio g ℓ Δstar ≤
      circulationRatio g ℓ ((circulationLength ℓ Δ)⁻¹ • Δ) at hbound
    simpa only [hr] using hbound
  have hnonpos : circulationRatio g ℓ Δstar ≤ 0 := by
    obtain ⟨hn, hr⟩ := neg_circulation end₁ end₂ g ℓ Δstar hf
    have hbound := hm.2.2 (Set.mem_image_of_mem _ hn)
    rw [hr] at hbound
    linarith
  refine ⟨Δstar, hm, hstar.2, hnonpos, ?_⟩
  intro κ Δ hκ hκ₁
  constructor
  · rintro ⟨-, -, hΔ, δ, hδ, hbound⟩
    have heq : circulationRatio g ℓ δ = circulationRatio g ℓ Δstar :=
      le_antisymm (hδ.2.2 (Set.mem_image_of_mem _ hf))
        (hm.2.2 (Set.mem_image_of_mem _ hδ.1))
    exact ⟨hΔ, heq ▸ hbound⟩
  · rintro ⟨hΔ, hbound⟩
    exact ⟨hκ, hκ₁, hΔ, Δstar, hm, hbound⟩

set_option linter.unusedFintypeInType false in
/-- **The undirected minimum-ratio cycle problem.** For a finite multigraph with chosen edge
orientations, arbitrary real gradients, and strictly positive edge lengths, a nonzero signed
circulation exists exactly when an undirected circuit exists. Circuits include loops and pairs
of parallel edges. Every nonzero vector has positive weighted length. Negation reverses the
ratio, and positive scaling preserves feasibility and the ratio. The circulations of weighted
length one form a compact set. A forest has only the zero circulation, whose denominator is
zero, and has no minimum-ratio cycle. Otherwise a minimum is attained at weighted length one
and is at most zero. For `0 < κ ≤ 1`, approximation is the inequality `r(Δ) ≤ κ r(Δstar)`
for this minimum. Finiteness is the finite-dimensional setting of the cited flow problems.

The incidence matrix here is vertex-by-edge, so conservation is `B *ᵥ Δ = 0`; the transposed
notation in the sources uses the opposite matrix convention. Edge coordinates may have either
sign, without a loopless or simple-graph hypothesis.

Sources: Li Chen et al., *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*, FOCS
(2022), arXiv:2203.00671; Jan van den Brand et al., *A Deterministic Almost-Linear Time
Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629 (problem definition); the
structural facts are derived. -/
public theorem undirected_minimum_ratio_cycle {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (end₁ end₂ : E → V) (g ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    ((∃ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ) ↔
      ∃ F : Finset E, IsCircuit end₁ end₂ F) ∧
    (∀ Δ : E → ℝ, Δ ≠ 0 → 0 < circulationLength ℓ Δ) ∧
    (∀ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ →
      IsNonzeroCirculation end₁ end₂ (-Δ) ∧
        circulationRatio g ℓ (-Δ) = -circulationRatio g ℓ Δ) ∧
    (∀ (Δ : E → ℝ) (c : ℝ), IsNonzeroCirculation end₁ end₂ Δ → 0 < c →
      IsNonzeroCirculation end₁ end₂ (c • Δ) ∧
        circulationRatio g ℓ (c • Δ) = circulationRatio g ℓ Δ) ∧
    IsCompact {Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧
      circulationLength ℓ Δ = 1} ∧
    ((¬ ∃ F : Finset E, IsCircuit end₁ end₂ F) →
      (∀ Δ : E → ℝ, orientedIncidence end₁ end₂ *ᵥ Δ = 0 →
        Δ = 0 ∧ circulationLength ℓ Δ = 0) ∧
      ¬ ∃ Δ : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δ) ∧
    ((∃ F : Finset E, IsCircuit end₁ end₂ F) →
      ∃ Δstar : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δstar ∧
        circulationLength ℓ Δstar = 1 ∧ circulationRatio g ℓ Δstar ≤ 0 ∧
        ∀ (κ : ℝ) (Δ : E → ℝ), 0 < κ → κ ≤ 1 →
          (IsApproximateMinimumRatioCycle end₁ end₂ g ℓ κ Δ ↔
            IsNonzeroCirculation end₁ end₂ Δ ∧
              circulationRatio g ℓ Δ ≤ κ * circulationRatio g ℓ Δstar))
    := by
  have hbridge : ((∃ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ) ↔
      ∃ F : Finset E, IsCircuit end₁ end₂ F) := by
    constructor
    · rintro ⟨Δ, hΔ⟩
      exact circulation_circuit end₁ end₂ Δ hΔ
    · rintro ⟨F, hF⟩
      exact circuit_circulation end₁ end₂ F hF
  refine ⟨hbridge, fun Δ hΔ => length_pos ℓ Δ hℓ hΔ,
    fun Δ hΔ => neg_circulation end₁ end₂ g ℓ Δ hΔ,
    fun Δ c hΔ hc => smul_circulation end₁ end₂ g ℓ Δ c hΔ hc,
    normalized_compact end₁ end₂ ℓ hℓ, ?_, fun h => attained end₁ end₂ g ℓ hℓ (hbridge.mpr h)⟩
  intro hforest
  have hz (Δ : E → ℝ) (hΔ : orientedIncidence end₁ end₂ *ᵥ Δ = 0) : Δ = 0 := by
    by_contra hn
    exact hforest (hbridge.mp ⟨Δ, hΔ, hn⟩)
  refine ⟨fun Δ hΔ => ⟨hz Δ hΔ, ?_⟩, ?_⟩
  · simp [hz Δ hΔ, circulationLength]
  · rintro ⟨Δ, hΔ⟩
    exact hΔ.1.2 (hz Δ hΔ.1.1)

end EndpointMapMultigraph
