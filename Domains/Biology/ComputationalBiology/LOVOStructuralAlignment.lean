/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Hull

/-!
# Criticality and alternating optimization of structural alignments

We use the STRUCTAL score, rigid displacements of `Position = EuclideanSpace ℝ (Fin 3)`,
monotone correspondences, nearest-atom correspondences and finite LOVO envelopes of
`Domains.Biology.ComputationalBiology.ProteinStructuralAlignment`. In particular,
`contDiff_dpScores` and `contDiff_nbScores` give smoothness when each displaced atom depends
smoothly on the parameter. The parametrizations take values in affine isometries, so rotation–
translation families are included without requiring reflections to be used. `IsNearest.score_le`
gives the optimal non-bijective assignment for any coordinatewise distance-decreasing score.
`lovoMin_neg` identifies the negated maximization problem, and `contDiffAt_lovoMax_of_activeMax_eq`
gives smoothness away from ties. No smoothness of the envelope at a tie is assumed.

Here the gap-state dynamic program at fixed displacement computes the actual real-valued
STRUCTAL maximum. At a local extremum of the appropriate envelope *every* active smooth
score has zero derivative. A step improving a chosen active score improves the envelope;
this alone does not bound the number of changes of correspondence. The finite bound below
is for the stronger variant that globally optimizes each chosen correspondence's displacement.
These bounds do not assert finite termination of the line search. Conversely, the explicit
Procrustes example alternates between two displacements: each least-squares fit lowers the
chosen correspondence's STRUCTAL score from 14 to 10, and reselection restores it to 14.

Source: L. Martínez, R. Andreani and J. M. Martínez, “Convergent algorithms for protein
structural alignment”, BMC Bioinformatics 8 (2007), 306, Results and Methods.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.LOVOStructuralAlignment

open Cslib.Algorithms.Lean Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
open MathlibExt.Analysis.Optimization.LowOrderValue
open Filter Topology

private theorem column_bounds (a b : List Position) (g : Position → Position)
    (c : Option ℕ × Option ℕ) : 0 ≤ matchScore a b g c ∧
      matchScore a b g c ≤ (if c.1.isSome && c.2.isSome then 20 else 0) := by
  rcases c with ⟨_ | i, _ | j⟩
  · simp [matchScore]
  · simp [matchScore]
  · simp [matchScore]
  · cases ha : a[i]? <;> cases hb : b[j]? <;>
      simp [matchScore, ha, hb, (pairScore_pos _).le, pairScore_le_twenty]

/-- For two lists of atom positions, any map of positions and any list of alignment columns,
STRUCTAL lies between minus ten times the number of gap runs and that lower bound plus twenty
times the number of two-index columns. Derived here from the pair and gap terms of Martínez,
Andreani and Martínez (2007), Results, “The STRUCTAL algorithm”, equation (1). -/
theorem structalScore_bounds (a b : List Position) (g : Position → Position) (A : Alignment ℕ) :
    structalScore a b g A ∈ Set.Icc (-(10 * (gapCount A : ℝ)))
      (20 * ((A.filter fun c => c.1.isSome && c.2.isSome).length : ℝ) - 10 * gapCount A) := by
  have sumBounds (L : Alignment ℕ) : 0 ≤ (L.map (matchScore a b g)).sum ∧
      (L.map (matchScore a b g)).sum ≤
        20 * ((L.filter fun c => c.1.isSome && c.2.isSome).length : ℝ) := by
    induction L with
    | nil => simp
    | cons c L ih =>
      obtain ⟨h₀, h₂₀⟩ := column_bounds a b g c
      constructor
      · exact add_nonneg h₀ ih.1
      · by_cases h : (c.1.isSome && c.2.isSome) = true <;>
          simp [h] at h₂₀ ⊢ <;> linarith [ih.2]
  obtain ⟨h₀, h₂₀⟩ := sumBounds A
  change _ ≤ _ - _ ∧ _ - _ ≤ _
  constructor <;> linarith

/-! ## Optimal correspondence at fixed displacement -/

private noncomputable def suffixScore (a b : List Position) (g : Position → Position)
    (p : GapState) (A : Alignment ℕ) : ℝ :=
  (A.map (matchScore a b g)).sum - 10 * gapCountAux A p

private def opening (p q : GapState) : ℝ := if p = q then 0 else -10

private theorem match_cons (a b : List Position) (g : Position → Position)
    (p : GapState) (i j : ℕ) (A : Alignment ℕ) :
    suffixScore a b g p ((some i, some j) :: A) =
      matchScore a b g (some i, some j) + suffixScore a b g .none A := by
  simp [suffixScore, gapCountAux]; ring

private theorem left_cons (a b : List Position) (g : Position → Position)
    (p : GapState) (i : ℕ) (A : Alignment ℕ) :
    suffixScore a b g p ((some i, none) :: A) = opening p .gapX + suffixScore a b g .gapX A := by
  cases p <;> simp [suffixScore, matchScore, gapCountAux, opening] <;> ring

private theorem right_cons (a b : List Position) (g : Position → Position)
    (p : GapState) (j : ℕ) (A : Alignment ℕ) :
    suffixScore a b g p ((none, some j) :: A) = opening p .gapY + suffixScore a b g .gapY A := by
  cases p <;> simp [suffixScore, matchScore, gapCountAux, opening] <;> ring

/-- For two atom lists and a position map, the fixed-displacement DP continuation takes a fuel,
two lists of remaining indices and the previous gap state. Zero fuel or two empty lists scores
zero. Otherwise it maximizes over the available first columns, using the STRUCTAL match score,
charging ten for a new gap run and zero for an extension. A match with an out-of-range index
contributes zero. Derived here from the DP-LS correspondence step of Martínez, Andreani and
Martínez (2007), Algorithms. -/
noncomputable def structalDPFrom (a b : List Position) (g : Position → Position) :
    ℕ → List ℕ → List ℕ → GapState → ℝ
  | 0, _, _, _ => 0
  | _ + 1, [], [], _ => 0
  | n + 1, [], _ :: js, p => (if p = .gapY then 0 else -10) + structalDPFrom a b g n [] js .gapY
  | n + 1, _ :: is, [], p => (if p = .gapX then 0 else -10) + structalDPFrom a b g n is [] .gapX
  | n + 1, i :: is, j :: js, p =>
      max (max (matchScore a b g (some i, some j) + structalDPFrom a b g n is js .none)
        ((if p = .gapX then 0 else -10) + structalDPFrom a b g n is (j :: js) .gapX))
        ((if p = .gapY then 0 else -10) + structalDPFrom a b g n (i :: is) js .gapY)

private def Best {α : Type*} (w : α → ℝ) (L : List α) (v : ℝ) : Prop :=
  (∃ u ∈ L, w u = v) ∧ ∀ u ∈ L, w u ≤ v

private theorem Best.prependColumn {α : Type*} {w w' : α → ℝ} {L : List α} {v c : ℝ}
    (h : Best w L v) (g : α → α) (hg : ∀ u, w' (g u) = c + w u) :
    Best w' (L.map g) (c + v) := by
  obtain ⟨⟨u, hu, he⟩, hb⟩ := h
  refine ⟨⟨g u, List.mem_map.mpr ⟨u, hu, rfl⟩, by rw [hg, he]⟩, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [hg]; exact add_le_add_right (hb z hz) c

private theorem Best.append {α : Type*} {w : α → ℝ} {L M : List α} {u v : ℝ}
    (h : Best w L u) (h' : Best w M v) : Best w (L ++ M) (max u v) := by
  constructor
  · rcases le_total u v with huv | hvu
    · obtain ⟨y, hy, he⟩ := h'.1
      exact ⟨y, List.mem_append_right _ hy, he.trans (max_eq_right huv).symm⟩
    · obtain ⟨y, hy, he⟩ := h.1
      exact ⟨y, List.mem_append_left _ hy, he.trans (max_eq_left hvu).symm⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (h.2 y hy).trans (le_max_left _ _)
    · exact (h'.2 y hy).trans (le_max_right _ _)

private theorem dp_best (a b : List Position) (g : Position → Position)
    (n : ℕ) (I J : List ℕ) (p : GapState) (hn : I.length + J.length < n) :
    Best (suffixScore a b g p) (alignmentsAux n I J) (structalDPFrom a b g n I J p) := by
  induction n generalizing I J p with
  | zero => omega
  | succ n ih =>
    cases I with
    | nil =>
      cases J with
      | nil => simp [Best, structalDPFrom, alignmentsAux, suffixScore, gapCountAux]
      | cons j js =>
        exact (ih [] js .gapY (by simp_all)).prependColumn _ (right_cons a b g p j)
    | cons i is =>
      cases J with
      | nil => exact (ih is [] .gapX (by simp_all)).prependColumn _ (left_cons a b g p i)
      | cons j js =>
        simp only [List.length_cons] at hn
        have hm := (ih is js .none (by omega)).prependColumn _ (match_cons a b g p i j)
        have hl := (ih is (j :: js) .gapX (by simp; omega)).prependColumn _ (left_cons a b g p i)
        have hr := (ih (i :: is) js .gapY (by simp; omega)).prependColumn _ (right_cons a b g p j)
        exact (hm.append hl).append hr

/-- For lists `a,b` of atom positions and a displacement map `g`, the STRUCTAL dynamic program
starts on their full index lists with no open gap. It takes the maximum over a match and the two
gap moves when both lists are nonempty, scoring each gap opening `−10` and its extensions `0`.
This real-valued recurrence models the fixed-orientation DP-LS correspondence step in Martínez,
Andreani and Martínez (2007), Algorithms; the representation is derived here. -/
noncomputable def structalDP (a b : List Position) (g : Position → Position) : ℝ :=
  structalDPFrom a b g (a.length + b.length + 1) (List.range a.length) (List.range b.length) .none

/-- For any two lists of atom positions, any parametrization of rigid displacements and any
parameter, the fixed-displacement dynamic program equals the upper envelope over all monotone
bijective correspondences. Derived here for the real STRUCTAL score from the DP-LS step in
Martínez, Andreani and Martínez (2007), Results and Algorithms. -/
theorem structalDP_eq_lovoMax {E : Type*} (a b : List Position)
    (ρ : E → Position ≃ᵃⁱ[ℝ] Position) (x : E) :
    structalDP a b (ρ x) = lovoMax (dpScores a b ρ) x := by
  let I := List.range a.length
  let J := List.range b.length
  have h : Best (structalScore a b (ρ x)) (alignments I J) (structalDP a b (ρ x)) := by
    have he : suffixScore a b (ρ x) .none = structalScore a b (ρ x) := by
      funext A
      simp [suffixScore, structalScore, gapCount]
    simpa [he, I, J, structalDP, alignments] using
      dp_best a b (ρ x) (I.length + J.length + 1) I J .none (by omega)
  obtain ⟨A, hA, hval⟩ := h.1
  obtain ⟨C, hC⟩ := exists_mem_activeMax (dpScores a b ρ) x
  apply le_antisymm
  · rw [← hval]
    exact le_lovoMax (dpScores a b ρ) x ⟨A, (mem_alignments I J A).mp hA⟩
  · rw [← (show dpScores a b ρ C x = lovoMax (dpScores a b ρ) x from hC)]
    exact h.2 C.val ((mem_alignments I J C.val).mpr C.property)

/-! ## Extremal displacements -/

section Criticality

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem activeMin_zero {f : ι → E → ℝ} {x : E} (hx : IsLocalMin (lovoMin f) x)
    {i : ι} (hi : i ∈ activeMin f x) (hd : DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (f i) (0 : E →L[ℝ] ℝ) x := by
  have hm : IsLocalMin (f i) x := by
    filter_upwards [hx] with y hy
    calc f i x = lovoMin f x := hi
      _ ≤ lovoMin f y := hy
      _ ≤ f i y := lovoMin_le f y i
  simpa [hm.fderiv_eq_zero] using hd.hasFDerivAt

private theorem activeMax_zero {f : ι → E → ℝ} {x : E} (hx : IsLocalMax (lovoMax f) x)
    {i : ι} (hi : i ∈ activeMax f x) (hd : DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (f i) (0 : E →L[ℝ] ℝ) x := by
  have hm : IsLocalMax (f i) x := by
    filter_upwards [hx] with y hy
    calc f i y ≤ lovoMax f y := le_lovoMax f y i
      _ ≤ lovoMax f x := hy
      _ = f i x := (show f i x = lovoMax f x from hi).symm
  simpa [hm.fderiv_eq_zero] using hd.hasFDerivAt

variable [CompleteSpace E]

/-- For a nonempty finite score family on a real Hilbert space, if its lower envelope has a local
minimum at `x` and every minimizing branch is differentiable there, every such branch has zero
gradient at `x`, and `x` is LOVO critical. Derived here by applying Fermat's rule to the active
scores of Martínez, Andreani and Martínez (2007), Methods. -/
private theorem critical_of_localMin {f : ι → E → ℝ} {x : E} (hx : IsLocalMin (lovoMin f) x)
    (hd : ∀ i ∈ activeMin f x, DifferentiableAt ℝ (f i) x) :
    (∀ i ∈ activeMin f x, gradient (f i) x = 0) ∧ IsCritical f x := by
  have hz := fun i hi => activeMin_zero hx hi (hd i hi)
  obtain ⟨i, hi⟩ := exists_mem_activeMin f x
  exact ⟨fun j hj => by simp [gradient, (hz j hj).fderiv], ⟨i, hi, hz i hi⟩⟩

/-- For a nonempty finite score family on a real Hilbert space, if its upper envelope has a local
maximum at `x` and every maximizing branch is differentiable there, all its active gradients
vanish at `x`, and `x` is max-critical. Derived here from the maximizing form of the LOVO model
of Martínez, Andreani and Martínez (2007), Results. -/
private theorem critical_of_localMax {f : ι → E → ℝ} {x : E} (hx : IsLocalMax (lovoMax f) x)
    (hd : ∀ i ∈ activeMax f x, DifferentiableAt ℝ (f i) x) :
    (∀ i ∈ activeMax f x, gradient (f i) x = 0) ∧ IsMaxCritical f x := by
  have hz := fun i hi => activeMax_zero hx hi (hd i hi)
  obtain ⟨i, hi⟩ := exists_mem_activeMax f x
  exact ⟨fun j hj => by simp [gradient, (hz j hj).fderiv], ⟨i, hi, hz i hi⟩⟩

/-- For a nonempty finite score family on a real Hilbert space, a LOVO critical point of the
lower envelope is Clarke stationary, and zero belongs to the convex hull of the gradients of
the minimizing branches there. Clarke stationarity is from Martínez, Andreani and Martínez
(2007), Methods; the active-gradient hull membership is derived here from the critical witness. -/
private theorem stationary_of_critical {f : ι → E → ℝ} {x : E} (h : IsCritical f x) :
    IsClarkeStationary (lovoMin f) x ∧
      (0 : E) ∈ convexHull ℝ ((fun i => gradient (f i) x) '' activeMin f x) := by
  refine ⟨h.isClarkeStationary, subset_convexHull ℝ _ ?_⟩
  obtain ⟨i, hi, h₀⟩ := h
  exact ⟨i, hi, by simp [gradient, h₀.fderiv]⟩

end Criticality

/-- For two atom lists, a rigid displacement parametrization, a monotone correspondence and a
parameter, its minimization score is minus the correspondence's STRUCTAL score after displacement.
Source: Martínez, Andreani and Martínez (2007), Methods, minimization form of LOVO. -/
noncomputable abbrev negStructalScore {E : Type*} (a b : List Position)
    (ρ : E → Position ≃ᵃⁱ[ℝ] Position) (A : Correspondence a.length b.length) (x : E) : ℝ :=
  -dpScores a b ρ A x

section SmoothDisplacements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (a b : List Position) {ρ : E → Position ≃ᵃⁱ[ℝ] Position}

/-- For two atom lists parametrized by rigid motions on a real Hilbert space, assume every
point's displaced position is continuously differentiable in the parameter. At a local minimum
of the lower envelope of the negated STRUCTAL scores, every minimizing correspondence has zero
gradient for its negated score, and the parameter is LOVO critical. Derived here from the
minimization model of Martínez, Andreani and Martínez (2007), Methods, by Fermat's rule. -/
theorem negStructalScore_localMin (hρ : ∀ q, ContDiff ℝ 1 fun y => ρ y q) {x : E}
    (hx : IsLocalMin (lovoMin (negStructalScore a b ρ)) x) :
    (∀ A ∈ activeMin (negStructalScore a b ρ) x, gradient (negStructalScore a b ρ A) x = 0) ∧
      IsCritical (negStructalScore a b ρ) x := by
  apply critical_of_localMin hx
  intro A _
  exact ((contDiff_dpScores a b hρ A).neg.differentiable one_ne_zero).differentiableAt

/-- For two atom lists parametrized by rigid motions on a real Hilbert space, assume every
point's displaced position is continuously differentiable. If a correspondence attains the
minimum of the negated STRUCTAL scores at `x` and its negated score has zero gradient there,
`x` is LOVO critical and Clarke stationary for that lower envelope. Zero also lies in the convex
hull of its active negated-score gradients. The regularity ensures each branch is differentiable.
Source: Martínez, Andreani and Martínez (2007), Methods, for criticality and Clarke stationarity;
the hull membership is derived here from the active witness. -/
theorem negStructalScore_stationary (hρ : ∀ q, ContDiff ℝ 1 fun y => ρ y q) {x : E}
    (hc : ∃ A ∈ activeMin (negStructalScore a b ρ) x, gradient (negStructalScore a b ρ A) x = 0) :
    IsCritical (negStructalScore a b ρ) x ∧
      IsClarkeStationary (lovoMin (negStructalScore a b ρ)) x ∧
      (0 : E) ∈ convexHull ℝ ((fun A => gradient (negStructalScore a b ρ A) x) ''
        activeMin (negStructalScore a b ρ) x) := by
  obtain ⟨A, hA, hz⟩ := hc
  have hd : DifferentiableAt ℝ (negStructalScore a b ρ A) x :=
    ((contDiff_dpScores a b hρ A).neg.differentiable one_ne_zero).differentiableAt
  have hg : HasGradientAt (negStructalScore a b ρ A) 0 x := hz ▸ hd.hasGradientAt
  have h : IsCritical (negStructalScore a b ρ) x :=
    ⟨A, hA, by simpa using hg.hasFDerivAt⟩
  exact ⟨h, stationary_of_critical h⟩

end SmoothDisplacements

/-- For two atom lists and a rigid displacement parametrization on a real Hilbert space, suppose
that each displaced position depends continuously differentiably on the parameter. At any local
maximum of the dynamic program's value, all maximizing correspondence scores have zero gradient.
The parameter is LOVO max-critical and the value function is Clarke stationary there. Derived
here from the STRUCTAL and LOVO models of Martínez, Andreani and Martínez (2007), Results and
Methods. -/
theorem structalDP_localMax {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a b : List Position) {ρ : E → Position ≃ᵃⁱ[ℝ] Position}
    (hρ : ∀ q, ContDiff ℝ 1 fun y => ρ y q) {x : E}
    (hx : IsLocalMax (fun y => structalDP a b (ρ y)) x) :
    (∀ A ∈ activeMax (dpScores a b ρ) x, gradient (dpScores a b ρ A) x = 0) ∧
      IsMaxCritical (dpScores a b ρ) x ∧ IsClarkeStationary (fun y => structalDP a b (ρ y)) x := by
  have he : (fun y => structalDP a b (ρ y)) = lovoMax (dpScores a b ρ) :=
    funext (structalDP_eq_lovoMax a b ρ)
  rw [he] at hx ⊢
  obtain ⟨hz, hc⟩ := critical_of_localMax hx fun A _ =>
    ((contDiff_dpScores a b hρ A).differentiable one_ne_zero).differentiableAt
  exact ⟨hz, hc, hc.isClarkeStationary⟩

/-- For a finite nonempty score family on any parameter space, suppose a branch is active at each
iterate and the displacement step does not lower its score. The envelope values are then
nondecreasing. Derived here from the active-step inequality of Martínez, Andreani and Martínez
(2007), Results, allowing equality. -/
private theorem monotone_of_active_steps {ι E : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {x : ℕ → E} {ν : ℕ → ι} (ha : ∀ k, ν k ∈ activeMax f (x k))
    (hs : ∀ k, f (ν k) (x k) ≤ f (ν k) (x (k + 1))) : Monotone fun k => lovoMax f (x k) :=
  monotone_nat_of_le_succ fun k => lovoMax_le_of_mem_activeMax (ha k) (hs k)

/-- For `N` steps of a nonempty finite family of real scores on any parameter space, suppose
at each step the chosen correspondence is active, its score strictly improves, and the new
displacement globally maximizes that correspondence's score. The `N` chosen correspondences
are distinct, so `N` is at most their total number. Derived here for exact displacement fits;
Martínez, Andreani and Martínez (2007), Results, only requires improvement for its ascent step. -/
private theorem exact_ascent_bound {ι E : Type*} [Fintype ι] [Nonempty ι] (N : ℕ)
    {f : ι → E → ℝ} {x : ℕ → E} {ν : ℕ → ι}
    (ha : ∀ k < N, ν k ∈ activeMax f (x k))
    (hs : ∀ k < N, f (ν k) (x k) < f (ν k) (x (k + 1)))
    (hfit : ∀ k < N, ∀ y, f (ν k) y ≤ f (ν k) (x (k + 1))) :
    Function.Injective (fun k : Fin N => ν k) ∧ N ≤ Fintype.card ι := by
  have chain (j : ℕ) : ∀ k ≤ j, j ≤ N → lovoMax f (x k) ≤ lovoMax f (x j) := by
    induction j with
    | zero => intro k hk _; simp [Nat.le_zero.mp hk]
    | succ j ih =>
      intro k hk hj
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact (ih k (by omega) (by omega)).trans
          (lovoMax_lt_of_mem_activeMax (ha j (by omega)) (hs j (by omega))).le
  have distinct (k j : Fin N) (hkj : k < j) : ν k ≠ ν j := by
    intro he
    have hk : k.val + 1 ≤ j.val := hkj
    have hl := (le_lovoMax f (x (k.val + 1)) (ν k)).trans (chain j _ hk j.isLt.le)
    have hj : f (ν j) (x j) = lovoMax f (x j) := ha j j.isLt
    rw [← hj, he] at hl
    have hu := hfit k k.isLt (x (j.val + 1))
    rw [he] at hu
    exact (not_lt_of_ge hu) (hl.trans_lt (hs j j.isLt))
  have hinj : Function.Injective fun k : Fin N => ν k := by
    intro k j he
    rcases lt_trichotomy k j with h | h | h
    · exact (distinct k j h he).elim
    · exact h
    · exact (distinct j k h he.symm).elim
  exact ⟨hinj, by simpa using Fintype.card_le_of_injective _ hinj⟩

/-- For a nonempty finite family of scores on any parameter space, suppose each chosen index is
active, each displacement update globally maximizes that branch, and changing index at the new
displacement requires a strict score gain there over the old index. Then only finitely many
iterations change the chosen index, even if there are idle steps. Derived here for exact fits
and strict tie handling, not claimed for the line search of Martínez, Andreani and Martínez
(2007), Results. -/
private theorem finite_switches_of_exact_fit {ι E : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {x : ℕ → E} {ν : ℕ → ι} (ha : ∀ k, ν k ∈ activeMax f (x k))
    (hfit : ∀ k y, f (ν k) y ≤ f (ν k) (x (k + 1)))
    (hs : ∀ k, ν (k + 1) ≠ ν k → f (ν k) (x (k + 1)) < f (ν (k + 1)) (x (k + 1))) :
    {k : ℕ | ν (k + 1) ≠ ν k}.Finite := by
  let S := {k : ℕ | ν (k + 1) ≠ ν k}
  have hm := monotone_of_active_steps ha (fun k => hfit k (x k))
  have distinct (k j : S) (hkj : k.val < j.val) : ν k ≠ ν j := by
    intro he
    have h := hs k k.property
    have h₁ : f (ν (k.val + 1)) (x (k.val + 1)) = lovoMax f (x (k.val + 1)) := ha _
    have h₂ : f (ν j) (x j) = lovoMax f (x j) := ha _
    have up : f (ν k) (x (k.val + 1)) < lovoMax f (x j) :=
      (h.trans_le h₁.le).trans_le (hm (show k.val + 1 ≤ j.val from hkj))
    rw [← h₂, ← he] at up
    exact (not_lt_of_ge (hfit k (x j))) up
  have hi : Function.Injective (fun k : S => ν k) := by
    intro k j he
    rcases lt_trichotomy k.val j.val with h | h | h
    · exact (distinct k j h he).elim
    · exact Subtype.ext h
    · exact (distinct j k h he.symm).elim
  let : Finite S := Finite.of_injective _ hi
  exact Set.toFinite S

section AlignmentAscent

variable {E : Type*} (a b : List Position) (ρ : E → Position ≃ᵃⁱ[ℝ] Position)
  {x : ℕ → E} {ν : ℕ → Correspondence a.length b.length}

/-- For two atom lists and any rigid displacement parametrization, if every iterate selects a
maximizing correspondence and the next displacement does not lower that correspondence's
STRUCTAL score, the optimal DP scores form a nondecreasing sequence. Derived here from the
active-score ascent argument of Martínez, Andreani and Martínez (2007), Results, allowing ties. -/
theorem structalDP_monotone (ha : ∀ k, ν k ∈ activeMax (dpScores a b ρ) (x k))
    (hs : ∀ k, dpScores a b ρ (ν k) (x k) ≤ dpScores a b ρ (ν k) (x (k + 1))) :
    Monotone fun k => structalDP a b (ρ (x k)) := by
  simpa only [structalDP_eq_lovoMax a b ρ] using monotone_of_active_steps ha hs

/-- For two atom lists and any rigid displacement parametrization, suppose each of the first `N`
steps selects a maximizing correspondence, strictly improves its STRUCTAL score and attains its
maximum over all parameters at the new displacement. These `N` correspondences are distinct, so
`N` is at most the number of monotone correspondences between the two index sequences. Derived
here for exact fits, not for the line search of Martínez, Andreani and Martínez (2007),
Algorithms. -/
theorem structal_exact_ascent_bound (N : ℕ) (ha : ∀ k < N, ν k ∈ activeMax (dpScores a b ρ) (x k))
    (hs : ∀ k < N, dpScores a b ρ (ν k) (x k) < dpScores a b ρ (ν k) (x (k + 1)))
    (hfit : ∀ k < N, ∀ y, dpScores a b ρ (ν k) y ≤ dpScores a b ρ (ν k) (x (k + 1))) :
    Function.Injective (fun k : Fin N => ν k) ∧
      N ≤ Fintype.card (Correspondence a.length b.length) :=
  exact_ascent_bound N ha hs hfit

/-- For two atom lists and any rigid displacement parametrization, suppose each chosen
correspondence is maximizing and the next displacement attains its best STRUCTAL score over
all parameters. If switching at that displacement requires a strict score gain over the old
correspondence, only finitely many iterations switch. Derived here for exact fits and strict
reselection; Martínez, Andreani and Martínez (2007), Algorithms, use a line search instead. -/
theorem structal_finite_switches (ha : ∀ k, ν k ∈ activeMax (dpScores a b ρ) (x k))
    (hfit : ∀ k y, dpScores a b ρ (ν k) y ≤ dpScores a b ρ (ν k) (x (k + 1)))
    (hs : ∀ k, ν (k + 1) ≠ ν k →
      dpScores a b ρ (ν k) (x (k + 1)) < dpScores a b ρ (ν (k + 1)) (x (k + 1))) :
    {k : ℕ | ν (k + 1) ≠ ν k}.Finite :=
  finite_switches_of_exact_fit ha hfit hs

end AlignmentAscent

/-! ## An oscillating RMSD-based alternation -/

private noncomputable def axis (s : ℝ) : Position := s • EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def shift (s : ℝ) : Position ≃ᵃⁱ[ℝ] Position :=
  AffineIsometryEquiv.constVAdd ℝ Position (axis s)

private theorem shift_axis (s t : ℝ) : shift s (axis t) = axis (s + t) := by
  simp [shift, axis, add_smul]

private theorem axis_dist (s t : ℝ) : dist (axis s) (axis t) = |s - t| := by
  simp [axis, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]

private noncomputable def fixed : List Position := [axis (-2.24), axis 3.24, axis 0, axis 5.48]
private noncomputable def moving : List Position := [axis 0, axis 1]

private def front : Correspondence fixed.length moving.length :=
  ⟨[(some 0, some 0), (some 1, some 1), (some 2, none), (some 3, none)], by
    unfold IsAlignment; decide⟩
private def back : Correspondence fixed.length moving.length :=
  ⟨[(some 0, none), (some 1, none), (some 2, some 0), (some 3, some 1)], by
    unfold IsAlignment; decide⟩

private theorem fit_lower (p q : ℝ) (hpq : |p - q| = 5.48) (g : Position ≃ᵃⁱ[ℝ] Position) :
    2 * 2.24 ^ 2 ≤ dist (axis p) (g (axis 0)) ^ 2 + dist (axis q) (g (axis 1)) ^ 2 := by
  have ht := dist_triangle4 (axis p) (g (axis 0)) (g (axis 1)) (axis q)
  rw [g.dist_map, axis_dist, axis_dist, hpq, dist_comm (g (axis 1))] at ht
  norm_num at ht
  have hs : 4.48 ≤ dist (axis p) (g (axis 0)) + dist (axis q) (g (axis 1)) := by linarith
  nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4.48) hs,
    sq_nonneg (dist (axis p) (g (axis 0)) - dist (axis q) (g (axis 1)))]

private theorem cycle_fits :
    IsProcrustesSuperposition fixed moving front.val (shift 0) ∧
      IsProcrustesSuperposition fixed moving back.val (shift 2.24) := by
  constructor <;> intro g
  · have h := fit_lower (-2.24) 3.24 (by norm_num) g
    norm_num [sumSqDist, fixed, moving, front, shift_axis, axis_dist] at h ⊢
    exact h
  · have h := fit_lower 0 5.48 (by norm_num) g
    norm_num [sumSqDist, fixed, moving, back, shift_axis, axis_dist] at h ⊢
    exact h

private theorem cycle_scores :
    dpScores fixed moving shift front 0 = 10 ∧ dpScores fixed moving shift back 0 = 14 ∧
    dpScores fixed moving shift front 2.24 = 14 ∧ dpScores fixed moving shift back 2.24 = 10 := by
  norm_num [dpScores, structalScore, fixed, moving, front, back, matchScore, gapCount,
    gapCountAux, shift_axis, axis_dist, pairScore]

private theorem cycle_values : structalDP fixed moving (shift 0) = 14 ∧
    structalDP fixed moving (shift 2.24) = 14 := by
  norm_num [structalDP, fixed, moving, List.range_succ, structalDPFrom, matchScore,
    shift_axis, axis_dist, pairScore]

/-- There exist four fixed and two moving atom positions, two correspondences and a rigid-motion
family such that one correspondence is active at parameter $0$ and the other at $2.24$.
A least-squares fit for each takes it to the other parameter and lowers its own STRUCTAL score
from $14$ to $10$. Derived here as an explicit two-cycle illustrating the Procrustes oscillation
described by Martínez, Andreani and Martínez (2007), Results and Discussion, “General
methodological principles”, “The STRUCTAL algorithm”. -/
theorem exists_procrustes_cycle : ∃ (a b : List Position) (A B : Correspondence a.length b.length)
    (ρ : ℝ → Position ≃ᵃⁱ[ℝ] Position), a.length = 4 ∧ b.length = 2 ∧
      A ∈ activeMax (dpScores a b ρ) 0 ∧ IsProcrustesSuperposition a b A.val (ρ 2.24) ∧
      B ∈ activeMax (dpScores a b ρ) 2.24 ∧ IsProcrustesSuperposition a b B.val (ρ 0) ∧
      dpScores a b ρ A 0 = 14 ∧ dpScores a b ρ A 2.24 = 10 ∧
      dpScores a b ρ B 2.24 = 14 ∧ dpScores a b ρ B 0 = 10 := by
  obtain ⟨hF₀, hB₀, hF₁, hB₁⟩ := cycle_scores
  refine ⟨fixed, moving, back, front, shift, rfl, rfl, ?_, cycle_fits.2, ?_, cycle_fits.1,
    hB₀, hB₁, hF₁, hF₀⟩
  · change dpScores fixed moving shift back 0 = _
    rw [← structalDP_eq_lovoMax, cycle_values.1, hB₀]
  · change dpScores fixed moving shift front 2.24 = _
    rw [← structalDP_eq_lovoMax, cycle_values.2, hF₁]

end Domains.Biology.ComputationalBiology.LOVOStructuralAlignment
