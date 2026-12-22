/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral

/-!
# The semilinear invariant problem

Fijalkow, Lefaucheux, Ohlmann, Ouaknine, Pouly and Worrell, *On the Monniaux Problem in Abstract
Interpretation*, SAS 2019, LNCS 11822, pp. 162–180 (Sections 1 and 3 of arXiv:1907.08257v1),
define the semilinear invariant problem: given square matrices `A₁, …, Aₖ` and points `x, y`
with algebraic entries, is there a semilinear set containing `x`, mapped into itself by every
`Aᵢ`, and avoiding `y`? It is the Monniaux problem for affine programs without guards.

* `HalfSpace`, `IsSemilinear`: semilinear subsets of `ℝⁿ`, as finite unions of finite
  intersections of half-spaces `{z | u ⬝ z ≥ a}` or `{z | u ⬝ z > a}` with real algebraic
  coefficients.
* `LinFormula`, `IsBooleanSemilinear`: the sets of real solutions of finite Boolean combinations
  of such linear inequalities.
* `realify`, `IsComplexSemilinear`: semilinear subsets of `ℂᵈ`, through `ℂᵈ ≅ ℝ²ᵈ`.
* `Instance`, `IsSeparatingInvariant`, `HasSeparatingInvariant`: instances, separating
  invariants and the question the problem asks.
* `Instance.IsReach`, `Instance.reachable`, `Instance.IsRobust`,
  `HasClosedSeparatingInvariant`, `OrbitInstance`: reach instances, robust instances, the
  closed variant and Orbit instances.
* `isSemilinear_iff_isBooleanSemilinear_and_not_isReach`: the two descriptions of semilinear
  sets agree, and a separating invariant exists only for non-reach instances.

The complement of a half-space is a half-space (`HalfSpace.compl`), so induction on a Boolean
combination shows that its solution set and the complement of that set are both finite unions of
polyhedra; conversely a finite union of polyhedra is the disjunction of the conjunctions of its
constraints. A separating invariant contains every point `M x` with `M` in the generated
semigroup, so it cannot avoid `y` when `M x = y`.
-/

@[expose] public section

open Matrix

namespace Cslib.SemilinearInvariant

/-- A half-space constraint on `ℝⁿ`: the non-strict inequality `u ⬝ z ≥ a`, or the strict
inequality `u ⬝ z > a` when `strict` holds. -/
structure HalfSpace (n : ℕ) where
  /-- The coefficient vector `u`. -/
  u : Fin n → ℝ
  /-- The constant `a`. -/
  a : ℝ
  /-- Whether the inequality is strict (`>`) rather than non-strict (`≥`). -/
  strict : Bool

namespace HalfSpace

variable {n : ℕ}

/-- The coefficients of the constraint are real algebraic numbers. -/
def HasAlgebraicCoeffs (h : HalfSpace n) : Prop :=
  (∀ i, IsAlgebraic ℚ (h.u i)) ∧ IsAlgebraic ℚ h.a

/-- The set of points of `ℝⁿ` satisfying the constraint. -/
def carrier (h : HalfSpace n) : Set (Fin n → ℝ) :=
  {z | if h.strict then h.a < h.u ⬝ᵥ z else h.a ≤ h.u ⬝ᵥ z}

end HalfSpace

/-- A subset of `ℝⁿ` is *semilinear* if it is a finite union of polyhedra, each a finite
intersection of half-spaces `{z | u ⬝ z ≥ a}` or `{z | u ⬝ z > a}` whose coefficients `u` and
`a` are real algebraic numbers. -/
def IsSemilinear {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ P : List (List (HalfSpace n)), (∀ p ∈ P, ∀ h ∈ p, h.HasAlgebraicCoeffs) ∧
    S = ⋃ p ∈ P, ⋂ h ∈ p, h.carrier

/-- Finite Boolean combinations of linear inequalities `u ⬝ z ≥ a` and `u ⬝ z > a` on `ℝⁿ`. -/
inductive LinFormula (n : ℕ) where
  /-- A single linear inequality. -/
  | atom (h : HalfSpace n)
  /-- Negation. -/
  | not (φ : LinFormula n)
  /-- Conjunction. -/
  | and (φ ψ : LinFormula n)
  /-- Disjunction. -/
  | or (φ ψ : LinFormula n)

namespace LinFormula

variable {n : ℕ}

/-- Every linear inequality occurring in the formula has real algebraic coefficients. -/
def HasAlgebraicCoeffs : LinFormula n → Prop
  | atom h => h.HasAlgebraicCoeffs
  | not φ => φ.HasAlgebraicCoeffs
  | and φ ψ => φ.HasAlgebraicCoeffs ∧ ψ.HasAlgebraicCoeffs
  | or φ ψ => φ.HasAlgebraicCoeffs ∧ ψ.HasAlgebraicCoeffs

/-- The set of real solutions of the formula. -/
def solutions : LinFormula n → Set (Fin n → ℝ)
  | atom h => h.carrier
  | not φ => φ.solutionsᶜ
  | and φ ψ => φ.solutions ∩ ψ.solutions
  | or φ ψ => φ.solutions ∪ ψ.solutions

end LinFormula

/-- A subset of `ℝⁿ` is the set of real solutions of a finite Boolean combination of linear
inequalities with real algebraic coefficients. -/
def IsBooleanSemilinear {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : LinFormula n, φ.HasAlgebraicCoeffs ∧ S = φ.solutions

/-- The identification of `ℂᵈ` with `ℝ²ᵈ`: real parts followed by imaginary parts. -/
def realify {d : ℕ} (z : Fin d → ℂ) : Fin (d + d) → ℝ :=
  Fin.append (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- A subset of `ℂᵈ` is semilinear if its image in `ℝ²ᵈ` under `realify` is semilinear. -/
def IsComplexSemilinear {d : ℕ} (I : Set (Fin d → ℂ)) : Prop :=
  IsSemilinear (realify '' I)

/-- An instance of the semilinear invariant problem in dimension `d` with `k` matrices: square
matrices `A₁, …, Aₖ ∈ 𝔸^{d×d}` and points `x, y ∈ 𝔸ᵈ`, where `𝔸 ⊆ ℂ` is the field of algebraic
numbers. The source encodes each algebraic number by its minimal polynomial over `ℤ` and a
numerical approximation isolating that root; here the numbers themselves are recorded. -/
structure Instance (d k : ℕ) where
  /-- The matrices `A₁, …, Aₖ`. -/
  A : Fin k → Matrix (Fin d) (Fin d) ℂ
  /-- The initial point `x`. -/
  x : Fin d → ℂ
  /-- The target point `y`. -/
  y : Fin d → ℂ
  /-- The entries of every `Aᵢ` are algebraic numbers. -/
  algebraic_A : ∀ i p q, IsAlgebraic ℚ (A i p q)
  /-- The entries of `x` are algebraic numbers. -/
  algebraic_x : ∀ p, IsAlgebraic ℚ (x p)
  /-- The entries of `y` are algebraic numbers. -/
  algebraic_y : ∀ p, IsAlgebraic ℚ (y p)

namespace Instance

variable {d k : ℕ}

/-- `P` is a *reach instance*: `M x = y` for some `M` in the semigroup generated by
`A₁, …, Aₖ`. Otherwise it is a *non-reach instance*. -/
def IsReach (P : Instance d k) : Prop :=
  ∃ M ∈ Subsemigroup.closure (Set.range P.A), M *ᵥ P.x = P.y

/-- The points reachable from `x`: the images `M x` for `M` in the monoid generated by
`A₁, …, Aₖ` (the identity giving `x` itself). -/
def reachable (P : Instance d k) : Set (Fin d → ℂ) :=
  {z | ∃ M ∈ Submonoid.closure (Set.range P.A), M *ᵥ P.x = z}

/-- `P` is *robust*: the target `y` does not lie in the closure of the set of points reachable
from `x`. -/
def IsRobust (P : Instance d k) : Prop :=
  P.y ∉ closure P.reachable

end Instance

/-- Instances with a single matrix (`k = 1`) are *Orbit instances*. -/
abbrev OrbitInstance (d : ℕ) := Instance d 1

/-- A *separating invariant* for the instance `P` is a semilinear set `I ⊆ ℂᵈ` with `x ∈ I`,
`Aᵢ I ⊆ I` for every `i`, and `y ∉ I`. -/
def IsSeparatingInvariant {d k : ℕ} (P : Instance d k) (I : Set (Fin d → ℂ)) : Prop :=
  IsComplexSemilinear I ∧ P.x ∈ I ∧ (∀ i, Set.MapsTo (P.A i).mulVec I I) ∧ P.y ∉ I

/-- The *semilinear invariant problem* asks, for an instance `P`, whether a separating
invariant exists (Fijalkow, Lefaucheux, Ohlmann, Ouaknine, Pouly and Worrell, SAS 2019,
Section 3). -/
def HasSeparatingInvariant {d k : ℕ} (P : Instance d k) : Prop :=
  ∃ I, IsSeparatingInvariant P I

/-- The closed variant of the problem: a topologically closed separating invariant exists. -/
def HasClosedSeparatingInvariant {d k : ℕ} (P : Instance d k) : Prop :=
  ∃ I, IsClosed I ∧ IsSeparatingInvariant P I

namespace HalfSpace

variable {n : ℕ}

/-- The complementary constraint: `u ⬝ z ≥ a` becomes `(-u) ⬝ z > -a`, and `u ⬝ z > a` becomes
`(-u) ⬝ z ≥ -a`. -/
def compl (h : HalfSpace n) : HalfSpace n := ⟨-h.u, -h.a, !h.strict⟩

/-- The complementary constraint cuts out the complement of the half-space. -/
theorem carrier_compl (h : HalfSpace n) : h.compl.carrier = h.carrierᶜ := by
  obtain ⟨u, a, s⟩ := h
  ext z
  cases s <;> simp [compl, carrier, neg_dotProduct]

theorem HasAlgebraicCoeffs.compl {h : HalfSpace n} (hh : h.HasAlgebraicCoeffs) :
    h.compl.HasAlgebraicCoeffs :=
  ⟨fun i => (hh.1 i).neg, hh.2.neg⟩

/-- The constraint `0 ⬝ z ≥ 0`, which every point satisfies. -/
def top : HalfSpace n := ⟨0, 0, false⟩

theorem carrier_top : (top : HalfSpace n).carrier = Set.univ := by
  ext z
  simp [top, carrier]

theorem hasAlgebraicCoeffs_top : (top : HalfSpace n).HasAlgebraicCoeffs :=
  ⟨fun _ => isAlgebraic_zero, isAlgebraic_zero⟩

end HalfSpace

section Semilinear

variable {n : ℕ}

theorem isSemilinear_carrier {h : HalfSpace n} (hh : h.HasAlgebraicCoeffs) :
    IsSemilinear h.carrier :=
  ⟨[[h]], by simpa using hh, by simp⟩

theorem IsSemilinear.union {S T : Set (Fin n → ℝ)} (hS : IsSemilinear S)
    (hT : IsSemilinear T) : IsSemilinear (S ∪ T) := by
  obtain ⟨P, hP, rfl⟩ := hS
  obtain ⟨Q, hQ, rfl⟩ := hT
  refine ⟨P ++ Q, fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    exacts [hP p hp, hQ p hp]
  · ext z
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, exists_prop]
    constructor
    · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
      exacts [⟨p, Or.inl hp, hz⟩, ⟨p, Or.inr hp, hz⟩]
    · rintro ⟨p, hp | hp, hz⟩
      exacts [Or.inl ⟨p, hp, hz⟩, Or.inr ⟨p, hp, hz⟩]

theorem IsSemilinear.inter {S T : Set (Fin n → ℝ)} (hS : IsSemilinear S)
    (hT : IsSemilinear T) : IsSemilinear (S ∩ T) := by
  obtain ⟨P, hP, rfl⟩ := hS
  obtain ⟨Q, hQ, rfl⟩ := hT
  refine ⟨P.flatMap fun p => Q.map fun q => p ++ q, fun r hr h hh => ?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    rcases List.mem_append.mp hh with hh | hh
    exacts [hP p hp h hh, hQ q hq h hh]
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, List.mem_flatMap,
      List.mem_map, exists_prop]
    constructor
    · rintro ⟨⟨p, hp, hzp⟩, ⟨q, hq, hzq⟩⟩
      exact ⟨p ++ q, ⟨p, hp, q, hq, rfl⟩, fun h hh =>
        (List.mem_append.mp hh).elim (hzp h) (hzq h)⟩
    · rintro ⟨r, ⟨p, hp, q, hq, rfl⟩, hz⟩
      exact ⟨⟨p, hp, fun h hh => hz h (List.mem_append_left _ hh)⟩,
        ⟨q, hq, fun h hh => hz h (List.mem_append_right _ hh)⟩⟩

end Semilinear

namespace LinFormula

variable {n : ℕ}

/-- The conjunction of a list of constraints, the always-true constraint `HalfSpace.top` for the
empty list. -/
def conj : List (HalfSpace n) → LinFormula n
  | [] => atom HalfSpace.top
  | h :: p => and (atom h) (conj p)

/-- The disjunction of a list of formulas, the negation of `HalfSpace.top` for the empty list. -/
def disj : List (LinFormula n) → LinFormula n
  | [] => not (atom HalfSpace.top)
  | φ :: l => or φ (disj l)

theorem solutions_conj (p : List (HalfSpace n)) :
    (conj p).solutions = ⋂ h ∈ p, h.carrier := by
  induction p with
  | nil => simp [conj, solutions, HalfSpace.carrier_top]
  | cons h p ih =>
    ext z
    simp [conj, solutions, ih]

theorem hasAlgebraicCoeffs_conj {p : List (HalfSpace n)} (hp : ∀ h ∈ p, h.HasAlgebraicCoeffs) :
    (conj p).HasAlgebraicCoeffs := by
  induction p with
  | nil => exact HalfSpace.hasAlgebraicCoeffs_top
  | cons h p ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    exact ⟨hp.1, ih hp.2⟩

theorem solutions_disj (l : List (LinFormula n)) :
    (disj l).solutions = ⋃ φ ∈ l, φ.solutions := by
  induction l with
  | nil => simp [disj, solutions, HalfSpace.carrier_top]
  | cons φ l ih =>
    ext z
    simp [disj, solutions, ih]

theorem hasAlgebraicCoeffs_disj {l : List (LinFormula n)}
    (hl : ∀ φ ∈ l, φ.HasAlgebraicCoeffs) : (disj l).HasAlgebraicCoeffs := by
  induction l with
  | nil => exact HalfSpace.hasAlgebraicCoeffs_top
  | cons φ l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    exact ⟨hl.1, ih hl.2⟩

/-- The solution set of a Boolean combination of linear inequalities and its complement are both
semilinear. -/
theorem isSemilinear_solutions_and_compl :
    ∀ φ : LinFormula n, φ.HasAlgebraicCoeffs →
      IsSemilinear φ.solutions ∧ IsSemilinear φ.solutionsᶜ
  | atom h, hh => ⟨isSemilinear_carrier hh, h.carrier_compl ▸ isSemilinear_carrier hh.compl⟩
  | not φ, hφ => by
    obtain ⟨h₁, h₂⟩ := isSemilinear_solutions_and_compl φ hφ
    exact ⟨h₂, by simpa [solutions] using h₁⟩
  | and φ ψ, ⟨hφ, hψ⟩ => by
    obtain ⟨h₁, h₂⟩ := isSemilinear_solutions_and_compl φ hφ
    obtain ⟨h₃, h₄⟩ := isSemilinear_solutions_and_compl ψ hψ
    exact ⟨h₁.inter h₃, by simpa [solutions, Set.compl_inter] using h₂.union h₄⟩
  | or φ ψ, ⟨hφ, hψ⟩ => by
    obtain ⟨h₁, h₂⟩ := isSemilinear_solutions_and_compl φ hφ
    obtain ⟨h₃, h₄⟩ := isSemilinear_solutions_and_compl ψ hψ
    exact ⟨h₁.union h₃, by simpa [solutions, Set.compl_union] using h₂.inter h₄⟩

end LinFormula

/-- The two descriptions of semilinear subsets of `ℝⁿ` agree: finite unions of polyhedra with
real algebraic constraints are exactly the solution sets of finite Boolean combinations of linear
inequalities with real algebraic coefficients. -/
theorem isSemilinear_iff_isBooleanSemilinear {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsSemilinear S ↔ IsBooleanSemilinear S := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨LinFormula.disj (P.map LinFormula.conj), ?_, ?_⟩
    · refine LinFormula.hasAlgebraicCoeffs_disj fun φ hφ => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
      exact LinFormula.hasAlgebraicCoeffs_conj (hP p hp)
    · ext z
      simp [LinFormula.solutions_disj, LinFormula.solutions_conj]
  · rintro ⟨φ, hφ, rfl⟩
    exact (φ.isSemilinear_solutions_and_compl hφ).1

/-- A separating invariant rules out reachability: an invariant containing `x` and mapped into
itself by every `Aᵢ` contains `M x` for every `M` in the semigroup generated by the `Aᵢ`, so it
cannot avoid `y` when `M x = y`. -/
theorem not_isReach_of_hasSeparatingInvariant {d k : ℕ} {P : Instance d k}
    (hP : HasSeparatingInvariant P) : ¬ P.IsReach := by
  obtain ⟨I, -, hx, hA, hy⟩ := hP
  have hmaps : ∀ M ∈ Subsemigroup.closure (Set.range P.A), Set.MapsTo M.mulVec I I := by
    intro M hM
    induction hM using Subsemigroup.closure_induction with
    | mem M hM =>
      obtain ⟨i, rfl⟩ := hM
      exact hA i
    | mul M N _ _ hM hN =>
      intro z hz
      rw [← Matrix.mulVec_mulVec]
      exact hM (hN hz)
  rintro ⟨M, hM, hMy⟩
  exact hy (hMy ▸ hmaps M hM hx)

/-- **Semilinear invariant problem.** A subset of `ℝⁿ` is semilinear if it is a finite union of
polyhedra, each a finite intersection of half-spaces `u ⬝ z ≥ a` or `u ⬝ z > a` with real
algebraic `u`, `a` (`IsSemilinear`); equivalently, it is the set of real solutions of a finite
Boolean combination of linear inequalities with real algebraic coefficients
(`IsBooleanSemilinear`). Subsets of `ℂᵈ` are semilinear through `ℂᵈ ≅ ℝ²ᵈ`. An instance consists
of square matrices `A₁, …, Aₖ ∈ 𝔸^{d×d}` and points `x, y ∈ 𝔸ᵈ` over the algebraic numbers `𝔸`
(`Instance`). A semilinear set `I ⊆ ℂᵈ` is a separating invariant if `x ∈ I`, `Aᵢ I ⊆ I` for
every `i` and `y ∉ I` (`IsSeparatingInvariant`); the problem asks whether one exists
(`HasSeparatingInvariant`). A separating invariant can exist only for a non-reach instance, one
where no `M` in the semigroup generated by `A₁, …, Aₖ` has `M x = y`. Source: N. Fijalkow,
E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in
Abstract Interpretation*, SAS 2019, LNCS 11822, pp. 162–180, Sections 1 and 3 of
arXiv:1907.08257v1. -/
public theorem isSemilinear_iff_isBooleanSemilinear_and_not_isReach :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsSemilinear S ↔ IsBooleanSemilinear S) ∧
      ∀ (d k : ℕ) (P : Instance d k), HasSeparatingInvariant P → ¬ P.IsReach :=
  ⟨fun _ => isSemilinear_iff_isBooleanSemilinear,
    fun _ _ _ => not_isReach_of_hasSeparatingInvariant⟩

end Cslib.SemilinearInvariant
