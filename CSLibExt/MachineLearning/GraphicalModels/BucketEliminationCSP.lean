/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.ConstraintWidth
public import CSLibExt.MachineLearning.GraphicalModels.BucketElimination

/-!
# Bucket elimination for binary CSPs (Dechter §2.1, Theorems 1–2)

Source semantics: binary constraint network with variables, finite domains,
and binary relations; adaptive consistency partitions relations into buckets,
eliminates from last to first, and reconstructs backtrack-free from first to
last. Target semantics: the same network compiled to one zero/one indicator
factor per listed directed arc over a general commutative semiring, evaluated
by the generic Atlas bucket-elimination operators.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP

open Finset
open Cslib.Algorithms.Lean.ArcConsistency
open Cslib.MachineLearning.GraphicalModels.BucketElimination

variable {X D : Type*} [DecidableEq X] [DecidableEq D] [Fintype X]

/-- **OR/AND Boolean semiring.** Addition on this Boolean wrapper is OR and
multiplication is AND. -/
structure BoolSemiring where
  val : Bool
  deriving DecidableEq, Repr

namespace BoolSemiring

/-- False is the additive identity. -/
def zero : BoolSemiring := ⟨false⟩

/-- True is the multiplicative identity. -/
def one : BoolSemiring := ⟨true⟩

/-- Addition is disjunction. -/
def add (a b : BoolSemiring) : BoolSemiring := ⟨a.val || b.val⟩

/-- Multiplication is conjunction. -/
def mul (a b : BoolSemiring) : BoolSemiring := ⟨a.val && b.val⟩

instance : Zero BoolSemiring := ⟨zero⟩
instance : One BoolSemiring := ⟨one⟩
instance : Add BoolSemiring := ⟨add⟩
instance : Mul BoolSemiring := ⟨mul⟩

theorem add_assoc (a b c : BoolSemiring) : (a + b) + c = a + (b + c) := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem zero_add (a : BoolSemiring) : 0 + a = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem add_zero (a : BoolSemiring) : a + 0 = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem add_comm (a b : BoolSemiring) : a + b = b + a := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  cases av <;> cases bv <;> rfl

theorem mul_assoc (a b c : BoolSemiring) : (a * b) * c = a * (b * c) := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem one_mul (a : BoolSemiring) : 1 * a = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_one (a : BoolSemiring) : a * 1 = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_comm (a b : BoolSemiring) : a * b = b * a := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  cases av <;> cases bv <;> rfl

theorem zero_mul (a : BoolSemiring) : 0 * a = 0 := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_zero (a : BoolSemiring) : a * 0 = 0 := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem left_distrib (a b c : BoolSemiring) : a * (b + c) = a * b + a * c := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem right_distrib (a b c : BoolSemiring) : (a + b) * c = a * c + b * c := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

/-- `1 + 1 = 1` in the OR/AND semiring, in contrast with XOR. -/
theorem one_add_one : (1 : BoolSemiring) + 1 = 1 := by rfl

/-- `0 + 0 = 0`. -/
theorem zero_add_zero : (0 : BoolSemiring) + 0 = 0 := by rfl

instance : CommSemiring BoolSemiring where
  add := add
  add_assoc := add_assoc
  zero := zero
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  mul := mul
  mul_assoc := mul_assoc
  one := one
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  left_distrib := left_distrib
  right_distrib := right_distrib
  natCast n := if n = 0 then zero else one
  natCast_zero := by rfl
  natCast_succ := by intro n; cases n <;> rfl
  mul_comm := mul_comm

/-- Coercion back to `Bool`. -/
def toBool (a : BoolSemiring) : Bool := a.val

theorem toBool_one : (1 : BoolSemiring).val = true := rfl

theorem toBool_zero : (0 : BoolSemiring).val = false := rfl

end BoolSemiring

/-- Per-variable domain subtype for a domain assignment `dom`. -/
abbrev Dom (dom : X → Finset D) (x : X) := ↥(dom x)

/-- Arc indicator factor over an arbitrary commutative semiring: `1` on allowed
pairs, `0` otherwise. Scope is exactly the two endpoints. -/
noncomputable def arcFactor {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    Factor (Dom dom) R where
  scope := {e.1, e.2}
  fn x := if P.allowed e.1 e.2 (x e.1).val (x e.2).val then 1 else 0

/-- One factor per listed arc, preserving repeats, reversed arcs and self-arcs. -/
noncomputable def cspFactors {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) : List (Factor (Dom dom) R) :=
  P.arcs.map (arcFactor P dom)

/-- Every compiled arc factor is well scoped. -/
theorem arcFactor_wellScoped {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    (arcFactor (R := R) P dom e).WellScoped := by
  unfold Factor.WellScoped
  intro x y h
  have h1 : x e.1 = y e.1 := h e.1 (by show e.1 ∈ (↑({e.1, e.2} : Finset X) : Set X); simp)
  have h2 : x e.2 = y e.2 := h e.2 (by show e.2 ∈ (↑({e.1, e.2} : Finset X) : Set X); simp)
  have v1 : (x e.1).val = (y e.1).val := congrArg Subtype.val h1
  have v2 : (x e.2).val = (y e.2).val := congrArg Subtype.val h2
  show (if P.allowed e.1 e.2 (x e.1).val (x e.2).val then (1 : R) else 0) = (if P.allowed e.1 e.2 (y e.1).val (y e.2).val then (1 : R) else 0)
  rw [v1, v2]

/-- All compiled factors are well scoped. -/
theorem cspFactors_wellScoped {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    ∀ f ∈ cspFactors (R := R) P dom, f.WellScoped := by
  intro f hf
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hf
  exact arcFactor_wellScoped P dom e

/-- Each compiled factor scope is exactly the arc endpoints. -/
theorem arcFactor_scope {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    (arcFactor (R := R) P dom e).scope = {e.1, e.2} := by
  rfl

/-- Primal graph of the compiled factors equals the existing binary constraint
graph (loops excluded on both sides). -/
theorem primal_eq_constraintGraph {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    primalGraph (cspFactors (R := R) P dom) =
      BinaryCSP.constraintGraph P := by
  ext x y
  constructor
  · rintro ⟨hne, f, hf, hx, hy⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    rw [arcFactor_scope] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine ⟨hne, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by simpa using he)
    · exact absurd rfl hne
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    rcases hmem with h | h
    · exact ⟨_, List.mem_map.mpr ⟨(x, y), h, rfl⟩, by simp [arcFactor_scope], by simp [arcFactor_scope]⟩
    · exact ⟨_, List.mem_map.mpr ⟨(y, x), h, rfl⟩, by simp [arcFactor_scope], by simp [arcFactor_scope]⟩

/-- The general semiring full marginal is the sum over total dependent
assignments of the ordered product of arc indicators (every list occurrence
counts). -/
theorem fullMarginal_eq_sum_prod {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := R) P dom) =
      ∑ x : (∀ v, Dom dom v),
        ((P.arcs.map fun e =>
          (arcFactor (R := R) P dom e).fn x).prod) := by
  simp only [fullMarginal, cspFactors, List.map_map, Function.comp_def]

/-- **Natural solution count.** The natural-valued full marginal of the
factors compiled from `P` is the cardinality of the total
domain-respecting assignments whose projected values solve `P`. The exact
count identity is derived here. -/
theorem nat_fullMarginal_eq_card_solutions
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := ℕ) P dom) =
      Nat.card { x : (∀ v, Dom dom v) //
        IsSolution P dom (fun v => (x v).val) } := by
  classical
  rw [fullMarginal_eq_sum_prod]
  have hfn : ∀ (x : ∀ v, Dom dom v) (e : X × X),
    (arcFactor (R := ℕ) P dom e).fn x =
      (if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : ℕ) else 0) := by
    intro x e
    rfl
  have hprod : ∀ (x : ∀ v, Dom dom v),
    ((P.arcs.map fun e => (arcFactor (R := ℕ) P dom e).fn x).prod) =
      (if IsSolution P dom (fun v => (x v).val) then (1 : ℕ) else 0) := by
    intro x
    have hdom : ∀ v, (x v).val ∈ dom v := fun v => (x v).property
    have haux : ∀ L : List (X × X),
      ((L.map fun e => (arcFactor (R := ℕ) P dom e).fn x).prod) =
        (if (∀ e ∈ L, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true)
          then (1 : ℕ) else 0) := by
      intro L
      induction L with
      | nil =>
        simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [hfn x hd, ih]
        by_cases hall : P.allowed hd.1 hd.2 ((x hd.1).val) ((x hd.2).val) = true
        · by_cases htl : ∀ e ∈ tl, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true
          · have hallL : ∀ e ∈ hd :: tl, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true := by
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | hmem
              · exact hall
              · exact htl e hmem
            simp [hall, htl, hallL]
          · have hallL : ¬ ∀ e ∈ hd :: tl, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true := by
              intro hallL
              exact htl (fun e he => hallL e (List.mem_cons_of_mem hd he))
            simp [hall, htl, hallL]
        · have hallL : ¬ ∀ e ∈ hd :: tl, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true := by
            intro hallL
            exact hall (hallL hd (List.mem_cons_self))
          simp [hall, hallL]
    rw [haux P.arcs]
    have hiff : (∀ e ∈ P.arcs, P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true) ↔
      IsSolution P dom (fun v => (x v).val) := by
      constructor
      · intro hall
        exact ⟨hdom, hall⟩
      · intro h e he
        exact (h.2 e he)
    simp only [hiff]
  simp only [hprod]
  rw [Finset.sum_boole, Nat.cast_id]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Cast solution count.** For every commutative semiring `R`, the full
marginal of `P`'s compiled factors is the number of total
domain-respecting assignments whose projections solve the original binary
network `P`, cast into `R`. This identity is derived here. -/
theorem fullMarginal_eq_card_solutions_cast {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := R) P dom) =
      ((Nat.card { x : (∀ v, Dom dom v) //
        IsSolution P dom (fun v => (x v).val) } : ℕ) : R) := by
  classical
  have hfn : ∀ (x : ∀ v, Dom dom v) (e : X × X),
    (arcFactor (R := R) P dom e).fn x =
      (((arcFactor (R := ℕ) P dom e).fn x : ℕ) : R) := by
    intro x e
    show (if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : R) else 0) =
      (((if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : ℕ) else 0 : ℕ)) : R)
    by_cases h : P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true
    · simp [h]
    · simp [h]
  have hcast : ∀ (x : ∀ v, Dom dom v),
    (P.arcs.map fun e => (arcFactor (R := R) P dom e).fn x).prod =
      (((P.arcs.map fun e => (arcFactor (R := ℕ) P dom e).fn x).prod : ℕ) : R) := by
    intro x
    induction P.arcs with
    | nil =>
      simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [hfn x hd, ih, Nat.cast_mul]
  have hnat := nat_fullMarginal_eq_card_solutions P dom
  rw [fullMarginal_eq_sum_prod] at hnat
  rw [fullMarginal_eq_sum_prod]
  simp only [hcast]
  rw [← Nat.cast_sum, hnat]

/-- **Boolean satisfiability test.** The OR/AND full marginal is one iff
there is a free solution, an assignment `σ : X → D` meeting the domains
and every binary constraint of `P`. Source: R. Dechter, *Bucket
elimination: a unifying framework for reasoning*, Artificial Intelligence
113 (1999), 41–85, Theorem 1 (p. 46), for adaptive consistency; the
OR/AND-semiring formulation is derived here. -/
theorem bool_fullMarginal_eq_one_iff (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := BoolSemiring) P dom) = 1 ↔
      ∃ σ : X → D, IsSolution P dom σ := by
  classical
  rw [fullMarginal_eq_card_solutions_cast]
  have hcast : ∀ n : ℕ, (n : BoolSemiring) = (if n = 0 then (0 : BoolSemiring) else 1) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      have h1 : ((k + 1 : ℕ) : BoolSemiring) = (k : BoolSemiring) + 1 := Nat.cast_succ k
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [h1, ih]
      by_cases hk : k = 0
      · simp [hk, hk1, BoolSemiring.zero_add]
      · simp [hk, hk1, BoolSemiring.one_add_one]
  rw [hcast]
  have hequiv : Nonempty { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } ↔ ∃ σ : X → D, IsSolution P dom σ := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨fun v => (x v).val, hx⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨⟨fun v => ⟨σ v, hσ.1 v⟩, ?_⟩⟩
      simpa using hσ
  have hcard : 0 < Nat.card { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } ↔ Nonempty { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  have h01 : (0 : BoolSemiring) ≠ 1 := by decide
  by_cases h0 : Nat.card { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } = 0
  · rw [if_pos h0]
    constructor
    · intro hcontra
      exact absurd hcontra h01
    · intro hcon
      have hne : Nonempty { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } := hequiv.mpr hcon
      have hpos : 0 < Nat.card { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } := hcard.mpr hne
      omega
  · have hpos : 0 < Nat.card { x : (∀ v, Dom dom v) // IsSolution P dom (fun v => (x v).val) } := Nat.pos_of_ne_zero h0
    rw [if_neg h0]
    simpa using hequiv.mp (hcard.mp hpos)

/-- **Empty domain forces zero.** If some variable has empty domain, the
Boolean full marginal equals zero. -/
theorem fullMarginal_zero_of_empty_domain (P : BinaryCSP X D)
    (dom : X → Finset D) (x₀ : X) (hempty : dom x₀ = ∅) :
    fullMarginal (cspFactors (R := BoolSemiring) P dom) = 0 := by
  have hcon : ∀ x : (∀ v, Dom dom v), False := fun x => by
    obtain ⟨d, hd⟩ := x x₀
    rw [hempty] at hd
    exact Finset.notMem_empty d hd
  haveI : IsEmpty (∀ v, Dom dom v) := ⟨hcon⟩
  unfold fullMarginal
  apply Finset.sum_eq_zero
  intro x _
  exact (hcon x).elim

/-- **Bucket evaluation equals the marginal.** Over a commutative semiring
`R`, for every elimination order and every total domain-respecting
assignment `x`, the bucket evaluator equals the full marginal of the
compiled factors. -/
theorem bucketElim_eq_fullMarginal_csp {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) :
    bucketElim order (cspFactors (R := R) P dom) x =
      fullMarginal (cspFactors (R := R) P dom) := by
  exact bucketElim_eq_fullMarginal order (cspFactors_wellScoped P dom) x

/-- **Boolean bucket elimination decides.** For every elimination order and
every total domain-respecting assignment `x`, the Boolean bucket evaluator
on the compiled factors at `x` returns one iff there is a free solution,
an assignment `σ : X → D` meeting the domains and every binary constraint
of `P`. Source: R. Dechter, *Bucket elimination: a unifying framework for
reasoning*, Artificial Intelligence 113 (1999), 41–85, Theorem 1 (p. 46),
for adaptive consistency; the OR/AND-semiring formulation is derived here. -/
theorem bool_bucketElim_decides (P : BinaryCSP X D) (dom : X → Finset D)
    (n : ℕ) (order : X ≃ Fin n) (x : ∀ v, Dom dom v) :
    bucketElim order (cspFactors (R := BoolSemiring) P dom) x = 1 ↔
      ∃ σ : X → D, IsSolution P dom σ := by
  rw [bucketElim_eq_fullMarginal_csp]
  exact bool_fullMarginal_eq_one_iff P dom

/-- Prefix-satisfiability predicate: every bucket of rank `< j` evaluates to
one at the total assignment `x`. Higher coordinates of `x` merely pad. -/
def PrefixSat (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) (j : ℕ) : Prop :=
  ∀ w : X, (order w).val < j →
    ∀ f ∈ bucket order (cspFactors (R := BoolSemiring) P dom) w,
    f.fn x = 1

/-- General bucket placement: an original input factor whose scope maximum is
`v` lies in the actual stored bucket of `v`. Membership here is membership in
the original input factor list, as opposed to a generated message. -/
theorem mem_bucket_of_original_mem {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    [CommSemiring S]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E S))
    (f : Factor E S) (v : W)
    (hmem : f ∈ F) (hscope : v ∈ f.scope)
    (hmax : ∀ w ∈ f.scope, (order w).val ≤ (order v).val) :
    f ∈ bucket order F v := by
  unfold bucket
  rw [List.mem_filter]
  refine ⟨?_, by simpa only [decide_eq_true_eq] using hscope⟩
  unfold pendingAt
  have hall : ∀ i ∈ (List.finRange n).reverse.filter (fun i => order v < i), order v < i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have key : ∀ (L : List (Fin n)), (∀ i ∈ L, order v < i) → ∀ (P : List (Factor E S)), f ∈ P → f ∈ L.foldl (fun P i => eliminate (order.symm i) P) P := by
    intro L
    induction L with
    | nil =>
      intro _ P hP
      simpa using hP
    | cons hd tl ih =>
      intro hL P hP
      have hhd : order v < hd := hL hd List.mem_cons_self
      have htl : ∀ i ∈ tl, order v < i := fun i hi => hL i (List.mem_cons_of_mem hd hi)
      simp only [List.foldl_cons]
      apply ih htl
      unfold eliminate
      rw [List.mem_append]
      apply Or.inl
      rw [List.mem_filter]
      refine ⟨hP, ?_⟩
      have hnot : order.symm hd ∉ f.scope := by
        intro hmemScope
        have hle := hmax _ hmemScope
        have heq : order (order.symm hd) = hd := order.apply_symm_apply hd
        have heqV : (order (order.symm hd)).val = hd.val := congrArg Fin.val heq
        have hltV : (order v).val < hd.val := hhd
        omega
      exact decide_eq_true hnot
  exact key _ hall F hmem

/-- Generic prefix-satisfiability predicate for arbitrary well-scoped
OR/AND factors: every stored bucket of rank `< j` evaluates to one at `x`. -/
def GenericPrefixSat {W : Type*} {E : W → Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E BoolSemiring))
    (x : ∀ v, E v) (j : ℕ) : Prop :=
  ∀ w : W, (order w).val < j →
    ∀ f ∈ bucket order F w, f.fn x = 1

/-- **Generic one-step extension.** Given well-scoped OR/AND factors with
full marginal one, an order, a variable `v`, and a total assignment
satisfying all stored buckets of rank strictly below the rank of `v`,
some value in the domain of `v` makes the updated assignment satisfy all
stored buckets of rank at most the rank of `v`. Only the backtrack-free
principle is credited to Dechter (1999), Theorem 1 (p. 46). -/
theorem exists_update_generic_prefix {W : Type*} {E : W → Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E BoolSemiring))
    (hwell : ∀ f ∈ F, f.WellScoped)
    (x : ∀ v, E v) (v : W)
    (hsucc : fullMarginal F = 1)
    (hpre : GenericPrefixSat n order F x (order v).val) :
    ∃ y : E v, GenericPrefixSat n order F (Function.update x v y)
      ((order v).val + 1) := by
  have hSplitRank : ∀ (A B : List (Fin n)) (i : Fin n),
      (List.finRange n).reverse = A ++ i :: B →
        A = ((List.finRange n).reverse.filter fun j => i < j) := by
    classical
    intro A B i hsplit
    have hlt : List.Pairwise (fun a b : Fin n => a < b) (List.finRange n) := List.pairwise_lt_finRange n
    have hdesc : List.Pairwise (fun a b : Fin n => b < a) ((List.finRange n).reverse) := List.pairwise_reverse.mpr hlt
    rw [hsplit] at hdesc
    have happ := (List.pairwise_append.mp hdesc)
    obtain ⟨hA, htail, hAB⟩ := happ
    have hAi : ∀ a ∈ A, decide (i < a) = true := by
      intro a ha
      rw [decide_eq_true_eq]
      exact hAB a ha i List.mem_cons_self
    have hBi : ∀ b ∈ B, b < i := (List.pairwise_cons.mp htail).1
    have hBi' : ∀ b ∈ B, decide (i < b) ≠ true := by
      intro b hb hcon
      have hbi := hBi b hb
      have hlt2 := of_decide_eq_true hcon
      exact absurd hlt2 (not_lt_of_ge (le_of_lt hbi))
    have hfilt : ((A ++ i :: B).filter fun j => decide (i < j)) = A := by
      rw [List.filter_append]
      simp only [List.filter_cons]
      have hAself : List.filter (fun j => decide (i < j)) A = A := List.filter_eq_self.mpr hAi
      have hii : decide (i < i) = false := decide_eq_false (lt_irrefl i)
      have hBnil : List.filter (fun j => decide (i < j)) B = [] := List.filter_eq_nil_iff.mpr hBi'
      simp [hAself, hii, hBnil]
    rw [← hsplit] at hfilt
    exact hfilt.symm
  have hPendingWell : ∀ (u : W) (f : Factor E BoolSemiring),
      f ∈ pendingAt order F u → f.WellScoped := by
    classical
    intro u f hf
    have hstep : ∀ (w : W) (P : List (Factor E BoolSemiring)), (∀ g ∈ P, g.WellScoped) → ∀ g ∈ eliminate w P, g.WellScoped := by
      intro w P hP g hg
      unfold eliminate at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hP g (List.mem_of_mem_filter hg)
      · simp only [List.mem_singleton] at hg
        subst hg
        exact wellScoped_message w (fun g hg => hP g (List.mem_of_mem_filter hg))
    have hall : ∀ (L : List (Fin n)) (P : List (Factor E BoolSemiring)), (∀ g ∈ P, g.WellScoped) → ∀ g ∈ L.foldl (fun P i => eliminate (order.symm i) P) P, g.WellScoped := by
      intro L
      induction L with
      | nil =>
        intro P hP g hg
        simpa using hP g hg
      | cons hd tl ih =>
        intro P hP g hg
        simp only [List.foldl_cons] at hg
        exact ih _ (hstep _ _ hP) g hg
    unfold pendingAt at hf
    exact hall _ F hwell f hf
  have hFinalFactors : ∀ f ∈ (List.finRange n).reverse.foldl
      (fun P i => eliminate (order.symm i) P) F, f.fn x = 1 := by
    classical
    let Fin : List (Factor E BoolSemiring) := (List.finRange n).reverse.foldl (fun P i => eliminate (order.symm i) P) F
    have hprod : ((Fin.map fun f => f.fn x).prod) = 1 := by
      have heq := bucketElim_eq_fullMarginal order hwell x
      unfold bucketElim at heq
      rw [hsucc] at heq
      exact heq
    have h01 : ∀ (b : BoolSemiring), b = 0 ∨ b = 1 := by
      intro b
      rcases b with ⟨bv⟩
      cases bv
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem : ∀ (L : List BoolSemiring), L.prod = 1 → ∀ b ∈ L, b = 1 := by
      intro L hL b hb
      rcases h01 b with hb0 | hb1
      · have h0mem : (0 : BoolSemiring) ∈ L := hb0 ▸ hb
        have hzero : L.prod = 0 := List.prod_eq_zero h0mem
        have hne : (0 : BoolSemiring) ≠ 1 := by decide
        rw [hzero] at hL
        exact absurd hL hne
      · exact hb1
    intro f hf
    have hmap : (f.fn x) ∈ (Fin.map fun g => g.fn x) := List.mem_map.mpr ⟨f, hf, rfl⟩
    exact hmem _ hprod _ hmap
  have hAfterStep : ∀ f ∈ eliminate v (pendingAt order F v), f.fn x = 1 := by
    classical
    let L : List (Fin n) := (List.finRange n).reverse
    let step : List (Factor E BoolSemiring) → Fin n → List (Factor E BoolSemiring) :=
      fun P i => eliminate (order.symm i) P
    have hTrav : ∀ (S A : List (Fin n)), L = A ++ S →
        (∀ i ∈ S, i < order v) →
        ∀ f ∈ A.foldl step F, f.fn x = 1 := by
      intro S
      induction S with
      | nil =>
        intro A hLA _ f hf
        have hAL : A = L := by simpa using hLA.symm
        have hfold : A.foldl step F =
            (List.finRange n).reverse.foldl (fun P i => eliminate (order.symm i) P) F := by
          rw [hAL]
        rw [hfold] at hf
        exact hFinalFactors f hf
      | cons i B ih =>
        intro A hLAB hlt f hf
        have hmemB : ∀ j ∈ B, j < order v :=
          fun j hj => hlt j (List.mem_cons_of_mem i hj)
        have hA'eq : L = (A ++ [i]) ++ B := by
          simpa [List.append_assoc] using hLAB
        have hIH := ih (A ++ [i]) hA'eq hmemB
        have hfoldA' : (A ++ [i]).foldl step F =
            eliminate (order.symm i) (A.foldl step F) := by
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, step]
        rw [hfoldA'] at hIH
        by_cases hscope : order.symm i ∈ f.scope
        · have hsplit : (List.finRange n).reverse = A ++ i :: B := hLAB
          have hAeq : A = ((List.finRange n).reverse.filter fun j => i < j) :=
            hSplitRank A B i hsplit
          have hord : order (order.symm i) = i := order.apply_symm_apply i
          have hpend : A.foldl step F = pendingAt order F (order.symm i) := by
            unfold pendingAt
            have hfilter : (List.finRange n).reverse.filter
                (fun j => order (order.symm i) < j) =
                (List.finRange n).reverse.filter (fun j => i < j) := by
              rw [hord]
            rw [hfilter, ← hAeq]
          rw [hpend] at hf
          have hbuck : f ∈ bucket order F (order.symm i) := by
            unfold bucket
            exact List.mem_filter.mpr ⟨hf, by simpa only [decide_eq_true_eq] using hscope⟩
          have hi_lt : i < order v := hlt i List.mem_cons_self
          have hval : (order (order.symm i)).val < (order v).val := by
            rw [hord]
            exact hi_lt
          exact hpre (order.symm i) hval f hbuck
        · have hsurv : f ∈ eliminate (order.symm i) (A.foldl step F) := by
            unfold eliminate
            rw [List.mem_append]
            exact Or.inl (List.mem_filter.mpr ⟨hf, decide_eq_true hscope⟩)
          exact hIH f hsurv
    have hmemL : order v ∈ L :=
      List.mem_reverse.mpr (List.mem_finRange (order v))
    obtain ⟨A, B, hABB⟩ := List.mem_iff_append.mp hmemL
    have hLAB : L = A ++ (order v) :: B := hABB
    have hdesc : List.Pairwise (fun a b : Fin n => b < a) L :=
      List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
    have hBall : ∀ j ∈ B, j < order v := by
      rw [hLAB] at hdesc
      have happ := List.pairwise_append.mp hdesc
      have htail : List.Pairwise (fun a b : Fin n => b < a) ((order v) :: B) :=
        happ.2.1
      have hBi := (List.pairwise_cons.mp htail).1
      intro j hj
      exact hBi j hj
    have hAp : L = (A ++ [order v]) ++ B := by
      simpa [List.append_assoc] using hLAB
    have hTravApp := hTrav B (A ++ [order v]) hAp hBall
    have hfoldAp : (A ++ [order v]).foldl step F =
        eliminate v (pendingAt order F v) := by
      have hsingle : (A ++ [order v]).foldl step F =
          step (A.foldl step F) (order v) := by
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, step]
      have hAeq : A = ((List.finRange n).reverse.filter fun j => order v < j) :=
        hSplitRank A B (order v) hLAB
      have hpend : A.foldl step F = pendingAt order F v := by
        unfold pendingAt
        rw [← hAeq]
      have hsymm : order.symm (order v) = v := order.symm_apply_apply v
      have hstepv : step (A.foldl step F) (order v) =
          eliminate v (pendingAt order F v) := by
        have h1 : step (A.foldl step F) (order v) =
            eliminate (order.symm (order v)) (A.foldl step F) := rfl
        rw [h1, hpend, hsymm]
      rw [hsingle, hstepv]
    rw [hfoldAp] at hTravApp
    exact hTravApp
  have hWitness : ∀ (B : List (Factor E BoolSemiring)) (u : W) (y : ∀ v, E v),
      (message u B).fn y = 1 → ∃ a : E u, ∀ f ∈ B, f.fn (Function.update y u a) = 1 := by
    classical
    intro B u y h1
    by_contra hcon
    have hne01 : (0 : BoolSemiring) ≠ 1 := by decide
    have h01 : ∀ (b : BoolSemiring), b = 0 ∨ b = 1 := by
      intro b
      rcases b with ⟨bv⟩
      cases bv
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hneg : ∀ a : E u, ¬ ∀ f ∈ B, f.fn (Function.update y u a) = 1 := by
      intro a ha
      exact hcon ⟨a, ha⟩
    have hzero : ∀ a : E u, (B.map fun f => f.fn (Function.update y u a)).prod = 0 := by
      intro a
      have hbad := hneg a
      simp only [not_forall, not_imp] at hbad
      obtain ⟨f, hf, hfn⟩ := hbad
      have hf0 : f.fn (Function.update y u a) = 0 := by
        rcases h01 (f.fn (Function.update y u a)) with h0 | h1
        · exact h0
        · exact absurd h1 hfn
      have hmem : f.fn (Function.update y u a) ∈ (B.map fun g => g.fn (Function.update y u a)) := List.mem_map.mpr ⟨f, hf, rfl⟩
      have hmem0 : (0 : BoolSemiring) ∈ (B.map fun g => g.fn (Function.update y u a)) := hf0 ▸ hmem
      exact List.prod_eq_zero hmem0
    have hsum : (message u B).fn y = 0 := by
      simp only [message]
      exact Finset.sum_eq_zero (fun a _ => hzero a)
    rw [h1] at hsum
    exact hne01 hsum.symm
  have hmsg_mem : message v (bucket order F v) ∈ eliminate v (pendingAt order F v) := by
    unfold eliminate bucket
    simp
  have hmsg_one : (message v (bucket order F v)).fn x = 1 := hAfterStep _ hmsg_mem
  obtain ⟨y, hy⟩ := hWitness (bucket order F v) v x hmsg_one
  refine ⟨y, fun w hw f hf => ?_⟩
  by_cases heq : w = v
  · subst heq
    exact hy f hf
  · have hne_o : order w ≠ order v := fun h => heq (order.injective h)
    have hle' : (order w).val ≤ (order v).val := Nat.le_of_lt_succ hw
    have hlt : (order w).val < (order v).val :=
      lt_of_le_of_ne hle' (fun hval => hne_o (Fin.ext hval))
    have hpre1 : f.fn x = 1 := hpre w hlt f hf
    have hfP : f ∈ pendingAt order F w := (List.mem_filter.mp hf).1
    have hws := hPendingWell w f hfP
    have hagree : ∀ i ∈ (↑f.scope : Set W), Function.update x v y i = x i := by
      intro i hi
      have hiF : i ∈ f.scope := Finset.mem_coe.mp hi
      have hle := order_le_of_mem_scope_of_mem_pendingAt order F hfP hiF
      have hval_le : (order i).val ≤ (order w).val := by exact_mod_cast hle
      have hne : i ≠ v := by
        intro hcon
        subst hcon
        omega
      exact Function.update_of_ne hne _ _
    have hkeep : f.fn (Function.update x v y) = f.fn x := hws hagree
    rw [hkeep]
    exact hpre1

/-- **Relational one-step extension.** If the Boolean full marginal of `P`'s
compiled factors is one, then for any elimination order, variable `v`, and
total assignment `x` satisfying each stored bucket strictly below `v`'s
rank, some `y` in the domain of `v` makes `Function.update x v y` satisfy
every stored bucket of rank at most that of `v`. Source: Dechter (1999),
Theorem 1 (p. 46), for backtrack-freeness. -/
theorem extend_prefix (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) (v : X)
    (hsucc : fullMarginal (cspFactors (R := BoolSemiring) P dom) = 1)
    (hpre : PrefixSat P dom n order x (order v).val) :
    ∃ y : Dom dom v, PrefixSat P dom n order (Function.update x v y)
      ((order v).val + 1) := by
  have hpre' : GenericPrefixSat n order (cspFactors (R := BoolSemiring) P dom) x
      (order v).val := hpre
  have hgen := exists_update_generic_prefix n order
    (cspFactors (R := BoolSemiring) P dom) (cspFactors_wellScoped P dom) x v
    hsucc hpre'
  obtain ⟨y, hy⟩ := hgen
  exact ⟨y, hy⟩

/-- **Full prefix gives a solution.** A total assignment satisfying all
stored bucket conditions through the full prefix projects to a solution of
the original binary CSP within `dom`. Source: Dechter (1999), Theorem 1
(p. 46), for backtrack-freeness. -/
theorem prefixSat_full_isSolution (P : BinaryCSP X D) (dom : X → Finset D)
    (n : ℕ) (order : X ≃ Fin n) (x : ∀ v, Dom dom v)
    (h : PrefixSat P dom n order x n) :
    IsSolution P dom (fun v => (x v).val) := by
  constructor
  · intro v
    exact (x v).property
  · intro e he
    by_cases hcmp : (order e.2).val ≤ (order e.1).val
    · have hmem : arcFactor (R := BoolSemiring) P dom e ∈ cspFactors (R := BoolSemiring) P dom := List.mem_map.mpr ⟨e, he, rfl⟩
      have hscope : e.1 ∈ (arcFactor (R := BoolSemiring) P dom e).scope := by
        rw [arcFactor_scope]
        simp
      have hmax : ∀ w ∈ (arcFactor (R := BoolSemiring) P dom e).scope, (order w).val ≤ (order e.1).val := by
        intro w hw
        rw [arcFactor_scope] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact le_rfl
        · exact hcmp
      have hB := mem_bucket_of_original_mem n order _ _ e.1 hmem hscope hmax
      have hlt : (order e.1).val < n := (order e.1).2
      have hfn : (arcFactor (R := BoolSemiring) P dom e).fn x = 1 := h e.1 hlt _ hB
      have heq : (arcFactor (R := BoolSemiring) P dom e).fn x = (if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : BoolSemiring) else 0) := rfl
      rw [heq] at hfn
      cases hc : P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) with
      | false =>
        simp [hc] at hfn
        have h01 : (0 : BoolSemiring) ≠ 1 := by decide
        exact absurd hfn h01
      | true =>
        rfl
    · push_neg at hcmp
      have hle : (order e.1).val ≤ (order e.2).val := Nat.le_of_lt hcmp
      have hmem : arcFactor (R := BoolSemiring) P dom e ∈ cspFactors (R := BoolSemiring) P dom := List.mem_map.mpr ⟨e, he, rfl⟩
      have hscope : e.2 ∈ (arcFactor (R := BoolSemiring) P dom e).scope := by
        rw [arcFactor_scope]
        simp
      have hmax : ∀ w ∈ (arcFactor (R := BoolSemiring) P dom e).scope, (order w).val ≤ (order e.2).val := by
        intro w hw
        rw [arcFactor_scope] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hle
        · exact le_rfl
      have hB := mem_bucket_of_original_mem n order _ _ e.2 hmem hscope hmax
      have hlt : (order e.2).val < n := (order e.2).2
      have hfn : (arcFactor (R := BoolSemiring) P dom e).fn x = 1 := h e.2 hlt _ hB
      have heq : (arcFactor (R := BoolSemiring) P dom e).fn x = (if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : BoolSemiring) else 0) := rfl
      rw [heq] at hfn
      cases hc : P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) with
      | false =>
        simp [hc] at hfn
        have h01 : (0 : BoolSemiring) ≠ 1 := by decide
        exact absurd hfn h01
      | true =>
        rfl

/-- **Charged-time bound.** For every elimination order `order`, every total
assignment `x`, and every natural `k` bounding each domain size,
`bucketElimM`'s running time on the compiled OR/AND factors is at most
`(m + 2n) * k ^ (w + 1) + (m + n)`, where `n` is the number of variables,
`m` is the number of listed arcs (length of the arc list), and `w` is the
induced width of `P`'s constraint graph along this very order. Source:
Dechter (1999), Theorem 2 (p. 46), gives the asymptotic bound
`O(n exp(w*(d)))`; the explicit operation bound is derived here. -/
theorem bucketElimM_time_csp (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) {k : ℕ}
    (hk : ∀ v, Fintype.card (Dom dom v) ≤ k) :
    (bucketElimM order (cspFactors (R := BoolSemiring) P dom) x).time ≤
      (P.arcs.length + 2 * n) *
        k ^ (SimpleGraph.inducedWidth order (BinaryCSP.constraintGraph P) + 1) +
        (P.arcs.length + n) := by
  have h := bucketElimM_time_le order (cspFactors (R := BoolSemiring) P dom) x hk
  have hlen : (cspFactors (R := BoolSemiring) P dom).length = P.arcs.length := by simp [cspFactors]
  rw [hlen, primal_eq_constraintGraph P dom] at h
  exact h

end Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP
