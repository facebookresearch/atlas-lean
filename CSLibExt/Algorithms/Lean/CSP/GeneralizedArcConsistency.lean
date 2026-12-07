/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.AC3
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic

/-!
# Generalized arc consistency

For one constraint, project the allowed tuples in the product of the current domains onto
its variables. The same tuple supports all its own entries, so these projections are already
generalized arc consistent. In a network the supporting tuple may depend on the constraint:
local support does not require a common solution.

Bessiere, Hebrard, Hnich and Walsh, *The complexity of reasoning with global constraints*,
arXiv:0903.1139v1, §2 (p. 3) and §3.1 (pp. 4–5), define support, GAC and the maximal GAC
subdomain. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94,
Definition 1 (p. 363), states the network quantifiers. The projection, greatestness, union
and boundary laws below are direct deductions, not complexity or runtime bounds.

ATLAS article: `af_63cc43506f866489f62d7946`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ArcConsistency

section SingleConstraint

variable {ι : Type*} {V : ι → Type*}

/-- A support for `v` is one allowed tuple that takes value `v` at `i` and respects **every**
coordinate domain (Bessiere et al., arXiv:0903.1139v1, §2, p. 3). -/
def HasSupport (C : ((j : ι) → V j) → Prop) (D : (j : ι) → Finset (V j)) (i : ι)
    (v : V i) : Prop :=
  ∃ t, (∀ j, t j ∈ D j) ∧ C t ∧ t i = v

/-- A constraint is generalized arc consistent if each retained value has support. -/
def IsGAC (C : ((j : ι) → V j) → Prop) (D : (j : ι) → Finset (V j)) : Prop :=
  ∀ i, ∀ v ∈ D i, HasSupport C D i v

variable [Fintype ι] [DecidableEq ι]

/-- Enumerate exactly the tuples of the finite product that satisfy the constraint. -/
def allowedTuples (C : ((j : ι) → V j) → Prop) [DecidablePred C]
    (D : (j : ι) → Finset (V j)) : Finset ((j : ι) → V j) :=
  (Fintype.piFinset D).filter C

variable [∀ i, DecidableEq (V i)]

/-- The single-constraint GAC propagator: project the filtered product onto each coordinate. -/
def gacClosure (C : ((j : ι) → V j) → Prop) [DecidablePred C]
    (D : (j : ι) → Finset (V j)) (i : ι) : Finset (V i) :=
  (allowedTuples C D).image fun t => t i

variable {C : ((j : ι) → V j) → Prop} [DecidablePred C] {D : (j : ι) → Finset (V j)}

/-- A projection keeps exactly the supported values, with no separate domain-membership premise. -/
theorem mem_gac_closure {i : ι} {v : V i} : v ∈ gacClosure C D i ↔ HasSupport C D i v := by
  simp only [gacClosure, allowedTuples, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    HasSupport, and_assoc]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (V i)] [DecidablePred C] in
private theorem has_support_mono {E : (j : ι) → Finset (V j)} (h : D ≤ E) {i : ι} {v : V i}
    (hv : HasSupport C D i v) : HasSupport C E i v := by
  obtain ⟨t, ht, hC, hi⟩ := hv
  exact ⟨t, fun j => h j (ht j), hC, hi⟩

/-- Projection produces the greatest GAC subdomain under coordinatewise inclusion. An allowed
witness for one coordinate is still a witness after projection, since it contributes all its
entries to the projections. -/
theorem is_greatest_gac_closure : IsGreatest {E | E ≤ D ∧ IsGAC C E} (gacClosure C D) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i v hv
    obtain ⟨t, ht, _, rfl⟩ := mem_gac_closure.mp hv
    exact ht i
  · intro i v hv
    obtain ⟨t, ht, hC, hi⟩ := mem_gac_closure.mp hv
    exact ⟨t, fun j => mem_gac_closure.mpr ⟨t, ht, hC, rfl⟩, hC, hi⟩
  · intro E hE i v hv
    exact mem_gac_closure.mpr (has_support_mono hE.1 (hE.2 i v hv))

omit [∀ i, DecidableEq (V i)] in
/-- Pinning a value already in its domain leaves an allowed tuple exactly when it has support. -/
theorem has_support_iff_pinned {i : ι} {v : V i} (hv : v ∈ D i) :
    HasSupport C D i v ↔ (allowedTuples C (Function.update D i {v})).Nonempty := by
  classical
  rw [allowedTuples, Fintype.piFinset_update_singleton_eq_filter_piFinset_eq D i hv,
    Finset.filter_nonempty_iff]
  simp only [HasSupport, Finset.mem_filter, Fintype.mem_piFinset, and_assoc, and_comm]

omit [Fintype ι] [DecidableEq ι] [DecidablePred C] in
/-- GAC domains for one constraint are closed under coordinatewise union. -/
theorem is_gac_sup {E : (j : ι) → Finset (V j)} (hD : IsGAC C D) (hE : IsGAC C E) :
    IsGAC C (D ⊔ E) := by
  intro i v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact has_support_mono le_sup_left (hD i v hv)
  · exact has_support_mono le_sup_right (hE i v hv)

/-- A missing factor of the product empties *all* projections, not just that coordinate. -/
private theorem projections_empty_of_missing (h : ∃ i, D i = ∅) (i : ι) :
    gacClosure C D i = ∅ := by
  simp [gacClosure, allowedTuples, Fintype.piFinset_eq_empty.mpr h]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (V i)] [DecidablePred C] in
private theorem is_gac_iff_all_empty_of_missing (h : ∃ i, D i = ∅) :
    IsGAC C D ↔ ∀ j, D j = ∅ := by
  obtain ⟨i, hi⟩ := h
  constructor
  · intro hG j
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨t, ht, -⟩ := hG j v hv
    exact Finset.notMem_empty _ (hi ▸ ht i)
  · intro hD j v hv
    exact (Finset.notMem_empty _ (hD j ▸ hv)).elim

/-- On a nonempty scope, the propagated domain has an empty coordinate exactly when the
constraint has no allowed tuple in the original domains. This distinguishes a wipe-out from a
successful propagation, even though the totally empty family itself satisfies `IsGAC`. -/
theorem gac_wipeout_iff [Nonempty ι] :
    (∃ i, gacClosure C D i = ∅) ↔ allowedTuples C D = ∅ := by
  simp only [gacClosure, Finset.image_eq_empty, exists_const]

end SingleConstraint

/-! ## Constraint networks -/

/-- A constraint may mention any nonempty finite subset of the network variables. Its tuple
positions are the members of that subset, so distinct positions denote distinct variables. -/
structure ScopedConstraint {X : Type*} (V : X → Type*) where
  /-- Variables mentioned by this constraint. -/
  scope : Finset X
  /-- Each constraint has positive arity. -/
  scope_nonempty : scope.Nonempty
  /-- Relation on assignments to precisely these variables. -/
  allows : ((i : scope) → V i.val) → Prop

/-- Local GAC for a finite list of constraints: restrict the domains to each constraint's scope.
Variables outside a scope impose no support requirement on that constraint. -/
def NetworkGAC {X : Type*} {V : X → Type*} (cs : List (ScopedConstraint V))
    (D : (x : X) → Finset (V x)) : Prop :=
  ∀ c ∈ cs, IsGAC c.allows (fun i => D i.val)

/-- Régin's variable-first formulation: each incident constraint gets its own simultaneous
support, which need not also satisfy another constraint (AAAI-94, Definition 1, p. 363). -/
theorem network_gac_iff {X : Type*} {V : X → Type*} {cs : List (ScopedConstraint V)}
    {D : (x : X) → Finset (V x)} :
    NetworkGAC cs D ↔ ∀ x, ∀ v ∈ D x, ∀ c ∈ cs, ∀ hx : x ∈ c.scope,
      ∃ t, (∀ j, t j ∈ D j.val) ∧ c.allows t ∧ t ⟨x, hx⟩ = v := by
  constructor
  · intro h x v hv c hc hx
    exact h c hc ⟨x, hx⟩ v hv
  · intro h c hc i v hv
    exact h i.val v hv c hc i.property

/-! ## Binary constraints -/

/-- The two directed views of a single binary relation. The reverse arc reads the transpose;
there is no symmetry assumption on `R`. The self-arcs are not listed. -/
def binaryArcs {A : Type*} (R : A → A → Bool) : BinaryCSP Bool A where
  arcs := [(false, true), (true, false)]
  allowed
    | false, true, a, b => R a b
    | true, false, b, a => R a b
    | _, _, _, _ => false

/-- For two variables GAC is exactly consistency of the forward and reverse arcs of `binaryArcs`
(Bessiere et al., arXiv:0903.1139v1, §2, p. 3). -/
theorem is_gac_binary_iff {A : Type*} (R : A → A → Bool) (D : Bool → Finset A) :
    IsGAC (fun t => R (t false) (t true) = true) D ↔
      ArcConsistent (binaryArcs R) D (false, true) ∧
        ArcConsistent (binaryArcs R) D (true, false) := by
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨t, ht, hR, rfl⟩ := h false a ha
      exact ⟨t true, ht true, hR⟩
    · intro b hb
      obtain ⟨t, ht, hR, rfl⟩ := h true b hb
      exact ⟨t false, ht false, hR⟩
  · rintro ⟨hf, hr⟩ (_ | _) v hv
    · obtain ⟨b, hb, hR⟩ := hf v hv
      exact ⟨(fun x => if x then b else v), Bool.forall_bool.mpr ⟨hv, hb⟩, hR, rfl⟩
    · obtain ⟨a, ha, hR⟩ := hr v hv
      exact ⟨(fun x => if x then v else a), Bool.forall_bool.mpr ⟨ha, hv⟩, hR, rfl⟩

universe u

/-- **Generalized arc consistency and its propagator.** For any relation on a nonempty finite
scope, the projected domain `S` is the unique greatest GAC subdomain. It retains exactly the
supported values; a value of its domain, pinned there (that domain replaced by the singleton),
has support iff the product then has an allowed tuple. Componentwise unions preserve GAC. One
missing input domain empties all projections; GAC then holds of the input only in the totally
empty case. A wipe-out of the result detects infeasibility of this constraint alone. In a finite
network the witness is local to each incident constraint; in arity two this requires both oriented
arcs. See Bessiere et al., arXiv:0903.1139v1, §§2, 3.1, and Régin, AAAI-94, Definition 1, p. 363.

The projections use the caller's equality tests and decision procedure for `C`. For an arbitrary
predicate these can be supplied classically; the ambient value types need not be finite. -/
theorem gac_closure_spec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {V : ι → Type u}
    [∀ i, DecidableEq (V i)] (C : ((j : ι) → V j) → Prop) [DecidablePred C]
    (D : (j : ι) → Finset (V j)) :
    let S := gacClosure C D
    (∀ E, IsGreatest {E' | E' ≤ D ∧ IsGAC C E'} E ↔ E = S) ∧
    (∀ i v, v ∈ S i ↔ HasSupport C D i v) ∧
    (∀ i, ∀ v ∈ D i, HasSupport C D i v ↔ (allowedTuples C (Function.update D i {v})).Nonempty) ∧
    (∀ E F, IsGAC C E → IsGAC C F → IsGAC C (E ⊔ F)) ∧
    ((∃ i, D i = ∅) → (∀ i, S i = ∅) ∧ (IsGAC C D ↔ ∀ i, D i = ∅)) ∧
    ((∃ i, S i = ∅) ↔ allowedTuples C D = ∅) ∧
    (∀ {n : ℕ} {W : Fin n → Type u} (B : (x : Fin n) → Finset (W x))
      (cs : List (ScopedConstraint W)), NetworkGAC cs B ↔
        ∀ x, ∀ v ∈ B x, ∀ c ∈ cs, ∀ hx : x ∈ c.scope,
          ∃ t, (∀ j, t j ∈ B j.val) ∧ c.allows t ∧ t ⟨x, hx⟩ = v) ∧
    (∀ {A : Type u} (R : A → A → Bool) (B : Bool → Finset A),
      IsGAC (fun t => R (t false) (t true) = true) B ↔
        ArcConsistent (binaryArcs R) B (false, true) ∧
          ArcConsistent (binaryArcs R) B (true, false)) := by
  let h := is_greatest_gac_closure (C := C) (D := D)
  exact ⟨fun _ => ⟨fun hE => hE.unique h, fun hE => hE ▸ h⟩,
    fun _ _ => mem_gac_closure, fun _ _ hv => has_support_iff_pinned hv,
    fun _ _ => is_gac_sup, fun hD => ⟨projections_empty_of_missing hD,
      is_gac_iff_all_empty_of_missing hD⟩, gac_wipeout_iff,
    fun _ _ => network_gac_iff, fun R B => is_gac_binary_iff R B⟩

end Cslib.Algorithms.Lean.ArcConsistency
