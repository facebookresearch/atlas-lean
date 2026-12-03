/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching

/-!
# The ALLDIFFERENT constraint and its value graph

Variables are indexed by `Fin p` and values by `Fin v`. The domain lists are the adjacency lists
of the value graph; repetitions do not create extra edges, and values outside every list are
isolated. An ALLDIFFERENT assignment chooses a value in each variable's domain and uses each
value at most once. Its graph of pairs is a matching covering all the variables, and conversely
such a matching recovers the assignment. In particular, satisfiability reduces to comparing the
size of a maximum matching with the number of variables.

See J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94,
pp. 362–367, Definitions 2, 4 and 5 and the tuple/matching argument in the proof of Theorem 1,
<https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf>. We take the full relation of distinct domain tuples,
as specified by ALLDIFFERENT. Régin takes the right class to be the union of the domains; here
the ambient right class is fixed, so every bipartite graph on the two indexed classes is a
value graph. See also the proof of Corollary 4 in Bessiere, Katsirelos, Narodytska and Walsh,
*Circuit complexity and decompositions of global constraints*, IJCAI 2009, pp. 412–417.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AllDifferent

open BipartiteMatching (IsMatching card_le_maxMatching isMatching_maxMatching maxMatching pairs)

variable {p v : ℕ} {domains : Fin p → List (Fin v)}

/-- **Value graph of ALLDIFFERENT.** Given a domain list $D_i$ for each variable $i$, the
bipartite graph on `Fin p` and `Fin v` has an edge $(i,a)$ exactly when $a$ belongs to $D_i$.
A value from `Fin v` outside all domains remains a vertex, with no incident edge. -/
def valueGraph (domains : Fin p → List (Fin v)) : Finset (Fin p × Fin v) :=
  Finset.univ.filter fun e => e.2 ∈ domains e.1

@[simp] theorem mem_valueGraph {i : Fin p} {a : Fin v} :
    (i, a) ∈ valueGraph domains ↔ a ∈ domains i := by
  simp [valueGraph]

/-- **Every finite bipartite graph is a value graph.** On the fixed classes `Fin p` and `Fin v`,
any edge set is realized by taking each variable's domain to be its right neighbors. -/
theorem valueGraph_surjective (p v : ℕ) : Function.Surjective (@valueGraph p v) := by
  intro E
  refine ⟨fun i => (List.finRange v).filter fun a => decide ((i, a) ∈ E), ?_⟩
  ext e
  rcases e with ⟨i, a⟩
  simp

/-- **ALLDIFFERENT assignment.** A tuple indexed by the variables is allowed if its value at
$i$ is in $D_i$ and the values chosen at distinct variables are distinct. -/
def IsAssignment (domains : Fin p → List (Fin v)) (f : Fin p → Fin v) : Prop :=
  (∀ i, f i ∈ domains i) ∧ Function.Injective f

/-- **Matching covering the variables.** A matching of the value graph covers the variables if
every variable occurs as the left endpoint of an edge of the matching. -/
structure IsCoveringMatching (domains : Fin p → List (Fin v)) (M : Finset (Fin p × Fin v)) :
    Prop extends IsMatching domains M where
  /-- Each variable has a matched value. -/
  covers : ∀ i, ∃ a, (i, a) ∈ M

/-- The edge set of a tuple, with one pair $(i,f(i))$ for each variable $i$. -/
def assignmentEdges (f : Fin p → Fin v) : Finset (Fin p × Fin v) :=
  Finset.univ.map ⟨fun i => (i, f i), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_assignmentEdges {f : Fin p → Fin v} {i : Fin p} {a : Fin v} :
    (i, a) ∈ assignmentEdges f ↔ f i = a := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h
    have hji : j = i := congrArg Prod.fst hj
    subst j
    exact congrArg Prod.snd hj
  · rintro rfl
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- The graph of an allowed tuple is a matching that covers every variable. -/
theorem IsAssignment.isCoveringMatching {f : Fin p → Fin v} (hf : IsAssignment domains f) :
    IsCoveringMatching domains (assignmentEdges f) := by
  have value (e : Fin p × Fin v) (he : e ∈ assignmentEdges f) : f e.1 = e.2 :=
    mem_assignmentEdges.mp he
  refine ⟨⟨?_, ?_, ?_⟩, fun i => ⟨f i, mem_assignmentEdges.mpr rfl⟩⟩
  · intro e he
    rw [← value e he]
    exact hf.1 e.1
  · intro e he e' he' hi
    apply Prod.ext hi
    rw [← value e he, ← value e' he', hi]
  · intro e he e' he' ha
    exact Prod.ext (hf.2 ((value e he).trans (ha.trans (value e' he').symm))) ha

/-- **ALLDIFFERENT assignments correspond to covering matchings.** The map sends an allowed
assignment $f$ to the edges $(i,f(i))$. The inverse assigns each variable the value in its unique
matching edge. -/
noncomputable def assignmentEquivCoveringMatching (domains : Fin p → List (Fin v)) :
    {f : Fin p → Fin v // IsAssignment domains f} ≃
      {M : Finset (Fin p × Fin v) // IsCoveringMatching domains M} := by
  let matchedValue (M : {M // IsCoveringMatching domains M}) (i : Fin p) : Fin v :=
    Classical.choose (M.property.covers i)
  have matchedValue_mem (M : {M // IsCoveringMatching domains M}) (i : Fin p) :
      (i, matchedValue M i) ∈ M.val := Classical.choose_spec (M.property.covers i)
  refine
    { toFun := fun f => ⟨assignmentEdges f.val, f.property.isCoveringMatching⟩
      invFun := fun M => ⟨matchedValue M, ⟨fun i => M.property.edge _ (matchedValue_mem M i),
        fun i j h => congrArg Prod.fst
          (M.property.right _ (matchedValue_mem M i) _ (matchedValue_mem M j) h)⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext i
    exact (mem_assignmentEdges.mp
      (matchedValue_mem ⟨assignmentEdges f.val, f.property.isCoveringMatching⟩ i)).symm
  · intro M
    apply Subtype.ext
    ext e
    rcases e with ⟨i, a⟩
    change (i, a) ∈ assignmentEdges (matchedValue M) ↔ (i, a) ∈ M.val
    rw [mem_assignmentEdges]
    constructor
    · rintro rfl
      exact matchedValue_mem M i
    · intro he
      exact congrArg Prod.snd (M.property.left _ (matchedValue_mem M i) _ he rfl)

private theorem card_image_fst {M : Finset (Fin p × Fin v)} (hM : IsMatching domains M) :
    (M.image Prod.fst).card = M.card :=
  Finset.card_image_of_injOn fun e he e' he' h => hM.left e he e' he' h

/-- A matching of the value graph has at most as many edges as there are variables. -/
theorem card_le_numVariables {M : Finset (Fin p × Fin v)} (hM : IsMatching domains M) :
    M.card ≤ p := by
  rw [← card_image_fst hM]
  simpa only [Fintype.card_fin] using Finset.card_le_univ (M.image Prod.fst)

/-- A matching covers all variables exactly when its edge count is the number of variables. -/
theorem isCoveringMatching_iff_card_eq {M : Finset (Fin p × Fin v)} (hM : IsMatching domains M) :
    IsCoveringMatching domains M ↔ M.card = p := by
  have hfull : M.card = p ↔ M.image Prod.fst = Finset.univ := by
    simpa only [Fintype.card_fin, card_image_fst hM] using
      (Finset.card_eq_iff_eq_univ (M.image Prod.fst))
  rw [hfull]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨a, ha⟩ := h.covers i
    exact Finset.mem_image.mpr ⟨(i, a), ha, rfl⟩
  · intro h
    refine ⟨hM, fun i => ?_⟩
    have hi : i ∈ M.image Prod.fst := h.symm ▸ Finset.mem_univ i
    obtain ⟨⟨j, a⟩, he, hj⟩ := Finset.mem_image.mp hi
    change j = i at hj
    exact ⟨a, hj ▸ he⟩

/-- With as many values as variables, a variable-covering matching is perfect: it also covers
all values. -/
theorem IsCoveringMatching.covers_right {domains : Fin p → List (Fin p)}
    {M : Finset (Fin p × Fin p)} (hM : IsCoveringMatching domains M) (a : Fin p) :
    ∃ i, (i, a) ∈ M := by
  have hcard : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn fun e he e' he' h => hM.right e he e' he' h
  have hfull := (M.image Prod.snd).eq_univ_of_card (by
    rw [hcard, (isCoveringMatching_iff_card_eq hM.toIsMatching).mp hM, Fintype.card_fin])
  have ha : a ∈ M.image Prod.snd := hfull.symm ▸ Finset.mem_univ a
  obtain ⟨⟨i, b⟩, he, hb⟩ := Finset.mem_image.mp ha
  change b = a at hb
  exact ⟨i, hb ▸ he⟩

/-- **Satisfiability of ALLDIFFERENT by maximum matching.** The constraint has an allowed
tuple exactly when the maximum matching returned by `maxMatching` has one edge per variable. -/
theorem exists_assignment_iff_card_maxMatching (domains : Fin p → List (Fin v)) :
    (∃ f, IsAssignment domains f) ↔ (pairs (maxMatching domains)).card = p := by
  have hmax := isMatching_maxMatching (adj := domains)
  constructor
  · rintro ⟨f, hf⟩
    have hcover := hf.isCoveringMatching
    have hcard := (isCoveringMatching_iff_card_eq hcover.toIsMatching).mp hcover
    have hle := card_le_maxMatching hcover.toIsMatching
    rw [hcard] at hle
    exact le_antisymm (card_le_numVariables hmax) hle
  · intro hcard
    let M := (assignmentEquivCoveringMatching domains).symm
      ⟨pairs (maxMatching domains), (isCoveringMatching_iff_card_eq hmax).mpr hcard⟩
    exact ⟨M.val, M.property⟩

end Cslib.Algorithms.Lean.AllDifferent
