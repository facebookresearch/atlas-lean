/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sigma

/-!
# FGLSS conflict graph of a nonadaptive PCP verifier

At a fixed input, a vertex records a random string and an accepting Boolean assignment to the
positions queried on that string. The verifier receives answers in query-list order, but the
assignment is indexed by distinct positions, so repeated queries always have equal answers.
Adjacency is *conflict*, the complement of consistency adjacency between distinct vertices.
The query and decision maps have the types used by `Cslib.Complexity.Classes.PCP`.

## References

* Uriel Feige, Shafi Goldwasser, László Lovász, Shmuel Safra and Mario Szegedy,
  *Interactive Proofs and the Hardness of Approximating Cliques*, J. ACM 43(2) (1996), 268–292,
  [Definitions 3.2–3.4, p. 276](https://doi.org/10.1145/226643.226652). The graph here uses
  the conflict convention and specializes the transcript model to nonadaptive bit queries.
-/

public section

namespace Cslib.Complexity.PCP

variable {queries : List Bool × List Bool → List ℕ}
variable {accepts : List Bool × List Bool × List Bool → Bool} {x : List Bool} {r : ℕ}

/-- **Accepting view.** With input `x` and `r` random bits, a view consists of the random string
and one bit per distinct queried position. Membership proofs do not affect the bits. Feeding
these bits in query order (including repetitions) to `accepts` must yield `true`. If no positions
are queried, the decision map receives the empty list. See Feige et al., Definition 3.2, p. 276.
-/
structure FGLSSView (queries : List Bool × List Bool → List ℕ)
    (accepts : List Bool × List Bool × List Bool → Bool) (x : List Bool) (r : ℕ) where
  /-- The `r` random bits of this view. -/
  coins : Fin r → Bool
  /-- One Boolean answer per distinct queried position. -/
  answer : (↑(queries (x, List.ofFn coins)).toFinset : Type) → Bool
  /-- The verifier accepts the answers listed in their original query order. -/
  accepted : accepts (x, List.ofFn coins, (queries (x, List.ofFn coins)).attach.map
    (fun p => answer ⟨p.val, List.mem_toFinset.mpr p.property⟩)) = true

/-- **Equality of accepting views.** Two views with the same random bits and equal answers at
every common query position are equal. Their acceptance certificates carry no additional data. -/
theorem FGLSSView.eq_of_coins_eq_of_answers_eq {v w : FGLSSView queries accepts x r}
    (hc : v.coins = w.coins)
    (ha : ∀ (p : ℕ) (hv : p ∈ (queries (x, List.ofFn v.coins)).toFinset)
      (hw : p ∈ (queries (x, List.ofFn w.coins)).toFinset), v.answer ⟨p, hv⟩ = w.answer ⟨p, hw⟩) :
    v = w := by
  cases v with
  | mk vc va hv =>
    cases w with
    | mk wc wa hw =>
      dsimp at hc
      subst wc
      have h : va = wa := funext fun p => ha p.val p.property p.property
      subst wa
      rfl

instance : Finite (FGLSSView queries accepts x r) := by
  refine Finite.of_injective
    (fun v => (⟨v.coins, v.answer⟩ : Σ ρ : Fin r → Bool,
      (↑(queries (x, List.ofFn ρ)).toFinset : Type) → Bool)) ?_
  rintro ⟨vc, va, hv⟩ ⟨wc, wa, hw⟩ h
  obtain ⟨hc, ha⟩ := Sigma.ext_iff.mp h
  change vc = wc at hc
  subst wc
  cases eq_of_heq ha
  rfl

/-- **FGLSS conflict graph.** For fixed `x` and `r`, the vertices are the accepting views of the
nonadaptive query and decision maps `queries` and `accepts`. Two views are adjacent exactly when
their answers disagree at a position queried in both views. Conflict implies distinctness; views
with the same random bits are adjacent whenever they are distinct. This is the complement of the
consistency graph of Feige et al., Definitions 3.2–3.4 (p. 276), for nonadaptive Boolean queries.
-/
def fglssGraph (queries : List Bool × List Bool → List ℕ)
    (accepts : List Bool × List Bool × List Bool → Bool) (x : List Bool) (r : ℕ) :
    SimpleGraph (FGLSSView queries accepts x r) where
  Adj v w := ∃ (p : ℕ) (hv : p ∈ (queries (x, List.ofFn v.coins)).toFinset)
    (hw : p ∈ (queries (x, List.ofFn w.coins)).toFinset), v.answer ⟨p, hv⟩ ≠ w.answer ⟨p, hw⟩
  symm := ⟨by
    rintro v w ⟨p, hv, hw, h⟩
    exact ⟨p, hw, hv, Ne.symm h⟩⟩
  loopless := ⟨by
    rintro v ⟨p, hv, hw, h⟩
    exact h rfl⟩

/-- **Adjacency from the original query lists.** The graph has an edge precisely when a position
in both query lists receives unequal bits. Multiplicity of that position does not matter. -/
theorem fglssGraph_adj_iff {v w : FGLSSView queries accepts x r} :
    (fglssGraph queries accepts x r).Adj v w ↔
      ∃ (p : ℕ) (hv : p ∈ queries (x, List.ofFn v.coins))
        (hw : p ∈ queries (x, List.ofFn w.coins)),
        v.answer ⟨p, List.mem_toFinset.mpr hv⟩ ≠ w.answer ⟨p, List.mem_toFinset.mpr hw⟩ := by
  constructor
  · rintro ⟨p, hv, hw, h⟩
    exact ⟨p, List.mem_toFinset.mp hv, List.mem_toFinset.mp hw, h⟩
  · rintro ⟨p, hv, hw, h⟩
    exact ⟨p, List.mem_toFinset.mpr hv, List.mem_toFinset.mpr hw, h⟩

/-- **Distinct views of the same random string are adjacent.** Their queries are identical, and
if their bits agreed at each position, the two vertices would be equal. -/
theorem fglssGraph_adj_of_coins_eq {v w : FGLSSView queries accepts x r}
    (hc : v.coins = w.coins) (hne : v ≠ w) : (fglssGraph queries accepts x r).Adj v w := by
  classical
  by_contra h
  apply hne
  apply FGLSSView.eq_of_coins_eq_of_answers_eq hc
  intro p hv hw
  by_contra hbit
  exact h (fglssGraph_adj_iff.mpr ⟨p, List.mem_toFinset.mp hv, List.mem_toFinset.mp hw, hbit⟩)

/-- **Acceptance is the existence of a matching vertex.** With fixed input and random string,
a global Boolean proof is accepted exactly when the graph has a view for that string whose
answers are the restriction of the proof to the queried positions. -/
theorem accepts_iff_exists_fglssView (ρ : Fin r → Bool) (proof : ℕ → Bool) :
    accepts (x, List.ofFn ρ, (queries (x, List.ofFn ρ)).map proof) = true ↔
      ∃ v : FGLSSView queries accepts x r, v.coins = ρ ∧ ∀ p, v.answer p = proof p.val := by
  have hmap (coins : Fin r → Bool) (a : (↑(queries (x, List.ofFn coins)).toFinset : Type) → Bool)
      (ha : ∀ p, a p = proof p.val) :
      (queries (x, List.ofFn coins)).attach.map (fun p =>
        a ⟨p.val, List.mem_toFinset.mpr p.property⟩) =
          (queries (x, List.ofFn coins)).map proof := by
    simp only [ha, List.attach_map_val]
  constructor
  · intro h
    refine ⟨⟨ρ, fun p => proof p.val, ?_⟩, rfl, fun _ => rfl⟩
    rwa [hmap ρ _ (fun _ => rfl)]
  · rintro ⟨v, hc, ha⟩
    rw [← hc, ← hmap v.coins v.answer ha]
    exact v.accepted

/-- **PCP witnesses in terms of accepting views.** A language in `PCP(rbound, qbound)` supplies
polynomial-time query and decision maps, with the same query bound. At each input `x`, it has
completeness at least `2/3` and soundness at most `1/3` when a successful random string is counted
by the existence of a matching vertex for that proof. -/
theorem exists_fglss_verifier_of_pcp {rbound qbound : ℕ → ℕ}
    {L : MetaMathlibExt.ComplexityTheory.DecisionProblem} (h : L ∈ Classes.PCP rbound qbound) :
    ∃ (queries : List Bool × List Bool → List ℕ)
      (accepts : List Bool × List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime queries ∧
      MetaMathlibExt.ComplexityTheory.IsPolyTime accepts ∧
      (∀ x rand, (queries (x, rand)).length ≤ qbound x.length) ∧
      ∀ x,
        (L x = true → ∃ proof : ℕ → Bool,
          3 * Set.ncard {ρ : Fin (rbound x.length) → Bool |
            ∃ v : FGLSSView queries accepts x (rbound x.length),
              v.coins = ρ ∧ ∀ p, v.answer p = proof p.val} ≥ 2 * 2 ^ (rbound x.length)) ∧
        (L x = false → ∀ proof : ℕ → Bool,
          3 * Set.ncard {ρ : Fin (rbound x.length) → Bool |
            ∃ v : FGLSSView queries accepts x (rbound x.length),
              v.coins = ρ ∧ ∀ p, v.answer p = proof p.val} ≤ 2 ^ (rbound x.length)) := by
  obtain ⟨Q, D, hQ, hD, hbound, hsuccess⟩ := h
  refine ⟨Q, D, hQ, hD, hbound, fun x => ?_⟩
  simpa only [accepts_iff_exists_fglssView] using hsuccess x

end Cslib.Complexity.PCP
