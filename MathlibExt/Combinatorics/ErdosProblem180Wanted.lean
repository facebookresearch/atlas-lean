/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 180
-/
module

public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem180Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-180`),
CC BY 4.0. -/


/-- A finite simple graph on the vertex type `Fin vertNum`, given by a symmetric, loopless,
decidable adjacency relation. -/
structure SimpleFiniteGraph where
  /-- The number of vertices; the vertices are `Fin vertNum`. -/
  vertNum : Nat
  /-- The adjacency relation; `symm` and `loopless` make it symmetric and irreflexive. -/
  Adj : Fin vertNum → Fin vertNum → Prop
  symm : ∀ u v, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v
  /-- Decidability of `Adj`, used by `edgeCount` to count adjacent pairs. -/
  decAdj : DecidableRel Adj

/-- The number of edges of `G`: the number of ordered pairs of adjacent vertices, divided by two. -/
def edgeCount (G : SimpleFiniteGraph) : Nat :=
  letI : DecidableRel G.Adj := G.decAdj
  ((Finset.univ : Finset (Fin G.vertNum × Fin G.vertNum)).filter
    (fun p : Fin G.vertNum × Fin G.vertNum => G.Adj p.1 p.2)).card / 2

/-- `G` contains a copy of `H` as a not necessarily induced subgraph: some injective map from the
vertices of `H` to those of `G` sends adjacent pairs to adjacent pairs. -/
def ContainsSubgraph (G H : SimpleFiniteGraph) : Prop :=
  ∃ f : Fin H.vertNum → Fin G.vertNum, Function.Injective f ∧
    ∀ u v : Fin H.vertNum, H.Adj u v → G.Adj (f u) (f v)

/-- `ex(n;F)` is the maximum number of edges among graphs on exactly `n` vertices
that contain no member of `F` as a (not necessarily induced) subgraph, i.e. no
injective adjacency-preserving map. The comparison `ex(n;G) ≤ C * ex(n;F)` for
all large `n` is expressed without imposing an arbitrary value on the empty
maximum: it is equivalent to requiring that every `n`-vertex graph avoiding
`{G}` has its edge count bounded by `C` times the edge count of some
`n`-vertex graph avoiding `F`; when both feasible sets are empty the
condition holds vacuously, and when only the `F`-feasible set is empty it
fails for any witnessing `Ga`, matching the lattice supremum behaviour
without assigning the unsupported fallback value `0`. -/
def conjecture : Prop :=
  ∀ (F : Set SimpleFiniteGraph), Set.Finite F → F.Nonempty →
    ∃ G ∈ F, ∃ C : Nat, 0 < C ∧ ∃ n₀ : Nat, ∀ n : Nat, n ≥ n₀ →
      ∀ (Ga : SimpleFiniteGraph), Ga.vertNum = n →
        (∀ H ∈ ({G} : Set SimpleFiniteGraph), ¬ ContainsSubgraph Ga H) →
          ∃ (Fa : SimpleFiniteGraph), Fa.vertNum = n ∧
            (∀ H ∈ F, ¬ ContainsSubgraph Fa H) ∧ edgeCount Ga ≤ C * edgeCount Fa

/-- The star `K_{1,n-1}` on `n` vertices: vertex `0` is adjacent to every other vertex and there
are no other edges. `starGraph 3` is `K_{1,2}`. -/
abbrev starGraph (n : Nat) : SimpleFiniteGraph where
  vertNum := n
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := by
    intro u v h
    exact h.symm
  loopless := by
    intro v h
    omega
  decAdj := fun u v =>
    inferInstanceAs (Decidable ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)))

/-- The graph on `n` vertices whose edges are the pairs `{2 k, 2 k + 1}` with `2 k + 1 < n`.
`matchGraph 4` is `2 K_2`, two disjoint edges, and every vertex of `matchGraph n` lies on at most
one edge. -/
abbrev matchGraph (n : Nat) : SimpleFiniteGraph where
  vertNum := n
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := by
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    intro v h
    exact h.2 rfl
  decAdj := fun u v => inferInstanceAs (Decidable (u.val / 2 = v.val / 2 ∧ u ≠ v))

/-- Three distinct vertices `a`, `b`, `c` with `a` adjacent to `b` and to `c` give a copy of
`K_{1,2}`. -/
theorem contains_star3 (G : SimpleFiniteGraph) {a b c : Fin G.vertNum}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : G.Adj a b) (h2 : G.Adj a c) :
    ContainsSubgraph G (starGraph 3) := by
  refine ⟨![a, b, c], ?_, ?_⟩
  · rintro (i : Fin 3) (j : Fin 3) hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro (u : Fin 3) (v : Fin 3) huv
    have h1' := G.symm _ _ h1
    have h2' := G.symm _ _ h2
    fin_cases u <;> fin_cases v <;> simp_all

/-- Two edges `a ~ b` and `c ~ d` of a finite simple graph give a copy of `2 K_2` when their
endpoint sets are disjoint. Looplessness makes the endpoints of each edge distinct. -/
theorem contains_match4 (G : SimpleFiniteGraph) {a b c d : Fin G.vertNum}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj c d) :
    ContainsSubgraph G (matchGraph 4) := by
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · have hab : a ≠ b := fun h => G.loopless a (h ▸ h1)
    have hcd : c ≠ d := fun h => G.loopless c (h ▸ h2)
    rintro (i : Fin 4) (j : Fin 4) hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro (u : Fin 4) (v : Fin 4) huv
    have h1' := G.symm _ _ h1
    have h2' := G.symm _ _ h2
    fin_cases u <;> fin_cases v <;> simp_all

/-- A graph that contains neither `K_{1,2}` nor `2 K_2` has at most one edge: any two adjacent
ordered pairs `(a, b)` and `(c, d)` are equal or reverse to each other. -/
theorem edgeCount_le_one (Fa : SimpleFiniteGraph)
    (h1 : ¬ ContainsSubgraph Fa (starGraph 3)) (h2 : ¬ ContainsSubgraph Fa (matchGraph 4)) :
    edgeCount Fa ≤ 1 := by
  have key : ∀ a b c d : Fin Fa.vertNum, Fa.Adj a b → Fa.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
    intro a b c d hab hcd
    have hba := Fa.symm _ _ hab
    have hdc := Fa.symm _ _ hcd
    have hne1 : a ≠ b := fun h => Fa.loopless a (h ▸ hab)
    have hne2 : c ≠ d := fun h => Fa.loopless c (h ▸ hcd)
    rcases eq_or_ne c a with hca | hca
    · rcases eq_or_ne d b with hdb | hdb
      · exact Or.inl ⟨hca, hdb⟩
      · exfalso
        have hda : d ≠ a := fun h => hne2 (hca.trans h.symm)
        exact h1 (contains_star3 Fa hne1 (Ne.symm hda) (Ne.symm hdb) hab
          (by rw [← hca]; exact hcd))
    · rcases eq_or_ne c b with hcb | hcb
      · rcases eq_or_ne d a with hda | hda
        · exact Or.inr ⟨hcb, hda⟩
        · exfalso
          have hdb : d ≠ b := fun h => hne2 (hcb.trans h.symm)
          exact h1 (contains_star3 Fa (Ne.symm hne1) (Ne.symm hdb) (Ne.symm hda) hba
            (by rw [← hcb]; exact hcd))
      · rcases eq_or_ne d a with hda | hda
        · exfalso
          exact h1 (contains_star3 Fa hne1 (Ne.symm hca) (Ne.symm hcb) hab
            (by rw [← hda]; exact hdc))
        · rcases eq_or_ne d b with hdb | hdb
          · exfalso
            exact h1 (contains_star3 Fa (Ne.symm hne1) (Ne.symm hcb) (Ne.symm hca) hba
              (by rw [← hdb]; exact hdc))
          · exfalso
            exact h2 (contains_match4 Fa (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb)
              (Ne.symm hdb) hab hcd)
  have hsub : ∀ s : Finset (Fin Fa.vertNum × Fin Fa.vertNum),
      (∀ p ∈ s, Fa.Adj p.1 p.2) → s.card ≤ 2 := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hss : s ⊆ {p, (p.2, p.1)} := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases key p.1 p.2 q.1 q.2 (hs p hp) (hs q hq) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl (Prod.ext e1 e2)
        · exact Or.inr (Prod.ext e1 e2)
      exact (Finset.card_le_card hss).trans Finset.card_le_two
  dsimp only [edgeCount]
  refine (Nat.div_le_div_right (hsub _ ?_)).trans (by norm_num)
  intro p hp
  let _ : DecidableRel Fa.Adj := Fa.decAdj
  exact (Finset.mem_filter.1 hp).2

/-- The matching graph has no `K_{1,2}`: a vertex has at most one neighbour. -/
theorem matchGraph_avoids_star3 (n : Nat) : ¬ ContainsSubgraph (matchGraph n) (starGraph 3) := by
  rintro ⟨f, hf, hadj⟩
  obtain ⟨v0, h0⟩ : ∃ v : Fin (starGraph 3).vertNum, v.val = 0 := ⟨⟨0, by decide⟩, rfl⟩
  obtain ⟨v1, h1⟩ : ∃ v : Fin (starGraph 3).vertNum, v.val = 1 := ⟨⟨1, by decide⟩, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v : Fin (starGraph 3).vertNum, v.val = 2 := ⟨⟨2, by decide⟩, rfl⟩
  have a01 : (starGraph 3).Adj v0 v1 := by
    change (v0.val = 0 ∧ v1.val ≠ 0) ∨ (v1.val = 0 ∧ v0.val ≠ 0)
    omega
  have a02 : (starGraph 3).Adj v0 v2 := by
    change (v0.val = 0 ∧ v2.val ≠ 0) ∨ (v2.val = 0 ∧ v0.val ≠ 0)
    omega
  have n12 : (f v1).val ≠ (f v2).val := fun h => by
    have := congrArg Fin.val (hf (Fin.ext h))
    omega
  obtain ⟨e01, n01⟩ := hadj v0 v1 a01
  obtain ⟨e02, n02⟩ := hadj v0 v2 a02
  have n01' : (f v0).val ≠ (f v1).val := fun h => n01 (Fin.ext h)
  have n02' : (f v0).val ≠ (f v2).val := fun h => n02 (Fin.ext h)
  omega

/-- The star has no `2 K_2`: every edge contains vertex `0`. -/
theorem starGraph_avoids_match4 (n : Nat) : ¬ ContainsSubgraph (starGraph n) (matchGraph 4) := by
  rintro ⟨f, hf, hadj⟩
  obtain ⟨w0, h0⟩ : ∃ v : Fin (matchGraph 4).vertNum, v.val = 0 := ⟨⟨0, by decide⟩, rfl⟩
  obtain ⟨w1, h1⟩ : ∃ v : Fin (matchGraph 4).vertNum, v.val = 1 := ⟨⟨1, by decide⟩, rfl⟩
  obtain ⟨w2, h2⟩ : ∃ v : Fin (matchGraph 4).vertNum, v.val = 2 := ⟨⟨2, by decide⟩, rfl⟩
  obtain ⟨w3, h3⟩ : ∃ v : Fin (matchGraph 4).vertNum, v.val = 3 := ⟨⟨3, by decide⟩, rfl⟩
  have a01 : (matchGraph 4).Adj w0 w1 := by
    refine ⟨by omega, fun h => ?_⟩
    have := congrArg Fin.val h
    omega
  have a23 : (matchGraph 4).Adj w2 w3 := by
    refine ⟨by omega, fun h => ?_⟩
    have := congrArg Fin.val h
    omega
  have inj : ∀ x y : Fin (matchGraph 4).vertNum, x.val ≠ y.val → (f x).val ≠ (f y).val :=
    fun x y hxy h => hxy (congrArg Fin.val (hf (Fin.ext h)))
  have n02 := inj w0 w2 (by omega)
  have n03 := inj w0 w3 (by omega)
  have n12 := inj w1 w2 (by omega)
  have n13 := inj w1 w3 (by omega)
  have g01 : ((f w0).val = 0 ∧ (f w1).val ≠ 0) ∨ ((f w1).val = 0 ∧ (f w0).val ≠ 0) :=
    hadj w0 w1 a01
  have g23 : ((f w2).val = 0 ∧ (f w3).val ≠ 0) ∨ ((f w3).val = 0 ∧ (f w2).val ≠ 0) :=
    hadj w2 w3 a23
  omega

/-- The matching graph has at least `C + 1` edges once `2 C + 2 ≤ n`. -/
theorem le_edgeCount_matchGraph (C n : Nat) (hn : 2 * C + 2 ≤ n) :
    C + 1 ≤ edgeCount (matchGraph n) := by
  dsimp only [edgeCount]
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  let f : Fin (C + 1) × Bool → Fin n × Fin n := fun p =>
    if p.2 then
      (⟨2 * p.1.val, by have := p.1.isLt; omega⟩, ⟨2 * p.1.val + 1, by have := p.1.isLt; omega⟩)
    else
      (⟨2 * p.1.val + 1, by have := p.1.isLt; omega⟩, ⟨2 * p.1.val, by have := p.1.isLt; omega⟩)
  have hcard : (Finset.univ : Finset (Fin (C + 1) × Bool)).card = (C + 1) * 2 := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p _
    obtain ⟨i, b⟩ := p
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases b <;> simp [f, Fin.ext_iff] <;> omega
  · intro p _ q _ h
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    cases b <;> cases b' <;> simp [f, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega

/-- The star has at least `C + 1` edges once `C + 2 ≤ n`. -/
theorem le_edgeCount_starGraph (C n : Nat) (hn : C + 2 ≤ n) :
    C + 1 ≤ edgeCount (starGraph n) := by
  dsimp only [edgeCount]
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  let f : Fin (C + 1) × Bool → Fin n × Fin n := fun p =>
    if p.2 then
      (⟨0, by omega⟩, ⟨p.1.val + 1, by have := p.1.isLt; omega⟩)
    else
      (⟨p.1.val + 1, by have := p.1.isLt; omega⟩, ⟨0, by omega⟩)
  have hcard : (Finset.univ : Finset (Fin (C + 1) × Bool)).card = (C + 1) * 2 := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p _
    obtain ⟨i, b⟩ := p
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases b <;> simp [f]
  · intro p _ q _ h
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    cases b <;> cases b'
    · simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Fin.mk.injEq] at h
      omega
    · simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Fin.mk.injEq] at h
      omega
    · simp only [f, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

/--
**Negation of the unrestricted finite-family form of Erdős Problem 180, as a statement.**

This is the statement that not every finite nonempty family $\mathcal F$ of finite simple graphs has
a member $G$ whose extremal number is at most a constant multiple of that of $\mathcal F$ for all
large $n$, with the comparison expressed as on the conjecture's page. The Erdős Problems page for
Problem 180 records Hunter's "folklore counterexample" to this unrestricted form, a star and a
matching each with at least two edges, and adds "This conjecture may still hold for all other
$\mathcal{F}$." The family taken here is $\mathcal F=\{K_{1,2},2K_2\}$, a star with two edges and a
matching with two edges. Both forbidden graphs are forests, so this statement does not bear on the
corrected conjecture, in which every forbidden graph must contain a cycle. A negative answer to that
corrected conjecture has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical
Computer Science*, Chapter 10, Theorem 1.1 (p. 237; version of 6 August 2026); the source is a
preprint; no published version is listed. The Erdős Problems page states "This was disproved by an
internal model at OpenAI" (page read 9 December 2026).

Source: Erdős Problems #180, https://www.erdosproblems.com/180 (read 9 December 2026); OpenAI, Ten
Advances in Mathematics and Theoretical Computer Science, Chapter 10, Theorem 1.1, p. 237 (version
of 6 August 2026), https://cdn.openai.com/pdf/ten-proofs-oai.pdf.
-/
theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨G, hG, C, _, n₀, hC⟩ := h {starGraph 3, matchGraph 4}
    ((Set.finite_singleton _).insert _) ⟨starGraph 3, Or.inl rfl⟩
  have hF : ∀ Fa : SimpleFiniteGraph,
      (∀ H ∈ ({starGraph 3, matchGraph 4} : Set SimpleFiniteGraph), ¬ ContainsSubgraph Fa H) →
        edgeCount Fa ≤ 1 := fun Fa hFa =>
    edgeCount_le_one Fa (hFa _ (Or.inl rfl)) (hFa _ (Or.inr rfl))
  rcases hG with rfl | hG
  · obtain ⟨Fa, -, hFa, hle⟩ := hC (n₀ + 2 * C + 2) (by omega) (matchGraph (n₀ + 2 * C + 2)) rfl
      (by
        rintro H rfl
        exact matchGraph_avoids_star3 _)
    have h1 := hF Fa hFa
    have h2 := le_edgeCount_matchGraph C (n₀ + 2 * C + 2) (by omega)
    have h3 : C * edgeCount Fa ≤ C := by simpa using Nat.mul_le_mul_left C h1
    omega
  · rw [Set.mem_singleton_iff] at hG
    subst hG
    obtain ⟨Fa, -, hFa, hle⟩ := hC (n₀ + C + 2) (by omega) (starGraph (n₀ + C + 2)) rfl
      (by
        rintro H rfl
        exact starGraph_avoids_match4 _)
    have h1 := hF Fa hFa
    have h2 := le_edgeCount_starGraph C (n₀ + C + 2) (by omega)
    have h3 : C * edgeCount Fa ≤ C := by simpa using Nat.mul_le_mul_left C h1
    omega

end MathlibExt.Combinatorics.ErdosProblem180Wanted
