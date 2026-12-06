/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.CriticalGraphBipartiteDistanceErdosProblem744
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Order.Preorder.Finite

/-!
# Refutation of the bipartite-distance conjecture for critical graphs

This module defines the conjecture and refutes it using critical graphs of unbounded order
with a bounded number of monochromatic pairs. A complete equipartite graph with two vertices
in each part forces an attached odd cycle to use only two colours. Minimal non-colourable
subgraphs retain every cycle vertex, since removing any cycle vertex permits a colouring.

Source: T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744.
V. Rödl and Z. Tuza, On color critical graphs, J. Combin. Theory Ser. B 38 (1985), 204–213.
A. V. Kostochka and B. M. Reiniger, European J. Combin. 46 (2015), 89–94,
https://doi.org/10.1016/j.ejc.2014.12.002.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

/-- Erdős Problem 744, main question: for every large fixed `k`, `f_k(n) → ∞`, where `f_k(n)` is
the least number of edges whose deletion makes some `k`-critical graph on `n` vertices bipartite;
i.e. for every `M`, for all large `n`, every `k`-critical graph on `n` vertices needs at least `M`
deletions. -/
def criticalBipartiteDistanceTendsToInfinity : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    IsCritical G k → ∀ c : Fin n → Bool, 2 * M ≤ monochromaticPairs G c

open SimpleGraph

private abbrev Core (r : ℕ) := Fin (r + 2) × Fin 2

private abbrev Vertices (r m : ℕ) := Core r ⊕ Fin (2 * m + 3)

private def constructionAdj {r m : ℕ} : Vertices r m → Vertices r m → Prop
  | .inl a, .inl b => (completeEquipartiteGraph (r + 2) 2).Adj a b
  | .inl a, .inr i => a.1.val < r ∧ a.2.val = i.val % 2
  | .inr i, .inl a => a.1.val < r ∧ a.2.val = i.val % 2
  | .inr i, .inr j => (cycleGraph (2 * m + 3)).Adj i j

private def construction (r m : ℕ) : SimpleGraph (Vertices r m) where
  Adj := constructionAdj
  symm.symm := by
    intro v w h
    cases v <;> cases w
    · exact (completeEquipartiteGraph (r + 2) 2).adj_symm h
    · exact h
    · exact h
    · exact (cycleGraph (2 * m + 3)).adj_symm h
  loopless.irrefl := by
    intro v
    cases v with
    | inl a => exact (completeEquipartiteGraph (r + 2) 2).loopless.irrefl a
    | inr i => exact (cycleGraph (2 * m + 3)).loopless.irrefl i

private theorem construction_not_colorable (r m : ℕ) :
    ¬ (construction r m).Colorable (r + 2) := by
  rintro ⟨c⟩
  let f (a : Fin (r + 2)) := c (.inl (a, 0))
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact c.valid (v := .inl (a, 0)) (w := .inl (b, 0)) hne hab
  let e : Fin (r + 2) ≃ Fin (r + 2) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  have hcore (a : Core r) : e.symm (c (.inl a)) = a.1 := by
    by_contra hne
    have h := c.valid (v := .inl a) (w := .inl (e.symm (c (.inl a)), 0))
      (Ne.symm hne)
    apply h
    change c (.inl a) = e (e.symm (c (.inl a)))
    exact (e.apply_symm_apply _).symm
  have hcycle (i : Fin (2 * m + 3)) : r ≤ (e.symm (c (.inr i))).val := by
    by_contra h
    let a : Core r := (e.symm (c (.inr i)), ⟨i.val % 2, by omega⟩)
    have hne := c.valid (v := .inl a) (w := .inr i) ⟨by
        change (e.symm (c (.inr i))).val < r
        omega, rfl⟩
    apply hne
    apply e.symm.injective
    exact hcore a
  let d : (cycleGraph (2 * m + 3)).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨(e.symm (c (.inr i))).val - r, by
      have := (e.symm (c (.inr i))).isLt
      have := hcycle i
      omega⟩) fun {i j} hij heq ↦ by
        apply c.valid (v := .inr i) (w := .inr j) hij
        apply e.symm.injective
        apply Fin.ext
        have heq' := congrArg Fin.val heq
        change (e.symm (c (.inr i))).val - r = (e.symm (c (.inr j))).val - r at heq'
        have := hcycle i
        have := hcycle j
        omega
  have hle := d.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd _ (by omega) ⟨m + 1, by omega⟩] at hle
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle

private def pathColour {m : ℕ} (cut i : Fin (2 * m + 3)) : ℕ :=
  (if i.val < cut.val then i.val else i.val + 1) % 2

private theorem pathColour_valid {m : ℕ} (cut : Fin (2 * m + 3))
    {i j : Fin (2 * m + 3)} (h : (cycleGraph (2 * m + 3)).Adj i j)
    (hi : i ≠ cut) (hj : j ≠ cut) : pathColour cut i ≠ pathColour cut j := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at h
  have hi' := i.isLt
  have hj' := j.isLt
  have hc := cut.isLt
  have hni : i.val ≠ cut.val := fun h ↦ hi (Fin.ext h)
  have hnj : j.val ≠ cut.val := fun h ↦ hj (Fin.ext h)
  rcases h with h | h
  all_goals
    have heq := congrArg Fin.val h
    simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last] at heq
    unfold pathColour
    split_ifs at heq ⊢ <;> omega

private def cutColour {r m : ℕ} (cut : Fin (2 * m + 3)) : Vertices r m → Fin (r + 2)
  | .inl a => a.1
  | .inr i => ⟨r + pathColour cut i, by unfold pathColour; omega⟩

private theorem cutColour_valid {r m : ℕ} (cut : Fin (2 * m + 3))
    {v w : Vertices r m} (h : (construction r m).Adj v w)
    (hv : v ≠ .inr cut) (hw : w ≠ .inr cut) : cutColour cut v ≠ cutColour cut w := by
  cases v with
  | inl a =>
    cases w with
    | inl b => exact h
    | inr j =>
      change a.1.val < r ∧ _ at h
      simp only [cutColour, ne_eq, Fin.ext_iff]
      omega
  | inr i =>
    cases w with
    | inl b =>
      change b.1.val < r ∧ _ at h
      simp only [cutColour, ne_eq, Fin.ext_iff]
      omega
    | inr j =>
      have hne := pathColour_valid cut h (fun h ↦ hv (congrArg Sum.inr h))
        (fun h ↦ hw (congrArg Sum.inr h))
      simp only [cutColour, ne_eq, Fin.ext_iff]
      omega

private theorem construction_colorable (r m : ℕ) :
    (construction r m).Colorable (r + 3) := by
  let cut : Fin (2 * m + 3) := 0
  refine ⟨Coloring.mk
    (fun v ↦ if v = .inr cut then Fin.last (r + 2) else (cutColour cut v).castSucc) ?_⟩
  intro v w h
  split_ifs with hv hw hw
  · exact ((construction r m).ne_of_adj h (hv.trans hw.symm)).elim
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact fun heq ↦ cutColour_valid cut h hv hw (Fin.castSucc_injective _ heq)

private def partition {r m : ℕ} : Vertices r m → Bool
  | .inl a => decide (a.2.val = 1)
  | .inr i => decide (i.val % 2 = 0)

private def exceptionalPairs (r m : ℕ) : Finset (Vertices r m × Vertices r m) :=
  (Finset.univ : Finset (Core r × Core r)).image (fun p ↦ (.inl p.1, .inl p.2)) ∪
    {(.inr 0, .inr (Fin.last (2 * m + 2))), (.inr (Fin.last (2 * m + 2)), .inr 0)}

private theorem exceptionalPairs_mem {r m : ℕ} {v w : Vertices r m}
    (h : (construction r m).Adj v w) (heq : partition v = partition w) :
    (v, w) ∈ exceptionalPairs r m := by
  classical
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
    | inr j =>
      change a.1.val < r ∧ a.2.val = j.val % 2 at h
      have ha := a.2.isLt
      simp only [partition, decide_eq_decide] at heq
      omega
  | inr i =>
    cases w with
    | inl b =>
      change b.1.val < r ∧ b.2.val = i.val % 2 at h
      have hb := b.2.isLt
      simp only [partition, decide_eq_decide] at heq
      omega
    | inr j =>
      have hi := i.isLt
      have hj := j.isLt
      have hp : i.val % 2 = j.val % 2 := by
        simp only [partition, decide_eq_decide] at heq
        omega
      change (cycleGraph (2 * m + 3)).Adj i j at h
      rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at h
      apply Finset.mem_union_right
      rcases h with h | h
      · have he := congrArg Fin.val h
        simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last] at he
        split_ifs at he with hjlast
        · have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
          have hjlast' : j = Fin.last (2 * m + 2) := Fin.ext hjlast
          simp [hi0, hjlast']
        · omega
      · have he := congrArg Fin.val h
        simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last] at he
        split_ifs at he with hilast
        · have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
          have hilast' : i = Fin.last (2 * m + 2) := Fin.ext hilast
          simp [hj0, hilast']
        · omega

private theorem exceptionalPairs_card (r m : ℕ) :
    (exceptionalPairs r m).card ≤ (2 * (r + 2)) ^ 2 + 2 := by
  classical
  unfold exceptionalPairs
  calc
    _ ≤ (Finset.univ : Finset (Core r × Core r)).card + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le)
        Finset.card_le_two)
    _ = _ := by simp [Core, Fintype.card_prod, pow_two, Nat.mul_comm]

private theorem unbounded_critical (r m : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 * m + 3 ≤ n ∧ IsCritical G (r + 3) ∧
      ∃ c, monochromaticPairs G c ≤ (2 * (r + 2)) ^ 2 + 2 := by
  classical
  let s : Set (construction r m).Subgraph := {S | ¬ S.coe.Colorable (r + 2)}
  have htop : (⊤ : (construction r m).Subgraph) ∈ s := by
    intro h
    exact construction_not_colorable r m
      (h.of_hom (Subgraph.topIso (G := construction r m)).symm.toHom)
  obtain ⟨S, hS⟩ := (Set.toFinite s).exists_minimal ⟨⊤, htop⟩
  have hnot : ¬ S.coe.Colorable (r + 2) := hS.1
  have hcycle (i : Fin (2 * m + 3)) : Sum.inr i ∈ S.verts := by
    by_contra hi
    apply hnot
    refine ⟨Coloring.mk (fun v ↦ cutColour i v.val) ?_⟩
    intro v w h
    exact cutColour_valid i (S.adj_sub h)
      (fun he ↦ hi (he ▸ v.prop)) (fun he ↦ hi (he ▸ w.prop))
  let inst : Fintype S.verts := Fintype.ofFinite _
  let n := Fintype.card S.verts
  let e : Fin n ≃ S.verts := (Fintype.equivFin S.verts).symm
  let G := S.coe.comap e
  let iso : G ≃g S.coe := Iso.comap e S.coe
  have hn : 2 * m + 3 ≤ n := by
    let f (i : Fin (2 * m + 3)) : S.verts := ⟨.inr i, hcycle i⟩
    have hf : Function.Injective f := fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)
    simpa [n] using Fintype.card_le_of_injective f hf
  refine ⟨n, G, hn, ⟨?_, ?_⟩, partition ∘ Subtype.val ∘ e, ?_⟩
  · rw [chromaticNumber_congr iso]
    exact (chromaticNumber_eq_iff_colorable_not_colorable (n := r + 2)).mpr
      ⟨(construction_colorable r m).of_hom S.hom, hnot⟩
  · intro T hT
    let U : S.coe.Subgraph := T.comap iso.symm.toHom
    have hU : U ≠ ⊤ := by
      intro heq
      apply hT
      apply top_le_iff.mp
      have hle : (⊤ : S.coe.Subgraph).map iso.symm.toHom ≤ T :=
        (Subgraph.map_le_iff_le_comap _ _ _).mpr (heq.symm ▸ le_rfl)
      simpa only [Subgraph.map_iso_top] using hle
    let W := S.coeSubgraph U
    have hWS : W ≤ S := Subgraph.coeSubgraph_le U
    have hW : W.coe.Colorable (r + 2) := by
      by_contra h
      have hSW := hS.2 (show W ∈ s from h) hWS
      apply hU
      apply S.coeSubgraph_injective
      simpa only [Subgraph.map_hom_top] using (le_antisymm hWS hSW : W = S)
    let f : T.coe →g W.coe := {
      toFun v := ⟨(e v.val).val, ⟨e v.val, by
        change e.symm (e v.val) ∈ T.verts
        simpa only [Equiv.symm_apply_apply] using v.prop, rfl⟩⟩
      map_rel' := fun {v w} h ↦ ⟨e v.val, e w.val,
        ⟨Iso.map_adj_iff iso |>.mpr (T.adj_sub h), by
          change T.Adj (e.symm (e v.val)) (e.symm (e w.val))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact h⟩, rfl, rfl⟩ }
    exact lt_of_le_of_lt (hW.of_hom f).chromaticNumber_le
      (by exact_mod_cast Nat.lt_succ_self (r + 2))
  · let j : Fin n ↪ Vertices r m :=
      ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
    let pairs := Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦
      G.Adj p.1 p.2 ∧ partition (j p.1) = partition (j p.2)
    change pairs.card ≤ _
    rw [← Finset.card_map (j.prodMap j)]
    apply le_trans _ (exceptionalPairs_card r m)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have h := (Finset.mem_filter.mp hq).2
    exact exceptionalPairs_mem (S.adj_sub h.1) h.2

/-- **Resolution of Erdős Problem 744.** It is not the case that there is a natural number $K$ such
that for every $k \ge K$ and every natural number $M$, for all sufficiently large $n$, every
$k$-critical simple graph on $\{0, \dots, n-1\}$ needs at least $M$ edge deletions to become
bipartite: every $2$-colouring of its vertices has at least $2M$ ordered pairs of adjacent vertices
of equal colour. Here a simple graph $G$ on $\{0, \dots, n-1\}$ is $k$-critical when its chromatic
number is $k$ and every subgraph of $G$ other than $G$ itself, viewed as a graph on its own vertex
set, has chromatic number less than $k$. That is, the proposition [Erdős Problem 744 (distance of
critical graphs from bipartite)](critical-bipartite-distance-tends-to-inf.md) is false.

Sources:
- T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744.
- V. Rödl and Z. Tuza, On color critical graphs, J. Combin. Theory Ser. B 38 (1985), 204–213.
- A. V. Kostochka and B. M. Reiniger, European J. Combin. 46 (2015), 89–94, https://doi.org/10.1016/j.ejc.2014.12.002.
-/
public theorem criticalBipartiteDistanceTendsToInfinity_refuted :
    ¬ criticalBipartiteDistanceTendsToInfinity := by
  rintro ⟨K, hK⟩
  let B := (2 * (K + 2)) ^ 2 + 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hK (K + 3) (by omega) (B + 1))
  obtain ⟨n, G, hn, hG, c, hc⟩ := unbounded_critical K N
  have hbound := hN n (by omega) G hG c
  change monochromaticPairs G c ≤ B at hc
  omega

end MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted
