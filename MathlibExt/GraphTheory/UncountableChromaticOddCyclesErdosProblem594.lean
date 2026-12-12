/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The private helpers and theorem proof are adapted from
`src/latest/ErdosProblems/Erdos594.lean` in https://github.com/plby/lean-proofs,
revision 1268917deaaaa0d674f651287027baa26cea9920.
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Licensed under Apache 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI Codex.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Logic.Encodable.Pi
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Odd cycles in graphs of uncountable chromatic number (Erdős Problem 594)

A graph without a proper coloring by natural numbers contains cycles of every sufficiently
large odd length. The proof decomposes a distance layer into finitely many even-detour graphs.
Cardinal induction gives complete bipartite subgraphs in every graph without a countable
coloring; their even cycles yield the required odd cycles by replacing an edge with its detour.

## Main results

- `MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594Wanted.uncountableChromaticOddCycles` states [Erdős Problem 594](https://www.erdosproblems.com/594).
- `MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594Wanted.uncountableChromaticOddCycles_holds` proves [Erdős Problem 594](https://www.erdosproblems.com/594).

## References

- T. F. Bloom, Erdős Problems, Problem #594, https://www.erdosproblems.com/594.
- P. Erdős, A. Hajnal and S. Shelah, On some general properties of chromatic numbers,
  Topics in topology (Proc. Colloq., Keszthely, 1972) (1974), 243–255.

UnsolvedMath record UM-30006945 (`EP-594`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Chromatic number at least `ℵ₁` means that there is no proper colouring with countably many colours,
`IsEmpty (G.Coloring ℕ)`; an odd cycle of length `2k + 1` is a closed walk with `Walk.IsCycle`.
Vertex types are in `Type`. Compared with the formal-conjectures statement `ErdosProblems/594.lean`
(equivalent; no code imported).
-/

namespace MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594Wanted

@[expose] public section

/-- Erdős Problem 594 (Erdős and Hajnal): every graph with chromatic number at least `ℵ₁` (no
proper colouring with countably many colours) contains cycles of all sufficiently large odd
lengths. -/
def uncountableChromaticOddCycles : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) →
    ∃ N : ℕ, ∀ k ≥ N, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1

end

universe u

open Function Set SimpleGraph
open scoped Ordinal

private theorem nonempty_coloring_of_components {V : Type u} (G : SimpleGraph V)
    (h : ∀ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph.Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  exact ⟨G.homOfConnectedComponents (fun c ↦ Classical.choice (h c))⟩

private theorem exists_uncountably_chromatic_component {V : Type u} {G : SimpleGraph V}
    (hG : IsEmpty (G.Coloring ℕ)) :
    ∃ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph.Coloring ℕ) := by
  classical
  rw [← not_nonempty_iff] at hG
  simp_rw [← not_nonempty_iff]
  by_contra! h
  exact hG (nonempty_coloring_of_components G h)

private theorem nonempty_coloring_of_le_iSup {V : Type u} {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hH : ∀ i, Nonempty ((H i).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : Fin n) → (H i).Coloring ℕ := fun i ↦ Classical.choice (hH i)
  let color : V → ℕ := fun v ↦ Encodable.encode (fun i ↦ C i v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hfun : (fun i ↦ C i v) = fun i ↦ C i w :=
    Encodable.encode_injective heq
  have hi : ∃ i, (H i).Adj v w := by
    simpa only [iSup_adj] using hle hvw
  obtain ⟨i, hi⟩ := hi
  exact (C i).valid hi (congrFun hfun i)

private theorem exists_uncountably_chromatic_of_le_iSup {V : Type u} {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hG : IsEmpty (G.Coloring ℕ)) :
    ∃ i, IsEmpty ((H i).Coloring ℕ) := by
  classical
  rw [← not_nonempty_iff] at hG
  simp_rw [← not_nonempty_iff]
  by_contra! h
  exact hG (nonempty_coloring_of_le_iSup H hle h)

private noncomputable def layer {V : Type u} (G : SimpleGraph V) (root : V) (i : ℕ) : Set V :=
  {v | G.dist root v = i}

private theorem nonempty_coloring_of_layers {V : Type u}
    {G : SimpleGraph V} (root : V)
    (h : ∀ i : ℕ, Nonempty ((G.induce (layer G root i)).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : ℕ) → (G.induce (layer G root i)).Coloring ℕ :=
    fun i ↦ Classical.choice (h i)
  let D : ℕ → V → ℕ := fun i v ↦
    if hv : v ∈ layer G root i then C i ⟨v, hv⟩ else 0
  let color : V → ℕ := fun v ↦
    Nat.pairEquiv (G.dist root v, D (G.dist root v) v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hp := Nat.pairEquiv.injective heq
  have hdist : G.dist root v = G.dist root w := congrArg Prod.fst hp
  have hcolor : D (G.dist root v) v = D (G.dist root w) w := congrArg Prod.snd hp
  have hv : v ∈ layer G root (G.dist root w) := hdist
  have hw : w ∈ layer G root (G.dist root w) := rfl
  have hadj : (G.induce (layer G root (G.dist root w))).Adj
      ⟨v, hv⟩ ⟨w, hw⟩ := hvw
  exact (C (G.dist root w)).valid hadj (by simpa [D, layer, hdist, hv, hw] using hcolor)

private theorem exists_uncountably_chromatic_layer {V : Type u} {G : SimpleGraph V}
    (hG : IsEmpty (G.Coloring ℕ)) (root : V) :
    ∃ i : ℕ, IsEmpty ((G.induce (layer G root i)).Coloring ℕ) := by
  classical
  rw [← not_nonempty_iff] at hG
  simp_rw [← not_nonempty_iff]
  by_contra! h
  exact hG (nonempty_coloring_of_layers root h)

open scoped Classical in
private theorem length_takeUntil_lt_of_mem_dropUntil {V : Type u} {G : SimpleGraph V} {a b w x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hw : w ∈ p.support)
    (hx : x ∈ (p.dropUntil w hw).support) (xw : x ≠ w) :
    (p.takeUntil w hw).length <
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length := by
  classical
  let pw := p.takeUntil w hw
  let pr := p.dropUntil w hw
  obtain ⟨n, hxn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  change n ≤ pr.length at hnle
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    subst n
    exact xw (by simpa [pr] using hxn.symm)
  have hlen : pw.length + pr.length = p.length := by
    simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  have hposle : pw.length + n ≤ p.length := by omega
  have hget : p.getVert (pw.length + n) = x := by
    conv_lhs => rw [← p.take_spec hw]
    rw [Walk.getVert_append]
    simpa [pw, pr, hnpos.ne'] using hxn
  have hend : p.getVert
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length = x :=
    p.getVert_length_takeUntil _
  have heq : pw.length + n =
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length :=
    hp.getVert_injOn hposle (p.length_takeUntil_le_length _) (hget.trans hend.symm)
  change pw.length < (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length
  omega

private theorem exists_even_detour {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    {root u v : V} {i : ℕ} (hu : G.dist root u = i) (hv : G.dist root v = i)
    (huv : u ≠ v) :
    ∃ m < i, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = 2 * (m + 1) ∧
        ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist root u
  obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist root v
  let common : Finset V := p.support.toFinset ∩ r.support.toFinset
  have hcommon : common.Nonempty := by
    refine ⟨root, ?_⟩
    simp [common, p.start_mem_support, r.start_mem_support]
  obtain ⟨w, hw_common, hw_max⟩ :=
    common.exists_max_image (G.dist root) hcommon
  have hwp : w ∈ p.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).1
  have hwr : w ∈ r.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).2
  have hp_take : (p.takeUntil w hwp).length = G.dist root w :=
    length_eq_dist_of_subwalk hp_len (p.isSubwalk_takeUntil hwp)
  have hr_take : (r.takeUntil w hwr).length = G.dist root w :=
    length_eq_dist_of_subwalk hr_len (r.isSubwalk_takeUntil hwr)
  have hdist_le : G.dist root w ≤ i := by
    have := p.length_takeUntil_le_length hwp
    omega
  have hdist_lt : G.dist root w < i := by
    refine lt_of_le_of_ne hdist_le ?_
    intro heq
    have hwu : w = u := by
      rw [← p.getVert_length_takeUntil hwp, hp_take, heq, ← hu, ← hp_len,
        p.getVert_length]
    have hwv : w = v := by
      rw [← r.getVert_length_takeUntil hwr, hr_take, heq, ← hv, ← hr_len,
        r.getVert_length]
    exact huv (hwu.symm.trans hwv)
  let pu : G.Walk u w := (p.dropUntil w hwp).reverse
  let rv : G.Walk w v := r.dropUntil w hwr
  have hpu_path : pu.IsPath := (hp_path.dropUntil hwp).reverse
  have hrv_path : rv.IsPath := hr_path.dropUntil hwr
  have hdisj : pu.support.Disjoint rv.support.tail := by
    intro x hxpu hxrv
    have hxpd : x ∈ (p.dropUntil w hwp).support := by
      simpa [pu, Walk.support_reverse] using hxpu
    have hxrd : x ∈ (r.dropUntil w hwr).support := List.mem_of_mem_tail hxrv
    have hwnot : w ∉ rv.support.tail := by
      have hn := hrv_path.support_nodup
      rw [← rv.cons_tail_support] at hn
      exact hn.notMem
    have hxw : x ≠ w := fun h ↦ by subst x; exact hwnot hxrv
    have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
    have hxr : x ∈ r.support := r.support_dropUntil_subset_support hwr hxrd
    have hxcommon : x ∈ common := by simpa [common] using And.intro hxp hxr
    have hle := hw_max x hxcommon
    have hlt := length_takeUntil_lt_of_mem_dropUntil p hp_path hwp hxpd hxw
    have hxp_take := length_eq_dist_of_subwalk hp_len (p.isSubwalk_takeUntil hxp)
    omega
  let q : G.Walk u v := pu.append rv
  have hq_path : q.IsPath := by
    change (pu.append rv).IsPath
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨hpu_path.support_nodup, hrv_path.support_nodup.tail, hdisj⟩
  have hp_drop : (p.dropUntil w hwp).length = i - G.dist root w := by
    have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hwp)
    omega
  have hr_drop : (r.dropUntil w hwr).length = i - G.dist root w := by
    have hsplit : (r.takeUntil w hwr).length + (r.dropUntil w hwr).length = r.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (r.take_spec hwr)
    omega
  let m := i - G.dist root w - 1
  have hm : m < i := by omega
  refine ⟨m, hm, q, hq_path, ?_, ?_⟩
  · simp only [q, Walk.length_append, pu, rv, Walk.length_reverse]
    omega
  · intro x hxq hxu hxv
    change x ∈ (pu.append rv).support at hxq
    rw [Walk.mem_support_append_iff] at hxq
    rcases hxq with hxpu | hxrv
    · have hxpd : x ∈ (p.dropUntil w hwp).support := by
        simpa [pu, Walk.support_reverse] using hxpu
      have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
      have htake := length_eq_dist_of_subwalk hp_len (p.isSubwalk_takeUntil hxp)
      have hlt := p.length_takeUntil_lt_length hxp hxu
      omega
    · have hxr : x ∈ r.support :=
        r.support_dropUntil_subset_support hwr hxrv
      have htake := length_eq_dist_of_subwalk hr_len (r.isSubwalk_takeUntil hxr)
      have hlt := r.length_takeUntil_lt_length hxr hxv
      omega

private noncomputable def HasEvenDetour {V : Type u}
    (G : SimpleGraph V) (root : V) (i m : ℕ) (u v : V) : Prop :=
  ∃ q : G.Walk u v,
    q.IsPath ∧ q.length = 2 * (m + 1) ∧
      ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i

private noncomputable def detourGraph {V : Type u} (G : SimpleGraph V) (root : V) (i m : ℕ) :
    SimpleGraph (layer G root i) where
  Adj u v := G.Adj u.1 v.1 ∧ HasEvenDetour G root i m u.1 v.1
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨huv, q, hq, hlen, hinterior⟩
    refine ⟨huv.symm, q.reverse, hq.reverse, by simpa, ?_⟩
    intro x hx hxv hxu
    exact hinterior x (by simpa [Walk.support_reverse] using hx) hxu hxv⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v.1 h.1⟩

private theorem induce_layer_le_iSup_detourGraph {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected)
    (root : V) (i : ℕ) :
    G.induce (layer G root i) ≤ ⨆ m : Fin i, detourGraph G root i m := by
  classical
  intro u v huv
  have huv_val : (u : V) ≠ (v : V) := fun h ↦ huv.ne (Subtype.ext h)
  obtain ⟨m, hm, q, hq, hlen, hinterior⟩ :=
    exists_even_detour hconn u.property v.property huv_val
  rw [iSup_adj]
  refine ⟨⟨m, hm⟩, ?_⟩
  change G.Adj u.1 v.1 ∧ HasEvenDetour G root i m u.1 v.1
  exact ⟨huv, q, hq, hlen, hinterior⟩

private theorem exists_uncountably_chromatic_detourGraph {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (root : V) (i : ℕ)
    (hi : IsEmpty ((G.induce (layer G root i)).Coloring ℕ)) :
    ∃ m : Fin i, IsEmpty ((detourGraph G root i m).Coloring ℕ) :=
  exists_uncountably_chromatic_of_le_iSup
    (fun m : Fin i ↦ detourGraph G root i m)
    (induce_layer_le_iSup_detourGraph hconn root i) hi

private noncomputable def detourGraphHom {V : Type u} (G : SimpleGraph V) (root : V) (i m : ℕ) :
    detourGraph G root i m →g G where
  toFun v := v.1
  map_rel' h := h.1

private theorem exists_odd_cycle_of_detour_cycle {V : Type u}
    {G : SimpleGraph V} {root : V} {i m j : ℕ}
    {z : layer G root i} (c : (detourGraph G root i m).Walk z z)
    (hc : c.IsCycle) (hlen : c.length = 2 * j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * (m + j) + 1 := by
  classical
  cases c with
  | nil => simp [Walk.isCycle_def] at hc
  | cons hadj p =>
      have hp : p.IsPath := (Walk.cons_isCycle_iff p hadj).mp hc |>.1
      have hp_len : p.length + 1 = 2 * j := by
        rw [← Walk.length_cons hadj p]
        exact hlen
      rcases hadj with ⟨hadjG, q, hq, hq_len, hq_interior⟩
      let f := detourGraphHom G root i m
      let pG := p.map f
      have hpG : pG.IsPath := hp.map Subtype.val_injective
      have hdisj : q.support.tail.Disjoint pG.support.tail := by
        rw [List.disjoint_left]
        intro x hxq hxp
        have hxq' : x ∈ q.support := List.mem_of_mem_tail hxq
        have hxu : x ≠ (z : V) := by
          have hn : ((z : V) :: q.support.tail).Nodup := by
            simpa only [q.cons_tail_support] using hq.support_nodup
          exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hxq)
        have hlt := hq_interior x hxq' hxu (by
          intro hx
          subst x
          have hn := hpG.support_nodup
          rw [← pG.cons_tail_support] at hn
          exact (List.nodup_cons.mp hn).1 hxp)
        rw [Walk.support_map] at hxp
        obtain ⟨y, hyp, hyx⟩ := List.mem_map.mp (List.mem_of_mem_tail hxp)
        have hy_layer : G.dist root (y : V) = i := y.property
        simp only [f, detourGraphHom] at hyx
        subst x
        change G.dist root (y : V) < i at hlt
        omega
      refine ⟨z, q.append pG, ?_, ?_⟩
      · exact hq.isCycle_append hpG hdisj (Or.inl (by omega))
      · have hlength : q.length + p.length = 2 * (m + j) + 1 := by omega
        calc
          (q.append pG).length = q.length + pG.length := Walk.length_append q pG
          _ = 2 * (m + j) + 1 := by simpa [pG] using hlength

private noncomputable def commonNeighbors {V : Type u}
    (G : SimpleGraph V) {n : ℕ} (f : Fin n ↪ V) : Set V :=
  {v | ∀ a, G.Adj (f a) v}

private theorem commonNeighbors_finite_of_no_completeBipartite {V : Type u}
    {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G) (f : Fin n ↪ V) :
    (commonNeighbors G f).Finite := by
  classical
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (commonNeighbors G f) := not_finite_iff_infinite.mp hinf
  let g₀ : Fin n ↪ commonNeighbors G f :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (commonNeighbors G f))
  let g : Fin n ↪ V := g₀.trans (Function.Embedding.subtype _)
  apply hfree
  refine ⟨Copy.completeBipartiteGraph (Finset.univ.map f) (Finset.univ.map g)
    (by simp) (by simp) ?_⟩
  intro a ha b hb
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hb
  exact (g₀ b).property a

private noncomputable def commonStep {V : Type u} (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  A ∪ ⋃ f : Fin n ↪ A, commonNeighbors G (f.trans (Function.Embedding.subtype _))

private theorem subset_commonStep {V : Type u} (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ commonStep G n A :=
  subset_union_left

private theorem commonStep_mono {V : Type u}
    (G : SimpleGraph V) (n : ℕ) : Monotone (commonStep G n) := by
  classical
  intro A B hAB x hx
  rcases hx with hx | hx
  · exact Or.inl (hAB hx)
  · right
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨f, hxf⟩ := hx
    let e : A ↪ B := Set.embeddingOfSubset A B hAB
    refine ⟨f.trans e, ?_⟩
    exact hxf

private theorem mk_commonStep_le {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G) (A : Set V) :
    Cardinal.mk (commonStep G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  classical
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  have hindex : Cardinal.mk (Fin n ↪ A) ≤ K := by
    calc
      Cardinal.mk (Fin n ↪ A) ≤ Cardinal.mk (Fin n → A) :=
        Cardinal.mk_embedding_le_arrow _ _
      _ = Cardinal.mk A ^ (n : Cardinal) := by simp
      _ ≤ K := Cardinal.power_nat_le_max
  have hfiber : ∀ f : Fin n ↪ A,
      Cardinal.mk (commonNeighbors G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    intro f
    exact (Cardinal.lt_aleph0_iff_set_finite.mpr
      (commonNeighbors_finite_of_no_completeBipartite hfree _)).le.trans hK
  have hunion : Cardinal.mk (⋃ f : Fin n ↪ A,
      commonNeighbors G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hindex (ciSup_le' hfiber)).trans ?_
    exact (Cardinal.mul_eq_self hK).le
  unfold commonStep
  refine (Cardinal.mk_union_le _ _).trans ?_
  exact (add_le_add (le_max_left _ _) hunion).trans (Cardinal.add_eq_self hK).le

private noncomputable def commonClosure {V : Type u}
    (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  ⋃ k : ℕ, (commonStep G n)^[k] A

private theorem subset_commonClosure {V : Type u} (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ commonClosure G n A := by
  classical
  intro x hx
  rw [commonClosure, mem_iUnion]
  exact ⟨0, hx⟩

private theorem commonStep_iterates_mono {V : Type u} (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    Monotone (fun k ↦ (commonStep G n)^[k] A) :=
  (commonStep_mono G n).monotone_iterate_of_le_map (subset_commonStep G n A)

private theorem mk_commonStep_iterate_le {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G) (A : Set V) (k : ℕ) :
    Cardinal.mk ((commonStep G n)^[k] A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  classical
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (mk_commonStep_le hfree _).trans (max_le ih hK)

private theorem mk_commonClosure_le {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G) (A : Set V) :
    Cardinal.mk (commonClosure G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  classical
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  unfold commonClosure
  have hUnion := Cardinal.mk_iUnion_le_lift
    (fun k : ℕ ↦ (commonStep G n)^[k] A)
  rw [Cardinal.lift_id'.{0, u}] at hUnion
  simp only [Cardinal.lift_id'.{0, u}] at hUnion
  have hNat : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ K := by simpa using hK
  have hiter : (⨆ k : ℕ, Cardinal.mk ((commonStep G n)^[k] A)) ≤ K :=
    ciSup_le' (mk_commonStep_iterate_le hfree A)
  exact hUnion.trans (Cardinal.mul_le_of_le hK hNat hiter)

private theorem commonNeighbors_subset_commonClosure {V : Type u}
    {G : SimpleGraph V} {n : ℕ} (A : Set V)
    (f : Fin n ↪ commonClosure G n A) :
    commonNeighbors G (f.trans (Function.Embedding.subtype _)) ⊆
      commonClosure G n A := by
  classical
  have hfstage : ∀ a : Fin n, ∃ k : ℕ, (f a : V) ∈ (commonStep G n)^[k] A := by
    intro a
    simpa only [commonClosure, mem_iUnion] using (f a).property
  choose k hk using hfstage
  let K : ℕ := Finset.univ.sup k
  have hkK (a : Fin n) : k a ≤ K := by
    exact Finset.le_sup (f := k) (Finset.mem_univ a)
  let fK : Fin n ↪ ((commonStep G n)^[K] A) :=
    { toFun := fun a ↦
        ⟨f a, (commonStep_iterates_mono G n A (hkK a)) (hk a)⟩
      inj' := by
        intro a b hab
        apply f.injective
        have hv : (f a : V) = (f b : V) :=
          congrArg (fun z : ((commonStep G n)^[K] A) ↦ (z : V)) hab
        exact Subtype.ext hv }
  intro x hx
  have hxK : x ∈ commonNeighbors G
      (fK.trans (Function.Embedding.subtype _)) := by
    intro a
    exact hx a
  have hxstep : x ∈ commonStep G n ((commonStep G n)^[K] A) := by
    right
    rw [mem_iUnion]
    exact ⟨fK, hxK⟩
  rw [commonClosure, mem_iUnion]
  refine ⟨K + 1, ?_⟩
  simpa only [Function.iterate_succ_apply'] using hxstep

private theorem commonClosure_mono {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    Monotone (commonClosure G n) := by
  classical
  intro A B hAB x hx
  rw [commonClosure, mem_iUnion] at hx ⊢
  obtain ⟨k, hx⟩ := hx
  exact ⟨k, ((commonStep_mono G n).iterate k hAB) hx⟩

private theorem mem_commonClosure_Iio_exists_Iic {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    {n : ℕ} (hn : 0 < n) {a x : V}
    (hx : x ∈ commonClosure G n (Iio a)) :
    ∃ b < a, x ∈ commonClosure G n (Iic b) := by
  classical
  rw [commonClosure, mem_iUnion] at hx
  obtain ⟨k, hx⟩ := hx
  induction k generalizing x with
  | zero =>
      refine ⟨x, hx, subset_commonClosure G n (Iic x) ?_⟩
      exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at hx
      rcases hx with hx | hx
      · exact ih hx
      · simp only [mem_iUnion] at hx
        obtain ⟨f, hxf⟩ := hx
        have hgen : ∀ j : Fin n, ∃ b < a,
            (f j : V) ∈ commonClosure G n (Iic b) := by
          intro j
          exact ih (f j).property
        choose b hb_lt hb_mem using hgen
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
        let bmax : V := Finset.univ.sup' huniv b
        have hb_le (j : Fin n) : b j ≤ bmax := by
          exact Finset.le_sup' b (Finset.mem_univ j)
        have hbmax_lt : bmax < a := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          exact hb_lt j
        let fmax : Fin n ↪ commonClosure G n (Iic bmax) :=
          { toFun := fun j ↦
              ⟨f j, (commonClosure_mono G n
                (show Iic (b j) ⊆ Iic bmax by
                  intro y hy
                  exact hy.trans (hb_le j))) (hb_mem j)⟩
            inj' := by
              intro j₁ j₂ hj
              apply f.injective
              have hv : (f j₁ : V) = (f j₂ : V) :=
                congrArg (fun z : commonClosure G n (Iic bmax) ↦ (z : V)) hj
              exact Subtype.ext hv }
        refine ⟨bmax, hbmax_lt, ?_⟩
        apply commonNeighbors_subset_commonClosure (G := G) (A := Iic bmax) fmax
        intro j
        exact hxf j

open scoped Classical in
private noncomputable def closureRank {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : V :=
  wellFounded_lt.min {a | v ∈ commonClosure G n (Iic a)}
    ⟨v, subset_commonClosure G n (Iic v) le_rfl⟩

private theorem closureRank_mem {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) :
    v ∈ commonClosure G n (Iic (closureRank G n v)) :=
  by
    unfold closureRank
    exact wellFounded_lt.min_mem {a | v ∈ commonClosure G n (Iic a)}
      ⟨v, subset_commonClosure G n (Iic v) le_rfl⟩

private theorem closureRank_le_of_mem {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) {v a : V}
    (h : v ∈ commonClosure G n (Iic a)) :
    closureRank G n v ≤ a := by
  classical
  apply le_of_not_gt
  intro ha
  unfold closureRank at ha
  exact wellFounded_lt.not_lt_min {b | v ∈ commonClosure G n (Iic b)} h ha

private theorem closureRank_not_mem_strict {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    v ∉ commonClosure G n (Iio (closureRank G n v)) := by
  classical
  intro hv
  obtain ⟨b, hb, hvb⟩ := mem_commonClosure_Iio_exists_Iic hn hv
  exact (not_lt_of_ge (closureRank_le_of_mem G n hvb)) hb

private noncomputable def rankFiber {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) : Set V :=
  {v | closureRank G n v = a}

private theorem rankFiber_subset_closedInitial {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) :
    rankFiber G n a ⊆ commonClosure G n (Iic a) := by
  classical
  intro v hv
  change closureRank G n v = a at hv
  rw [← hv]
  exact closureRank_mem G n v

private theorem mk_rankFiber_lt {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G)
    (huncountable : Cardinal.aleph0 < Cardinal.mk V)
    (hord : (Cardinal.mk V).ord = typeLT V) (a : V) :
    Cardinal.mk (rankFiber G n a) < Cardinal.mk V := by
  classical
  have hIic : Cardinal.mk (Iic a) < Cardinal.mk V :=
    Cardinal.mk_Iic_lt a hord huncountable.le
  have hmax : max (Cardinal.mk (Iic a)) Cardinal.aleph0 < Cardinal.mk V :=
    max_lt hIic huncountable
  exact (Cardinal.mk_subtype_mono (rankFiber_subset_closedInitial G n a)).trans_lt
    ((mk_commonClosure_le hfree (Iic a)).trans_lt hmax)

private noncomputable def earlierCrossNeighbors {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : Set V :=
  {w | closureRank G n w < closureRank G n v ∧ G.Adj w v}

private theorem earlierCrossNeighbors_finite {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    (earlierCrossNeighbors G n v).Finite := by
  classical
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (earlierCrossNeighbors G n v) := not_finite_iff_infinite.mp hinf
  let f : Fin n ↪ earlierCrossNeighbors G n v :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (earlierCrossNeighbors G n v))
  let fcl : Fin n ↪ commonClosure G n (Iio (closureRank G n v)) :=
    { toFun := fun j ↦
        ⟨f j, commonClosure_mono G n
          (show Iic (closureRank G n (f j : V)) ⊆ Iio (closureRank G n v) by
            intro x hx
            exact lt_of_le_of_lt hx (f j).property.1)
          (closureRank_mem G n (f j : V))⟩
      inj' := by
        intro j₁ j₂ hj
        apply f.injective
        have hv : (f j₁ : V) = (f j₂ : V) :=
          congrArg
            (fun z : commonClosure G n (Iio (closureRank G n v)) ↦ (z : V)) hj
        exact Subtype.ext hv }
  have hvcommon : v ∈ commonNeighbors G
      (fcl.trans (Function.Embedding.subtype _)) := by
    intro j
    exact (f j).property.2
  exact closureRank_not_mem_strict hn v
    (commonNeighbors_subset_commonClosure (G := G)
      (A := Iio (closureRank G n v)) fcl hvcommon)

open scoped Classical in
private noncomputable def finitePredecessorColorStep {V : Type u} {r : V → V → Prop}
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    (v : V) (rec : ∀ w, r w v → ℕ) : ℕ :=
  letI : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  letI : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  (Finset.univ.sup fun w : {w // r w v ∧ G.Adj w v} ↦ rec w.1 w.2.1) + 1

open scoped Classical in
private noncomputable def finitePredecessorColor {V : Type u}
    {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite) : V → ℕ :=
  hr.fix (finitePredecessorColorStep G hfin)

private theorem finitePredecessorColor_ne {V : Type u} {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    {u v : V} (huv : r u v) (hadj : G.Adj u v) :
    finitePredecessorColor hr G hfin u ≠ finitePredecessorColor hr G hfin v := by
  classical
  unfold finitePredecessorColor
  apply ne_of_lt
  conv_rhs => rw [WellFounded.fix_eq]
  unfold finitePredecessorColorStep
  let _ : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  let _ : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  exact Nat.lt_succ_of_le <| Finset.le_sup
    (f := fun w : {w // r w v ∧ G.Adj w v} ↦
      hr.fix (finitePredecessorColorStep G hfin) w.1)
    (show (⟨u, huv, hadj⟩ : {w // r w v ∧ G.Adj w v}) ∈ Finset.univ by simp)

private noncomputable def closureRankLT {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (u v : V) : Prop :=
  closureRank G n u < closureRank G n v

private theorem closureRankLT_wf {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) : WellFounded (closureRankLT G n) :=
  InvImage.wf (closureRank G n) wellFounded_lt

open scoped Classical in
private noncomputable def crossFiberColor {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) : V → ℕ :=
  finitePredecessorColor (closureRankLT_wf G n) G
    (earlierCrossNeighbors_finite (G := G) hn)

private theorem crossFiberColor_ne {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) {u v : V}
    (hrank : closureRank G n u < closureRank G n v) (hadj : G.Adj u v) :
    crossFiberColor G n hn u ≠ crossFiberColor G n hn v :=
  finitePredecessorColor_ne (closureRankLT_wf G n) G
    (earlierCrossNeighbors_finite (G := G) hn) hrank hadj

private theorem no_completeBipartite_induce {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G) (S : Set V) :
    ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G.induce S := by
  intro h
  exact hfree (h.trans ⟨Copy.induce G S⟩)

private theorem nonempty_coloring_of_no_completeBipartite {n : ℕ} (hn : 0 < n) :
    ∀ {V : Type u} (G : SimpleGraph V),
      ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G → Nonempty (G.Coloring ℕ) := by
  classical
  intro V
  let P : Cardinal.{u} → Prop := fun c ↦
    ∀ (W : Type u), Cardinal.mk W = c → ∀ (G : SimpleGraph W),
      ¬ completeBipartiteGraph (Fin n) (Fin n) ⊑ G → Nonempty (G.Coloring ℕ)
  have hP : ∀ c : Cardinal.{u}, P c := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
        intro W hW G hfree
        by_cases hcount : Cardinal.mk W ≤ Cardinal.aleph0
        · have he : Nonempty (W ↪ ℕ) := Cardinal.lift_mk_le'.mp (by simpa using hcount)
          exact ⟨G.recolorOfEmbedding (Classical.choice he) G.selfColoring⟩
        · have huncountable : Cardinal.aleph0 < Cardinal.mk W := lt_of_not_ge hcount
          obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq W
          let _ : IsWellOrder W r := hr
          let _ : LinearOrder W := IsWellOrder.linearOrder r
          let _ : WellFoundedLT W := ⟨hr.wf.apply⟩
          have hord' : (Cardinal.mk W).ord = typeLT W := hord
          have hfiberColor (a : W) :
              Nonempty ((G.induce (rankFiber G n a)).Coloring ℕ) := by
            have hsmall := mk_rankFiber_lt hfree huncountable hord' a
            have hi := ih (Cardinal.mk (rankFiber G n a)) (hsmall.trans_eq hW)
            exact hi (rankFiber G n a) rfl (G.induce (rankFiber G n a))
              (no_completeBipartite_induce hfree _)
          let C : (a : W) → (G.induce (rankFiber G n a)).Coloring ℕ :=
            fun a ↦ Classical.choice (hfiberColor a)
          let D : W → W → ℕ := fun a v ↦
            if hv : v ∈ rankFiber G n a then C a ⟨v, hv⟩ else 0
          let color : W → ℕ := fun v ↦ Nat.pairEquiv
            (D (closureRank G n v) v, crossFiberColor G n hn v)
          refine ⟨SimpleGraph.Coloring.mk color ?_⟩
          intro v w hvw heq
          have hp := Nat.pairEquiv.injective heq
          by_cases hrank : closureRank G n v = closureRank G n w
          · have hv : v ∈ rankFiber G n (closureRank G n v) := rfl
            have hw : w ∈ rankFiber G n (closureRank G n v) := by
              exact hrank.symm
            have hlocal := (C (closureRank G n v)).valid
              (show (G.induce (rankFiber G n (closureRank G n v))).Adj
                ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            apply hlocal
            have hfst := congrArg Prod.fst hp
            change D (closureRank G n v) v = D (closureRank G n w) w at hfst
            have hDeq : D (closureRank G n v) v = D (closureRank G n v) w := by
              calc
                D (closureRank G n v) v = D (closureRank G n w) w := hfst
                _ = D (closureRank G n v) w :=
                  congrArg (fun a ↦ D a w) hrank.symm
            simpa only [D, dite_eq_left hv, dite_eq_left hw] using hDeq
          · have hcross : crossFiberColor G n hn v = crossFiberColor G n hn w :=
              congrArg Prod.snd hp
            rcases lt_or_gt_of_ne hrank with hlt | hgt
            · exact (crossFiberColor_ne G n hn hlt hvw) hcross
            · exact (crossFiberColor_ne G n hn hgt hvw.symm) hcross.symm
  exact hP (Cardinal.mk V) V rfl

private theorem exists_even_cycle_of_completeBipartite {V : Type u} {G : SimpleGraph V} {j : ℕ}
    (hj : 2 ≤ j) (hK : completeBipartiteGraph (Fin j) (Fin j) ⊑ G) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  classical
  obtain ⟨K⟩ := hK
  let l : Fin j ↪ V := Function.Embedding.inl.trans K.toEmbedding
  let r : Fin j ↪ V := Function.Embedding.inr.trans K.toEmbedding
  have hlr (a b : Fin j) : G.Adj (l a) (r b) :=
    K.toHom.map_adj (by simp)
  have heven : Even (j * 2) := ⟨j, by omega⟩
  let idx : Fin (j * 2) → Fin j := fun x ↦ ⟨x.val / 2, by omega⟩
  let leftColor : Fin (j * 2) → Prop := fun x ↦ x.val % 2 = 0
  let f : Fin (j * 2) ↪ V :=
    ⟨fun x ↦ if leftColor x then l (idx x) else r (idx x), by
      intro x y hxy
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · have hidx : idx x = idx y := l.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 0 := hx
        have hmody : y.val % 2 = 0 := hy
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega
      · have hcross : G.Adj (l (idx x)) (r (idx y)) := hlr _ _
        have heq : l (idx x) = r (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq).elim
      · have hcross : G.Adj (l (idx y)) (r (idx x)) := hlr _ _
        have heq : r (idx x) = l (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq.symm).elim
      · have hidx : idx x = idx y := r.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 1 := by omega
        have hmody : y.val % 2 = 1 := by omega
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega⟩
  let φ : cycleGraph (j * 2) →g G :=
    ⟨f, by
      intro x y hxy
      have hcolor := (cycleGraph.bicoloring_of_even (j * 2) heven).valid hxy
      change decide (leftColor x) ≠ decide (leftColor y) at hcolor
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · exact (hcolor (by simp [hx, hy])).elim
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using hlr (idx x) (idx y)
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using (hlr (idx y) (idx x)).symm
      · exact (hcolor (by simp [hx, hy])).elim⟩
  have hcopy : cycleGraph (j * 2) ⊑ G := ⟨⟨φ, f.injective⟩⟩
  obtain ⟨v, w, hw, hlen⟩ :=
    (cycleGraph_isContained_iff (n := j * 2) (by omega)).mp hcopy
  exact ⟨v, w, hw, by omega⟩

private theorem exists_even_cycle_of_uncountably_chromatic {V : Type u} {G : SimpleGraph V}
    (hG : IsEmpty (G.Coloring ℕ)) {j : ℕ} (hj : 2 ≤ j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  classical
  have hK : completeBipartiteGraph (Fin j) (Fin j) ⊑ G := by
    by_contra hfree
    exact (not_nonempty_iff.mpr hG)
      (nonempty_coloring_of_no_completeBipartite (by omega) G hfree)
  exact exists_even_cycle_of_completeBipartite hj hK

private theorem eventually_odd_cycles_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsEmpty (G.Coloring ℕ)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1 := by
  classical
  let root : V := Classical.choice hconn.nonempty
  obtain ⟨i, hi⟩ := exists_uncountably_chromatic_layer hG root
  obtain ⟨m, hm⟩ := exists_uncountably_chromatic_detourGraph hconn root i hi
  refine ⟨m.val + 2, fun k hk ↦ ?_⟩
  let j := k - m.val
  have hj : 2 ≤ j := by omega
  obtain ⟨z, c, hc, hlen⟩ :=
    exists_even_cycle_of_uncountably_chromatic hm hj
  obtain ⟨v, w, hw, hwlen⟩ :=
    exists_odd_cycle_of_detour_cycle c hc hlen
  refine ⟨v, w, hw, ?_⟩
  omega

/--
Resolved true: Erdős, Hajnal and Shelah proved that every graph with uncountable chromatic number
contains cycles of every sufficiently large odd length (Erdős and Hajnal had proved this for
chromatic number at least `ℵ₂`); erdosproblems.com/594 lists the problem as proved, with a Lean
proof of the formal-conjectures statement. Source: T. F. Bloom, Erdős Problems, Problem #594,
https://www.erdosproblems.com/594 (status PROVED (LEAN)); resolution: P. Erdős, A. Hajnal and S.
Shelah, On some general properties of chromatic numbers, Topics in topology (Proc. Colloq.,
Keszthely, 1972) (1974), 243-255, erdosproblems.com/594: proved by Erdős, Hajnal and Shelah (Erdős
and Hajnal had proved it for chromatic number at least ℵ₂), https://www.erdosproblems.com/594.
-/
public theorem uncountableChromaticOddCycles_holds : uncountableChromaticOddCycles := by
  classical
  intro V G hG
  obtain ⟨c, hc⟩ := exists_uncountably_chromatic_component
    (G := G) hG
  obtain ⟨N, hN⟩ := eventually_odd_cycles_of_connected
    c.connected_toSimpleGraph hc
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨v, w, hw, hlen⟩ := hN k hk
  let f := c.toSimpleGraph_hom
  refine ⟨f v, w.map f, hw.map Subtype.val_injective, ?_⟩
  simpa [f] using hlen

end MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594Wanted
