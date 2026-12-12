/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.Ramsey

/-!
# Graphs without K_{l+1} that are edge-Ramsey for K_l (Erdős Problem 924)

The proposition `cliqueFreeEdgeRamseyGraph` asserts that, for all `k ≥ 2` and `l ≥ 3`, there is
a finite `K_{l+1}`-free graph on `Fin N` such that every `k`-colouring of its edges has a
monochromatic `K_l`.
The proof uses Hales–Jewett to homogenize a bipartite graph, glues copies along that graph
without creating larger cliques, and iterates over pairs of vertex classes. Finite Ramsey
then selects the classes of a monochromatic clique.

The proof follows the partite construction of J. Nešetřil and V. Rödl, Simple proof of the
existence of restricted Ramsey graphs by means of a partite construction, Combinatorica 1
(1981), 199-202.

Sources:
* T. F. Bloom, Erdős Problems, Problem #924, https://www.erdosproblems.com/924.
* J. Folkman, Graphs with monochromatic complete subgraphs in every edge coloring,
  SIAM J. Appl. Math. 18 (1970), 19-24.
* J. Nešetřil and V. Rödl, The Ramsey property for graphs with forbidden complete subgraphs,
  J. Combin. Theory Ser. B 20 (1976), 243-249.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924Wanted

/-!
Finite graphs, on `Fin N`. A `k`-colouring of the edges is a function `Sym2 (Fin N) → Fin k` (its
values off the edge set are irrelevant), and a monochromatic `K_l` is an `l`-clique of `G` all of
whose edges have one colour. formal-conjectures has no statement of this problem.
-/

/-- Erdős Problem 924: for all `k ≥ 2` and `l ≥ 3` there is a finite graph with no `K_{l+1}` such
that every colouring of its edges with `k` colours has a monochromatic `K_l` (colourings are
functions on `Sym2 V`; their values off the edge set are irrelevant). -/
def cliqueFreeEdgeRamseyGraph : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 3 ≤ l → ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.CliqueFree (l + 1) ∧
    ∀ c : Sym2 (Fin N) → Fin k, ∃ s : Finset (Fin N), G.IsNClique l s ∧ ∃ i : Fin k,
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c s(x, y) = i

private theorem bipartite_partite {X Y K : Type} [Finite X] [Finite Y] [Finite K]
    (R : X → Y → Prop) :
    ∃ (I : Type) (_ : Fintype I), ∀ C : ((I → X) × (I → Y)) → K,
      ∃ (f : X → I → X) (g : Y → I → Y), Function.Injective f ∧ Function.Injective g ∧
        (∀ x y, R x y ↔ ∀ j, R (f x j) (g y j)) ∧
        ∃ k, ∀ x y, R x y → C (f x, g y) = k := by
  classical
  let E := {p : X × Y // R p.1 p.2}
  obtain ⟨I, inst, hI⟩ := Combinatorics.Line.exists_mono_in_high_dimension E K
  refine ⟨I, inst, fun C => ?_⟩
  obtain ⟨L, k, hL⟩ := hI fun w => C (fun j => (w j).val.1, fun j => (w j).val.2)
  let f : X → I → X := fun x j => ((L.idxFun j).map fun e => e.val.1).getD x
  let g : Y → I → Y := fun y j => ((L.idxFun j).map fun e => e.val.2).getD y
  obtain ⟨j₀, hj₀⟩ := L.proper
  have hf (x : X) : f x j₀ = x := by simp [f, hj₀]
  have hg (y : Y) : g y j₀ = y := by simp [g, hj₀]
  refine ⟨f, g, fun x y h => ?_, fun x y h => ?_, ?_, k, ?_⟩
  · simpa only [hf] using congr_fun h j₀
  · simpa only [hg] using congr_fun h j₀
  · intro x y
    constructor
    · intro h j
      cases he : L.idxFun j with
      | none => simpa [f, g, he] using h
      | some e => simpa [f, g, he] using e.property
    · intro h
      simpa only [hf, hg] using h j₀
  · intro x y h
    have hfx : f x = fun j => (L ⟨(x, y), h⟩ j).val.1 := by
      funext j
      cases he : L.idxFun j <;> simp [f, Combinatorics.Line.coe_apply, he]
    have hgy : g y = fun j => (L ⟨(x, y), h⟩ j).val.2 := by
      funext j
      cases he : L.idxFun j <;> simp [g, Combinatorics.Line.coe_apply, he]
    rw [hfx, hgy]
    exact hL ⟨(x, y), h⟩

private def pasteRel {X Y Z P Q E : Type}
    (G : SimpleGraph ((X ⊕ Y) ⊕ Z)) (R : P → Q → Prop)
    (f : E → X → P) (g : E → Y → Q) :
    ((P ⊕ Q) ⊕ (E × Z)) → ((P ⊕ Q) ⊕ (E × Z)) → Prop
  | .inl (.inl _), .inl (.inl _) => False
  | .inl (.inr _), .inl (.inr _) => False
  | .inl (.inl p), .inl (.inr q) => R p q
  | .inl (.inr q), .inl (.inl p) => R p q
  | .inl (.inl p), .inr (e, z) => ∃ x, f e x = p ∧ G.Adj (.inl (.inl x)) (.inr z)
  | .inr (e, z), .inl (.inl p) => ∃ x, f e x = p ∧ G.Adj (.inl (.inl x)) (.inr z)
  | .inl (.inr q), .inr (e, z) => ∃ y, g e y = q ∧ G.Adj (.inl (.inr y)) (.inr z)
  | .inr (e, z), .inl (.inr q) => ∃ y, g e y = q ∧ G.Adj (.inl (.inr y)) (.inr z)
  | .inr (e, z), .inr (e', z') => e = e' ∧ G.Adj (.inr z) (.inr z')

private def pasteGraph {X Y Z P Q E : Type}
    (G : SimpleGraph ((X ⊕ Y) ⊕ Z)) (R : P → Q → Prop)
    (f : E → X → P) (g : E → Y → Q) : SimpleGraph ((P ⊕ Q) ⊕ (E × Z)) where
  Adj := pasteRel G R f g
  symm := ⟨by
    intro u v
    rcases u with (p | q) | ⟨e, z⟩ <;> rcases v with (p' | q') | ⟨e', z'⟩ <;>
      simp only [pasteRel, G.adj_comm, eq_comm] <;> exact id⟩
  loopless := ⟨by
    intro u
    rcases u with (p | q) | ⟨e, z⟩ <;> simp [pasteRel]⟩

private def pasteCopy {X Y Z P Q E : Type} (f : E → X → P) (g : E → Y → Q)
    (e : E) : ((X ⊕ Y) ⊕ Z) → ((P ⊕ Q) ⊕ (E × Z))
  | .inl (.inl x) => .inl (.inl (f e x))
  | .inl (.inr y) => .inl (.inr (g e y))
  | .inr z => .inr (e, z)

private theorem pasteCopy_injective {X Y Z P Q E : Type}
    (f : E → X → P) (g : E → Y → Q) (e : E)
    (hf : Function.Injective (f e)) (hg : Function.Injective (g e)) :
    Function.Injective (pasteCopy (Z := Z) f g e) := by
  intro u v huv
  rcases u with (x | y) | z <;> rcases v with (x' | y') | z' <;>
    simp only [pasteCopy, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Prod.mk.injEq, true_and] at huv ⊢
  · exact hf huv
  · exact hg huv
  · exact huv

private theorem pasteCopy_adj {X Y Z P Q E : Type}
    (G : SimpleGraph ((X ⊕ Y) ⊕ Z)) (R : P → Q → Prop)
    (f : E → X → P) (g : E → Y → Q) (e : E)
    (hx : ∀ x x', ¬ G.Adj (.inl (.inl x)) (.inl (.inl x')))
    (hy : ∀ y y', ¬ G.Adj (.inl (.inr y)) (.inl (.inr y')))
    (hf : Function.Injective (f e)) (hg : Function.Injective (g e))
    (he : ∀ x y, R (f e x) (g e y) ↔ G.Adj (.inl (.inl x)) (.inl (.inr y)))
    (u v : (X ⊕ Y) ⊕ Z) :
    (pasteGraph G R f g).Adj (pasteCopy f g e u) (pasteCopy f g e v) ↔ G.Adj u v := by
  rcases u with (x | y) | z <;> rcases v with (x' | y') | z' <;>
    simp only [pasteGraph, pasteCopy, pasteRel]
  · exact (iff_false _).mpr (hx _ _) |>.symm
  · exact he _ _
  · constructor
    · rintro ⟨a, ha, h⟩
      exact hf ha ▸ h
    · exact fun h => ⟨_, rfl, h⟩
  · simpa only [G.adj_comm] using he x' y
  · exact (iff_false _).mpr (hy _ _) |>.symm
  · constructor
    · rintro ⟨a, ha, h⟩
      exact hg ha ▸ h
    · exact fun h => ⟨_, rfl, h⟩
  · constructor
    · rintro ⟨a, ha, h⟩
      simpa only [hf ha, G.adj_comm] using h
    · exact fun h => ⟨_, rfl, G.adj_symm h⟩
  · constructor
    · rintro ⟨a, ha, h⟩
      simpa only [hg ha, G.adj_comm] using h
    · exact fun h => ⟨_, rfl, G.adj_symm h⟩
  · simp

private theorem pasteGraph_outside {X Y Z P Q E : Type}
    (G : SimpleGraph ((X ⊕ Y) ⊕ Z)) (R : P → Q → Prop)
    (f : E → X → P) (g : E → Y → Q) (s : Finset ((P ⊕ Q) ⊕ (E × Z)))
    (hs : (pasteGraph G R f g).IsClique s) (hn : 3 ≤ s.card) :
    ∃ e z, Sum.inr (e, z) ∈ s := by
  classical
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hn
  have h3 : (pasteGraph G R f g).IsNClique 3 t :=
    ⟨hs.subset (by simpa using hts), ht⟩
  obtain ⟨u, v, w, huv, huw, hvw, htw⟩ := SimpleGraph.is3Clique_iff.mp h3
  have hu : u ∈ s := hts (by simp [htw])
  have hv : v ∈ s := hts (by simp [htw])
  have hw : w ∈ s := hts (by simp [htw])
  rcases u with (p | q) | ⟨e, z⟩ <;> rcases v with (p' | q') | ⟨e', z'⟩ <;>
    rcases w with (p'' | q'') | ⟨e'', z''⟩ <;>
    simp only [pasteGraph, pasteRel] at huv huw hvw <;> aesop

private theorem pasteGraph_cliqueFree {X Y Z P Q E : Type}
    (G : SimpleGraph ((X ⊕ Y) ⊕ Z)) (R : P → Q → Prop)
    (f : E → X → P) (g : E → Y → Q)
    (hx : ∀ x x', ¬ G.Adj (.inl (.inl x)) (.inl (.inl x')))
    (hy : ∀ y y', ¬ G.Adj (.inl (.inr y)) (.inl (.inr y')))
    (hf : ∀ e, Function.Injective (f e)) (hg : ∀ e, Function.Injective (g e))
    (he : ∀ e x y, R (f e x) (g e y) ↔ G.Adj (.inl (.inl x)) (.inl (.inr y)))
    (n : ℕ) (hn : 3 ≤ n) (hG : G.CliqueFree n) : (pasteGraph G R f g).CliqueFree n := by
  classical
  intro s hs
  obtain ⟨e, z, hz⟩ := pasteGraph_outside G R f g s hs.isClique (hs.card_eq ▸ hn)
  let c : ((X ⊕ Y) ⊕ Z) ↪ ((P ⊕ Q) ⊕ (E × Z)) :=
    ⟨pasteCopy f g e, pasteCopy_injective f g e (hf e) (hg e)⟩
  have hrange : (s : Set ((P ⊕ Q) ⊕ (E × Z))) ⊆ Set.range c := by
    intro u hu
    rcases u with (p | q) | ⟨e', z'⟩
    · have h := hs.isClique hu hz (by simp)
      obtain ⟨x, hxp, _⟩ := h
      exact ⟨.inl (.inl x), by simpa [c, pasteCopy] using hxp⟩
    · have h := hs.isClique hu hz (by simp)
      obtain ⟨y, hyq, _⟩ := h
      exact ⟨.inl (.inr y), by simpa [c, pasteCopy] using hyq⟩
    · by_cases h : e' = e
      · subst e'
        exact ⟨.inr z', rfl⟩
      · have hadj := hs.isClique hu hz (by simp [h])
        exact (h hadj.1).elim
  let t := s.preimage c c.injective.injOn
  have ht : t.map c = s := by
    rw [Finset.map_eq_image, Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun x hx => hrange hx
  apply hG t
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    have huc : c u ∈ s := by simpa only [Finset.mem_coe, t, Finset.mem_preimage] using hu
    have hvc : c v ∈ s := by simpa only [Finset.mem_coe, t, Finset.mem_preimage] using hv
    exact (pasteCopy_adj G R f g e hx hy (hf e) (hg e) (he e) u v).mp
      (hs.isClique huc hvc (c.injective.ne huv))
  · rw [← Finset.card_map c, ht]
    exact hs.card_eq

private noncomputable def splitVertex {V A : Type} (p : V → A) (a b : A) (hab : a ≠ b) :
    V ≃ (({v : V // p v = a} ⊕ {v : V // p v = b}) ⊕
      {v : V // p v ≠ a ∧ p v ≠ b}) := by
  classical
  refine
    { toFun := fun v => if ha : p v = a then .inl (.inl ⟨v, ha⟩)
        else if hb : p v = b then .inl (.inr ⟨v, hb⟩) else .inr ⟨v, ha, hb⟩
      invFun := fun v => v.elim (fun w => w.elim Subtype.val Subtype.val) Subtype.val
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    dsimp only
    split_ifs <;> rfl
  · rintro ((⟨v, ha⟩ | ⟨v, hb⟩) | ⟨v, ha, hb⟩)
    · simp [ha]
    · simp [hb, hab.symm]
    · simp [ha, hb]

private theorem homogenize_one {A V K : Type} [Finite V] [Finite K]
    (G : SimpleGraph V) (p : V → A) (hp : ∀ v w, G.Adj v w → p v ≠ p w)
    (a b : A) (hab : a ≠ b) (n : ℕ) (hn : 3 ≤ n) (hG : G.CliqueFree n) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (q : W → A),
      H.CliqueFree n ∧ (∀ v w, H.Adj v w → q v ≠ q w) ∧
      ∀ C : Sym2 W → K, ∃ e : G ↪g H, (∀ v, q (e v) = p v) ∧
        ∃ k, ∀ v w, G.Adj v w → p v = a → p w = b → C s(e v, e w) = k := by
  classical
  let X := {v : V // p v = a}
  let Y := {v : V // p v = b}
  let Z := {v : V // p v ≠ a ∧ p v ≠ b}
  let t := splitVertex p a b hab
  let D := G.comap t.symm
  let R : X → Y → Prop := fun x y => G.Adj x.val y.val
  obtain ⟨I, inst, hI⟩ := bipartite_partite (K := K) R
  let : Fintype I := inst
  let P := I → X
  let Q := I → Y
  let B : P → Q → Prop := fun x y => ∀ j, R (x j) (y j)
  let E := {fg : (X → P) × (Y → Q) // Function.Injective fg.1 ∧
    Function.Injective fg.2 ∧ ∀ x y, B (fg.1 x) (fg.2 y) ↔ R x y}
  let f : E → X → P := fun e => e.val.1
  let g : E → Y → Q := fun e => e.val.2
  let H := pasteGraph D B f g
  let q : ((P ⊕ Q) ⊕ (E × Z)) → A := fun w =>
    w.elim (fun u => u.elim (fun _ => a) (fun _ => b)) (fun z => p z.2.val)
  have hX : ∀ x x', ¬ D.Adj (.inl (.inl x)) (.inl (.inl x')) := by
    intro x x' h
    exact hp _ _ h (x.property.trans x'.property.symm)
  have hY : ∀ y y', ¬ D.Adj (.inl (.inr y)) (.inl (.inr y')) := by
    intro y y' h
    exact hp _ _ h (y.property.trans y'.property.symm)
  have hD : D.CliqueFree n := by
    let j : D ↪g G :=
      { toFun := t.symm, inj' := t.symm.injective, map_rel_iff' := by intros; rfl }
    exact hG.comap ⟨j.toCopy⟩
  refine ⟨_, inferInstance, H, q, ?_, ?_, fun C => ?_⟩
  · exact pasteGraph_cliqueFree D B f g hX hY
      (fun e => e.property.1) (fun e => e.property.2.1)
      (fun e x y => e.property.2.2 x y) n hn hD
  · intro u v huv
    rcases u with (x | y) | ⟨e, z⟩ <;> rcases v with (x' | y') | ⟨e', z'⟩ <;>
      simp only [H, pasteGraph, pasteRel] at huv <;>
      simp only [q, Sum.elim_inl, Sum.elim_inr]
    · exact hab
    · exact z'.property.1.symm
    · exact hab.symm
    · exact z'.property.2.symm
    · exact z.property.1
    · exact z.property.2
    · exact hp _ _ huv.2
  · obtain ⟨f₀, g₀, hf₀, hg₀, hfg, k, hk⟩ := hI fun xy =>
      C s(Sum.inl (Sum.inl xy.1), Sum.inl (Sum.inr xy.2))
    let e₀ : E := ⟨(f₀, g₀), hf₀, hg₀, fun x y => (hfg x y).symm⟩
    let j : D ↪g H :=
      { toFun := pasteCopy f g e₀
        inj' := pasteCopy_injective f g e₀ hf₀ hg₀
        map_rel_iff' := by
          intro u v
          exact pasteCopy_adj D B f g e₀ hX hY hf₀ hg₀ e₀.property.2.2 u v }
    let e : G ↪g H :=
      { toFun := j ∘ t
        inj' := j.injective.comp t.injective
        map_rel_iff' := by
          intro u v
          change H.Adj (j (t u)) (j (t v)) ↔ G.Adj u v
          simpa only [D, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
            using (j.map_adj_iff (v := t u) (w := t v)) }
    refine ⟨e, ?_, k, ?_⟩
    · intro v
      change q (pasteCopy f g e₀ (t v)) = p v
      by_cases ha : p v = a
      · simp [t, splitVertex, ha, q, pasteCopy]
      · by_cases hb : p v = b <;> simp [t, splitVertex, ha, hb, hab.symm, q, pasteCopy]
    · intro v w hvw ha hb
      have hwa : p w ≠ a := by simpa only [hb] using hab.symm
      change C s(pasteCopy f g e₀ (t v), pasteCopy f g e₀ (t w)) = k
      simpa [t, splitVertex, ha, hb, hwa, hab.symm, pasteCopy, f, g, e₀]
        using hk ⟨v, ha⟩ ⟨w, hb⟩ hvw

private theorem homogenize_pairs {A V K : Type} [Finite V] [Finite K]
    (G : SimpleGraph V) (p : V → A) (hp : ∀ v w, G.Adj v w → p v ≠ p w)
    (F : Finset (A × A)) (hF : ∀ ab ∈ F, ab.1 ≠ ab.2)
    (n : ℕ) (hn : 3 ≤ n) (hG : G.CliqueFree n) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (q : W → A),
      H.CliqueFree n ∧ (∀ v w, H.Adj v w → q v ≠ q w) ∧
      ∀ C : Sym2 W → K, ∃ e : G ↪g H, (∀ v, q (e v) = p v) ∧
        ∀ ab ∈ F, ∃ k, ∀ v w, G.Adj v w → p v = ab.1 → p w = ab.2 →
          C s(e v, e w) = k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨V, inferInstance, G, p, hG, hp, fun C => ?_⟩
    exact ⟨SimpleGraph.Embedding.refl, fun _ => rfl, by simp⟩
  | @insert ab F hab ih =>
    have hF' : ∀ cd ∈ F, cd.1 ≠ cd.2 := fun cd hcd => hF cd (Finset.mem_insert_of_mem hcd)
    obtain ⟨U, hU, D, r, hD, hr, hC⟩ := ih hF'
    let : Finite U := hU
    obtain ⟨W, hW, H, q, hH, hq, hC'⟩ :=
      homogenize_one (K := K) D r hr ab.1 ab.2 (hF ab (Finset.mem_insert_self _ _)) n hn hD
    refine ⟨W, hW, H, q, hH, hq, fun C => ?_⟩
    obtain ⟨j, hj, k, hk⟩ := hC' C
    obtain ⟨e, he, hc⟩ := hC fun s => C (s.map j)
    refine ⟨j.comp e, fun v => (hj (e v)).trans (he v), fun cd hcd => ?_⟩
    rcases Finset.mem_insert.mp hcd with rfl | hcd
    · refine ⟨k, fun v w hvw hv hw => ?_⟩
      exact hk (e v) (e w) (e.map_adj_iff.mpr hvw) ((he v).trans hv) ((he w).trans hw)
    · obtain ⟨k', hk'⟩ := hc cd hcd
      refine ⟨k', fun v w hvw hv hw => ?_⟩
      change C s(j (e v), j (e w)) = k'
      simpa only [Sym2.map_mk] using hk' v w hvw hv hw

private def initialGraph (A : Type) (l : ℕ) :
    SimpleGraph {v : Finset A × A // v.2 ∈ v.1 ∧ v.1.card = l} where
  Adj v w := v.val.1 = w.val.1 ∧ v.val.2 ≠ w.val.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro v; simp⟩

private theorem exists_ramsey_type (k l : ℕ) (hk : 0 < k) (hl : 3 ≤ l) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), H.CliqueFree (l + 1) ∧
      ∀ C : Sym2 W → Fin k, ∃ s : Finset W, H.IsNClique l s ∧ ∃ i : Fin k,
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → C s(x, y) = i := by
  classical
  obtain ⟨M, hM⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (k := l) hk
  let A := Fin M
  let V := {v : Finset A × A // v.2 ∈ v.1 ∧ v.1.card = l}
  let G := initialGraph A l
  let p : V → A := fun v => v.val.2
  have hp : ∀ v w, G.Adj v w → p v ≠ p w := fun _ _ h => h.2
  have hfree : G.CliqueFree (l + 1) := by
    intro s hs
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := hs.card_eq; omega : 0 < s.card)
    have hsame : ∀ v ∈ s, v.val.1 = u.val.1 := by
      intro v hv
      by_cases h : v = u
      · exact congrArg (fun v : V => v.val.1) h
      · exact (hs.isClique hv hu h).1
    have hsub : s.image p ⊆ u.val.1 := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hsame v hv ▸ v.property.1
    have hinj : Set.InjOn p s := by
      intro v hv w hw h
      by_contra hvw
      exact hp v w (hs.isClique hv hw hvw) h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_iff.mpr hinj, u.property.2, hs.card_eq] at hcard
    omega
  let F : Finset (A × A) := Finset.univ.filter fun ab => ab.1 ≠ ab.2
  obtain ⟨W, hW, H, q, hH, hq, hC⟩ := homogenize_pairs (K := Fin k) G p hp F
    (fun ab hab => (Finset.mem_filter.mp hab).2) (l + 1) (by omega) hfree
  let : Finite W := hW
  refine ⟨W, hW, H, hH, fun C => ?_⟩
  obtain ⟨e, he, hc⟩ := hC C
  have hφ : ∀ T : Finset A, ∃ i : Fin k, ∀ v w, G.Adj v w → {p v, p w} = T →
      C s(e v, e w) = i := by
    intro T
    by_cases hT : T.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
      obtain ⟨i, hi⟩ := hc (a, b) (by simp [F, hab])
      refine ⟨i, fun v w hvw hpair => ?_⟩
      have hv : p v = a ∨ p v = b := by
        have : p v ∈ ({a, b} : Finset A) := hpair ▸ (by simp)
        simpa using this
      have hw : p w = a ∨ p w = b := by
        have : p w ∈ ({a, b} : Finset A) := hpair ▸ (by simp)
        simpa using this
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact (hp v w hvw (hv.trans hw.symm)).elim
      · exact hi v w hvw hv hw
      · simpa only [Sym2.eq_swap] using hi w v (G.adj_symm hvw) hw hv
      · exact (hp v w hvw (hv.trans hw.symm)).elim
    · refine ⟨⟨0, hk⟩, fun v w hvw hpair => ?_⟩
      have hcard : ({p v, p w} : Finset A).card = 2 := Finset.card_pair (hp v w hvw)
      exact (hT (hpair ▸ hcard)).elim
  let φ : Finset A → Fin k := fun T => (hφ T).choose
  obtain ⟨S, hS, i, hi⟩ := hM φ
  let f : S ↪ V :=
    { toFun := fun x => ⟨(S, x.val), x.property, hS⟩
      inj' := by
        intro x y hxy
        exact Subtype.ext (congrArg (fun v : V => v.val.2) hxy) }
  let t : Finset V := S.attach.map f
  have ht : G.IsNClique l t := by
    refine ⟨?_, ?_⟩
    · intro v hv w hw hvw
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hw
      refine ⟨rfl, fun h => ?_⟩
      exact hvw (congrArg f (Subtype.ext h))
    · rw [Finset.card_map, Finset.card_attach]
      exact hS
  have hpt : ∀ v ∈ t, p v ∈ S := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact x.property
  refine ⟨t.map e.toEmbedding, ⟨?_, by rw [Finset.card_map]; exact ht.card_eq⟩, i, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact e.map_adj_iff.mpr (ht.isClique hv hw fun h => hxy (congrArg e h))
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    have hvw : G.Adj v w := ht.isClique hv hw fun h => hxy (congrArg e h)
    have hpair : ({p v, p w} : Finset A) ∈ S.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hpt v hv
        · exact hpt w hw,
        Finset.card_pair (hp v w hvw)⟩
    exact ((hφ {p v, p w}).choose_spec v w hvw rfl).trans (hi _ hpair)

/--
Resolved true: Nešetřil and Rödl proved that for every finite graph `G` with clique number `m` and
every number `r` of colours there is a finite graph with clique number `m` every `r`-colouring of
whose edges has an induced monochromatic copy of `G`; for `G = K_l` this is a graph without
`K_{l+1}` in which every `k`-colouring has a monochromatic `K_l` (Folkman had proved the case `k =
2`). Source: T. F. Bloom, Erdős Problems, Problem #924, https://www.erdosproblems.com/924 (status
PROVED); resolution: J. Folkman, Graphs with monochromatic complete subgraphs in every edge
coloring, SIAM J. Appl. Math. 18 (1970), 19-24; J. Nešetřil and V. Rödl, The Ramsey property for
graphs with forbidden complete subgraphs, J. Combin. Theory Ser. B 20 (1976), 243-249,
Nešetřil-Rödl, main theorem (abstract): for every finite graph G with clique number m and every r ≥
1 there is a finite graph H with clique number m such that every r-colouring of the edges of H has
an induced monochromatic copy of G; Folkman proved the case k = 2 (erdosproblems.com/924),
https://www.sciencedirect.com/science/article/pii/0095895676900150.
-/
public theorem cliqueFreeEdgeRamseyGraph_holds : cliqueFreeEdgeRamseyGraph := by
  intro k l hk hl
  obtain ⟨W, hW, H, hH, hC⟩ := exists_ramsey_type k l (by omega) hl
  obtain ⟨N, ⟨r⟩⟩ := finite_iff_exists_equiv_fin.mp hW
  let J := H.comap r.symm
  let j : H ↪g J :=
    { toFun := r
      inj' := r.injective
      map_rel_iff' := by intro u v; simp [J] }
  let d : J ↪g H :=
    { toFun := r.symm
      inj' := r.symm.injective
      map_rel_iff' := by intros; rfl }
  refine ⟨N, J, hH.comap ⟨d.toCopy⟩, fun C => ?_⟩
  obtain ⟨s, hs, i, hi⟩ := hC fun t => C (t.map r)
  refine ⟨s.map r.toEmbedding, ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩, i, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact j.map_adj_iff.mpr (hs.isClique hv hw fun h => hxy (congrArg r h))
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    change C s(r v, r w) = i
    simpa only [Sym2.map_mk] using hi v hv w hw (fun h => hxy (congrArg r h))


end MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924Wanted
