/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CombinatorialRNADesign
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Designability of P-unsaturated floral trees

The proof that the structures of P-unsaturated floral trees are designable
(`WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted.designable_of_isPUnsaturated`,
Jedwab, Petrie and Simon, Theorem 3.3 and Corollaries 3.4 and 3.5), for the trees, labellings and
designs of `Domains.Biology.ComputationalBiology.CombinatorialRNADesign`.

The proof does not follow the source's algorithm. It works with any labelled tree whose vertices of
depth `d < h` carry `AU`/`UA` at even depth and `GC`/`CG` at odd depth, whose vertices of depth `h`
are leaves carrying the unpaired base, whose vertices of depth at most `h - 2` have at most two
children, and in which two children are a forward pair (`AU`, `GC`) followed by a reverse pair
(`UA`, `CG`).

* Every structure has at most as many pairs as positions carrying `U` or `G`, and the tree's
  structure has exactly that many; so a maximum structure pairs every `U` and `G`, and with `{G, U}`
  allowed it never uses that pair.
* For a set `D` of depths whose positions pair among themselves, the positions of `D` before a
  position of depth `e ∉ D` have the parity of the number of elements of `D` below `e`, and a pair
  avoiding `D` encloses evenly many of them. Repeatedly splitting off the depths of the wrong parity
  shows that the positions of depth `h` are unpaired and that every pair joins positions of equal
  depth.
* The orientation of two children then forces the pairs of a maximum structure, from the root down.
* The natural labelling of a P-unsaturated perfect floral tree meets these conditions, since the
  first of two children has an even position among the vertices of its depth. A P-unsaturated
  floral tree is completed to a perfect one by adding full trees after the children of each vertex,
  and pruning the natural labelling back keeps the conditions.

## References

* J. Jedwab, T. Petrie and S. Simon, *An infinite class of unsaturated rooted trees corresponding
  to designable RNA secondary structures*, Theoretical Computer Science 833 (2020), 147–163,
  Theorem 3.3 and Corollaries 3.4 and 3.5.
-/
namespace Domains.Biology.ComputationalBiology.CombinatorialRNADesign

open Cslib.Algorithms.Lean Cslib.Bioinformatics.RNA.Nussinov
open Domains.Biology.Omics.MiRNADuplexScore (Base)

/-! ### Folds at a node -/

section Folds

variable {α β : Type*}

private theorem foldTree_node (f : α → List β → β) (a : α)
    (cs : List (EulerTourTree.Tree α)) :
    foldTree f (.node a cs) = f a (cs.map (foldTree f)) := by
  have h : ∀ l : List (EulerTourTree.Tree α),
      (EulerTourTree.Tree.rec_1 (motive_1 := fun _ => β) (motive_2 := fun _ => List β)
        (fun a _ bs => f a bs) [] (fun _ _ b bs => b :: bs) l : List β) =
        l.map (foldTree f) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, ← ih]; rfl
  exact congrArg (f a) (h cs)

private theorem numPositions_node (b : Bool) (cs : List (EulerTourTree.Tree Bool)) :
    numPositions (.node b cs) = (if b then 2 else 1) + (cs.map numPositions).sum := by
  simp only [numPositions, foldTree_node]

private theorem sequence_node (l : Base × Option Base)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) :
    sequence (.node l cs) = l.1 :: (cs.map sequence).flatten ++ l.2.toList := by
  simp only [sequence, foldTree_node]

private theorem shape_node (l : Base × Option Base)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) :
    shape (.node l cs) = .node l.2.isSome (cs.map shape) := by
  simp only [shape, foldTree_node]

/- The step of the fold defining `arcs`. -/
private def arcsStep (b : Bool) (cs : List (ℕ × (ℕ → Finset (ℕ × ℕ)))) :
    ℕ × (ℕ → Finset (ℕ × ℕ)) :=
  ((if b then 2 else 1) + (cs.map Prod.fst).sum, fun k =>
    (cs.foldl (fun acc c => (acc.1 + c.1, acc.2 ∪ c.2 acc.1)) (k + 1, ∅)).2 ∪
      if b then {(k, k + 1 + (cs.map Prod.fst).sum)} else ∅)

private theorem arcs_eq (t : EulerTourTree.Tree Bool) :
    arcs t = (foldTree arcsStep t).2 0 := rfl

private theorem foldTree_arcsStep_fst (t : EulerTourTree.Tree Bool) :
    (foldTree arcsStep t).1 = numPositions t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    rw [foldTree_node, numPositions_node]
    simp only [arcsStep, List.map_map]
    congr 2
    exact List.map_congr_left fun c hc => ih c hc

/- The pairs of a tree of secondary structure whose positions start at `k`. -/
private noncomputable def arcsFrom (t : EulerTourTree.Tree Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  (foldTree arcsStep t).2 k

/- The pairs of a list of trees whose positions start at `k`, read one after the other. -/
private noncomputable def arcsForest : List (EulerTourTree.Tree Bool) → ℕ → Finset (ℕ × ℕ)
  | [], _ => ∅
  | c :: cs, k => arcsFrom c k ∪ arcsForest cs (k + numPositions c)

private theorem arcs_eq_arcsFrom (t : EulerTourTree.Tree Bool) : arcs t = arcsFrom t 0 := rfl

private theorem foldl_arcsStep (cs : List (EulerTourTree.Tree Bool)) :
    ∀ (k : ℕ) (A : Finset (ℕ × ℕ)),
      (cs.map (foldTree arcsStep)).foldl (fun acc c => (acc.1 + c.1, acc.2 ∪ c.2 acc.1))
        (k, A) = (k + (cs.map numPositions).sum, A ∪ arcsForest cs k) := by
  induction cs with
  | nil => intro k A; simp [arcsForest]
  | cons c cs ih =>
    intro k A
    rw [List.map_cons, List.foldl_cons]
    simp only [foldTree_arcsStep_fst]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, arcsForest, arcsFrom, Prod.mk.injEq]
    exact ⟨by omega, by rw [Finset.union_assoc]⟩

private theorem arcsFrom_node (b : Bool) (cs : List (EulerTourTree.Tree Bool)) (k : ℕ) :
    arcsFrom (.node b cs) k = arcsForest cs (k + 1) ∪
      if b then {(k, k + 1 + (cs.map numPositions).sum)} else ∅ := by
  have hfst : (Prod.fst ∘ foldTree arcsStep) = numPositions :=
    funext fun c => foldTree_arcsStep_fst c
  unfold arcsFrom
  rw [foldTree_node]
  simp only [arcsStep, foldl_arcsStep, Finset.empty_union, List.map_map, hfst]

/- The positions of a labelled tree whose root has depth `d`, each read as its base together with
the depth of the vertex it belongs to. -/
private noncomputable def toks (t : EulerTourTree.Tree (Base × Option Base)) (d : ℕ) :
    List (Base × ℕ) :=
  foldTree (fun l (fs : List (ℕ → List (Base × ℕ))) d =>
    (l.1, d) :: (fs.map fun f => f (d + 1)).flatten ++ l.2.toList.map fun y => (y, d)) t d

private theorem toks_node (l : Base × Option Base)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ) :
    toks (.node l cs) d =
      (l.1, d) :: (cs.map fun c => toks c (d + 1)).flatten ++ l.2.toList.map fun y => (y, d) := by
  simp only [toks, foldTree_node, List.map_map, Function.comp_def]

private theorem map_fst_toks (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d, (toks t d).map Prod.fst = sequence t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d
    rw [toks_node, sequence_node]
    simp only [List.cons_append, List.map_cons, List.map_append]
    congr 2
    · rw [List.map_flatten, List.map_map]
      congr 1
      exact List.map_congr_left fun c hc => ih c hc (d + 1)
    · simp [List.map_map, Function.comp_def]

private theorem length_toks (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d, (toks t d).length = numPositions (shape t) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d
    rw [toks_node, shape_node, numPositions_node]
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_flatten,
      List.length_map, List.map_map]
    have hcs : (cs.map (List.length ∘ fun c => toks c (d + 1))) =
        cs.map (numPositions ∘ shape) :=
      List.map_congr_left fun c hc => ih c hc (d + 1)
    rw [hcs]
    rcases l with ⟨x, _ | y⟩ <;> simp <;> omega

end Folds

/-! ### A sieve on depths -/

section Sieve

/- The parity of the number of elements of `D` below `a`. -/
private def bpar (D : Finset ℕ) (a : ℕ) : ℕ := (D.filter (· < a)).card % 2

private theorem bpar_lt_two (D : Finset ℕ) (a : ℕ) : bpar D a < 2 :=
  Nat.mod_lt _ Nat.two_pos

/- If `f` is the only element of `E` in `[a, b)`, the parities below `a` and below `b`
differ. -/
private theorem bpar_ne_of_unique (E : Finset ℕ) {a b f : ℕ} (hf : f ∈ E) (hfa : a ≤ f)
    (hfb : f < b) (huniq : ∀ x ∈ E, a ≤ x → x < b → x = f) : bpar E a ≠ bpar E b := by
  have hins : E.filter (· < b) = insert f (E.filter (· < a)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxb⟩
      by_cases hxa : x < a
      · exact Or.inr ⟨hx, hxa⟩
      · exact Or.inl (huniq x hx (by omega) hxb)
    · rintro (rfl | ⟨hx, hxa⟩)
      · exact ⟨hf, hfb⟩
      · exact ⟨hx, by omega⟩
  have hnot : f ∉ E.filter (· < a) := fun h =>
    absurd (Finset.mem_filter.mp h).2 (by omega)
  unfold bpar
  rw [hins, Finset.card_insert_of_notMem hnot]
  omega

/- **The sieve.** Let `Adj a b` say that some pair joins depth `a` to depth `b`, and let
`Closed D` say that the positions of the depths in `D` pair among themselves. Suppose that every
pair joining two depths outside a closed set `D` joins depths with the same parity of the number of
elements of `D` below them, and that every set of depths in `W` avoiding `j` that no pair leaves is
closed. Start from a set `F ∋ j` of depths that no pair leaves, a closed set `D` disjoint from it,
and parities below `D` alternating along `F`. Then every pair at depth `j` stays at depth `j`. -/
private theorem sieve (Adj : ℕ → ℕ → Prop) (Closed : Finset ℕ → Prop) (W : Finset ℕ) (j : ℕ)
    (hpar : ∀ D, Closed D → ∀ a b, Adj a b → a ∉ D → b ∉ D → bpar D a = bpar D b)
    (hclosed : ∀ E : Finset ℕ, E ⊆ W → j ∉ E → (∀ a b, Adj a b → (a ∈ E ↔ b ∈ E)) →
      Closed E) :
    ∀ (n : ℕ) (F D : Finset ℕ), F.card = n → j ∈ F → F ⊆ W → Closed D → Disjoint D F →
      (∀ a b, Adj a b → (a ∈ F ↔ b ∈ F)) →
      (∀ e ∈ F, ∀ e' ∈ F, e < e' → (∀ f ∈ F, ¬ (e < f ∧ f < e')) →
        bpar D e ≠ bpar D e') →
      ∀ b, Adj j b → b = j := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih F D hcard hjF hFW hD hDF hsep halt b hjb
  by_cases hF : ∀ x ∈ F, x = j
  · exact hF b ((hsep j b hjb).mp hjF)
  obtain ⟨x, hxF, hxj⟩ : ∃ x ∈ F, x ≠ j := by
    by_contra hcon
    exact hF fun x hx => by
      by_contra hne
      exact hcon ⟨x, hx, hne⟩
  have hnotD : ∀ a ∈ F, a ∉ D := fun a ha haD => Finset.disjoint_left.mp hDF haD ha
  -- the depths of `F` other than `j` whose parity differs from that of `j`
  set E := F.filter (fun e => e ≠ j ∧ bpar D e ≠ bpar D j) with hE
  have hEF : E ⊆ F := Finset.filter_subset _ _
  have hjE : j ∉ E := by simp [hE]
  have hEsep : ∀ a b, Adj a b → (a ∈ E ↔ b ∈ E) := by
    intro a b hab
    have hFab := hsep a b hab
    simp only [hE, Finset.mem_filter]
    constructor
    · rintro ⟨haF, haj, hapar⟩
      have hbF := hFab.mp haF
      have hp := hpar D hD a b hab (hnotD a haF) (hnotD b hbF)
      refine ⟨hbF, ?_, by rw [← hp]; exact hapar⟩
      rintro rfl
      exact hapar hp
    · rintro ⟨hbF, hbj, hbpar⟩
      have haF := hFab.mpr hbF
      have hp := hpar D hD a b hab (hnotD a haF) (hnotD b hbF)
      refine ⟨haF, ?_, by rw [hp]; exact hbpar⟩
      rintro rfl
      exact hbpar hp.symm
  have hEclosed : Closed E := hclosed E (hEF.trans hFW) hjE hEsep
  -- a neighbour of `j` in `F` lies in `E`
  have hEne : E.Nonempty := by
    by_cases hlo : (F.filter (· < j)).Nonempty
    · obtain ⟨e, heF, hmax⟩ : ∃ e ∈ F.filter (· < j), ∀ f ∈ F.filter (· < j), f ≤ e :=
        ⟨_, Finset.max'_mem _ hlo, fun f hf => Finset.le_max' _ f hf⟩
      rw [Finset.mem_filter] at heF
      refine ⟨e, Finset.mem_filter.mpr ⟨heF.1, by omega, ?_⟩⟩
      apply halt e heF.1 j hjF heF.2
      intro f hf ⟨hef, hfj⟩
      have := hmax f (Finset.mem_filter.mpr ⟨hf, hfj⟩)
      omega
    · have hhi : (F.filter (j < ·)).Nonempty := by
        refine ⟨x, Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
        by_contra hjx
        exact hlo ⟨x, Finset.mem_filter.mpr ⟨hxF, by omega⟩⟩
      obtain ⟨e, heF, hmin⟩ : ∃ e ∈ F.filter (j < ·), ∀ f ∈ F.filter (j < ·), e ≤ f :=
        ⟨_, Finset.min'_mem _ hhi, fun f hf => Finset.min'_le _ f hf⟩
      rw [Finset.mem_filter] at heF
      refine ⟨e, Finset.mem_filter.mpr ⟨heF.1, by omega, ?_⟩⟩
      intro heq
      apply halt j hjF e heF.1 heF.2 _ heq.symm
      intro f hf ⟨hjf, hfe⟩
      have := hmin f (Finset.mem_filter.mpr ⟨hf, hjf⟩)
      omega
  have hlt : (F \ E).card < n := by
    rw [← hcard]
    exact Finset.card_lt_card (Finset.sdiff_ssubset hEF hEne)
  -- the parities of the elements of `F \ E` agree with that of `j`
  have hpj : ∀ e ∈ F \ E, bpar D e = bpar D j := by
    intro e he
    rw [Finset.mem_sdiff] at he
    by_cases hej : e = j
    · rw [hej]
    · by_contra hne
      exact he.2 (Finset.mem_filter.mpr ⟨he.1, hej, hne⟩)
  refine ih _ hlt (F \ E) E rfl (Finset.mem_sdiff.mpr ⟨hjF, hjE⟩)
    (Finset.sdiff_subset.trans hFW) hEclosed Finset.disjoint_sdiff ?_ ?_ b hjb
  · intro a b hab
    simp only [Finset.mem_sdiff]
    rw [hsep a b hab, hEsep a b hab]
  · intro e he e' he' hee' hno
    have hpe := hpj e he
    have hpe' := hpj e' he'
    rw [Finset.mem_sdiff] at he he'
    -- `e` and `e'` are not neighbours in `F`
    have hbetween : (F.filter (fun f => e < f ∧ f < e')).Nonempty := by
      by_contra hempty
      apply halt e he.1 e' he'.1 hee' _ (hpe.trans hpe'.symm)
      intro f hf hfe
      exact hempty ⟨f, Finset.mem_filter.mpr ⟨hf, hfe⟩⟩
    obtain ⟨f₁, hf₁, hmin⟩ : ∃ f₁ ∈ F.filter (fun f => e < f ∧ f < e'),
        ∀ f ∈ F.filter (fun f => e < f ∧ f < e'), f₁ ≤ f :=
      ⟨_, Finset.min'_mem _ hbetween, fun f hf => Finset.min'_le _ f hf⟩
    rw [Finset.mem_filter] at hf₁
    have hinE : ∀ f ∈ F, e < f → f < e' → f ∈ E := by
      intro f hf hef hfe'
      by_contra hfE
      exact hno f (Finset.mem_sdiff.mpr ⟨hf, hfE⟩) ⟨hef, hfe'⟩
    have hf₁E := hinE f₁ hf₁.1 hf₁.2.1 hf₁.2.2
    refine bpar_ne_of_unique E hf₁E (le_of_lt hf₁.2.1) hf₁.2.2 ?_
    intro y hyE hey hye'
    have hyF := hEF hyE
    have hey' : e < y := by
      rcases Nat.lt_or_ge e y with h | h
      · exact h
      · have hye : y = e := by omega
        exact absurd (hye ▸ hyE) he.2
    have hf₁y : f₁ ≤ y := hmin y (Finset.mem_filter.mpr ⟨hyF, hey', hye'⟩)
    by_contra hyf₁
    -- the element of `F` right after `f₁` would lie in `F \ E`
    have hnext : (F.filter (fun f => f₁ < f ∧ f < e')).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hyF, by omega, hye'⟩⟩
    obtain ⟨f₂, hf₂, hmin₂⟩ : ∃ f₂ ∈ F.filter (fun f => f₁ < f ∧ f < e'),
        ∀ f ∈ F.filter (fun f => f₁ < f ∧ f < e'), f₂ ≤ f :=
      ⟨_, Finset.min'_mem _ hnext, fun f hf => Finset.min'_le _ f hf⟩
    rw [Finset.mem_filter] at hf₂
    have h12 : bpar D f₁ ≠ bpar D f₂ := by
      apply halt f₁ hf₁.1 f₂ hf₂.1 hf₂.2.1
      intro f hf ⟨h1, h2⟩
      have := hmin₂ f (Finset.mem_filter.mpr ⟨hf, h1, by omega⟩)
      omega
    have hf₂E := hinE f₂ hf₂.1 (by omega) hf₂.2.2
    have h1 : bpar D f₁ ≠ bpar D j := (Finset.mem_filter.mp hf₁E).2.2
    have h2 : bpar D f₂ ≠ bpar D j := (Finset.mem_filter.mp hf₂E).2.2
    have := bpar_lt_two D f₁
    have := bpar_lt_two D f₂
    have := bpar_lt_two D j
    omega

end Sieve

/-! ### Bases -/

section Bases

/- `U` and `G`, the bases that every pair of a maximum structure must use. -/
private def mustPair : Base → Bool
  | .U => true
  | .G => true
  | _ => false

/- The alphabet of a base: `0` for `A` and `U`, `1` for `G` and `C`. -/
private def color : Base → ℕ
  | .A => 0
  | .U => 0
  | .G => 1
  | .C => 1

/- The unpaired base at depth `h`. -/
private def leafBase (h : ℕ) : Base := if h % 2 = 0 then .A else .C

private theorem allowedPair_false_mustPair {a b : Base} :
    allowedPair false a b → mustPair a ≠ mustPair b := by
  cases a <;> cases b <;> simp [allowedPair, mustPair]

private theorem allowedPair_false_color {a b : Base} :
    allowedPair false a b → color a = color b := by
  cases a <;> cases b <;> simp [allowedPair, color]

private theorem allowedPair_mustPair (w : Bool) {a b : Base} :
    allowedPair w a b → mustPair a = true ∨ mustPair b = true := by
  cases w <;> cases a <;> cases b <;> simp [allowedPair, mustPair]

private theorem allowedPair_false_of (w : Bool) {a b : Base} :
    allowedPair w a b → mustPair a ≠ mustPair b → allowedPair false a b := by
  cases w <;> cases a <;> cases b <;> simp [allowedPair, mustPair]

private theorem allowedPair_of_false (w : Bool) {a b : Base} :
    allowedPair false a b → allowedPair w a b := by
  cases w <;> cases a <;> cases b <;> simp [allowedPair]

private theorem not_allowedPair_leafBase (h : ℕ) :
    ¬ allowedPair false (leafBase h) (leafBase h) := by
  unfold leafBase; split_ifs <;> simp [allowedPair]

private theorem color_leafBase (h : ℕ) : color (leafBase h) = h % 2 := by
  unfold leafBase; split_ifs <;> simp [color] <;> omega

end Bases

/-! ### Structures on a sequence -/

section Structures

variable {S : List Base}

private theorem struct_lt {pair : Base → Base → Prop} {P : Finset (ℕ × ℕ)}
    (hP : IsStructure pair 0 S P) {p : ℕ × ℕ} (hp : p ∈ P) : p.1 < p.2 := by
  have := hP.loop p hp
  omega

private theorem struct_unique {pair : Base → Base → Prop} {P : Finset (ℕ × ℕ)}
    (hP : IsStructure pair 0 S P) {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) {s : ℕ}
    (hps : p.1 = s ∨ p.2 = s) (hqs : q.1 = s ∨ q.2 = s) : p = q := by
  by_contra hne
  have := hP.disjoint p hp q hq hne
  rcases hps with h1 | h1 <;> rcases hqs with h2 | h2 <;> omega

private theorem struct_inside {pair : Base → Base → Prop} {P : Finset (ℕ × ℕ)}
    (hP : IsStructure pair 0 S P) {r q : ℕ × ℕ} (hr : r ∈ P) (hq : q ∈ P) :
    (r.1 < q.1 ∧ q.1 < r.2) ↔ (r.1 < q.2 ∧ q.2 < r.2) := by
  have hlt := struct_lt hP hq
  have h1 := hP.noncrossing r hr q hq
  have h2 := hP.noncrossing q hq r hr
  by_cases hqr : q = r
  · subst hqr
    constructor <;> intro hh <;> omega
  have hd := hP.disjoint q hq r hr hqr
  constructor <;> intro hh <;> omega

private theorem injOn_of_end {pair : Base → Base → Prop} {Q : Finset (ℕ × ℕ)}
    (hQ : IsStructure pair 0 S Q) (f : ℕ × ℕ → ℕ) (hf : ∀ p, f p = p.1 ∨ f p = p.2) :
    Set.InjOn f (Q : Set (ℕ × ℕ)) := by
  intro p hp q hq hpq
  apply struct_unique hQ (Finset.mem_coe.mp hp) (Finset.mem_coe.mp hq) (s := f p)
  · rcases hf p with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rw [hpq]
    rcases hf q with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/- A set of positions each paired, inside the set, by some pair of a structure has an even number
of elements. -/
private theorem card_even_of_matched {pair : Base → Base → Prop} {P : Finset (ℕ × ℕ)}
    (hP : IsStructure pair 0 S P) (X : Finset ℕ)
    (hcov : ∀ s ∈ X, ∃ p ∈ P, (p.1 = s ∨ p.2 = s) ∧ p.1 ∈ X ∧ p.2 ∈ X) :
    X.card % 2 = 0 := by
  classical
  set A := P.filter (fun p => p.1 ∈ X ∧ p.2 ∈ X) with hA
  have hAP : (A : Set (ℕ × ℕ)) ⊆ P := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hX : X = A.image Prod.fst ∪ A.image Prod.snd := by
    ext s
    simp only [Finset.mem_union, Finset.mem_image, hA, Finset.mem_filter]
    constructor
    · intro hs
      obtain ⟨p, hp, hps, h1, h2⟩ := hcov s hs
      rcases hps with hps | hps
      · exact Or.inl ⟨p, ⟨hp, h1, h2⟩, hps⟩
      · exact Or.inr ⟨p, ⟨hp, h1, h2⟩, hps⟩
    · rintro (⟨p, ⟨_, h1, _⟩, rfl⟩ | ⟨p, ⟨_, _, h2⟩, rfl⟩)
      · exact h1
      · exact h2
  have hinj1 : Set.InjOn Prod.fst (A : Set (ℕ × ℕ)) :=
    (injOn_of_end hP Prod.fst fun p => Or.inl rfl).mono hAP
  have hinj2 : Set.InjOn Prod.snd (A : Set (ℕ × ℕ)) :=
    (injOn_of_end hP Prod.snd fun p => Or.inr rfl).mono hAP
  have hdisj : Disjoint (A.image Prod.fst) (A.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hs2
    have hpA := (Finset.mem_filter.mp hp).1
    have hqA := (Finset.mem_filter.mp hq).1
    have hpq := struct_unique hP hpA hqA (Or.inl rfl) (Or.inr hqp)
    subst hpq
    have := struct_lt hP hpA
    omega
  rw [hX, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  omega

private theorem card_range_filter_split (Q : ℕ → Prop) [DecidablePred Q] {i j : ℕ}
    (hij : i < j) (hi : ¬ Q i) :
    ((Finset.range j).filter Q).card =
      ((Finset.range i).filter Q).card + ((Finset.Ioo i j).filter Q).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · rintro ⟨hs, hq⟩
      rcases lt_trichotomy s i with h | h | h
      · exact Or.inl ⟨h, hq⟩
      · exact absurd (h ▸ hq) hi
      · exact Or.inr ⟨⟨h, hs⟩, hq⟩
    · rintro (⟨hs, hq⟩ | ⟨⟨_, h2⟩, hq⟩)
      · exact ⟨by omega, hq⟩
      · exact ⟨h2, hq⟩
  · rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at h1 h2
    omega

end Structures

/-! ### Maximum structures of a layout -/

section Layout

/- A sequence `S` whose position `t` carries the base `bas t` and belongs to a vertex of depth
`dep t ≤ h`, with the alphabet of each depth fixed by its parity, the unpaired base at depth `h`,
the parity of the positions of a set of depths below `h` before a position given by the depths
below it, and as many `U`/`G` as `A`/`C` at the depths below `h`. -/
private structure Layout (S : List Base) (bas : ℕ → Base) (dep : ℕ → ℕ) (h : ℕ) : Prop where
  bas_eq : ∀ t < S.length, S[t]? = some (bas t)
  dep_le : ∀ t < S.length, dep t ≤ h
  color_eq : ∀ t < S.length, color (bas t) = dep t % 2
  leaf : ∀ t < S.length, dep t = h → bas t = leafBase h
  par : ∀ D : Finset ℕ, (∀ e ∈ D, e < h) → ∀ t < S.length, dep t ∉ D →
    ((Finset.range t).filter (fun s => dep s ∈ D)).card % 2 = bpar D (dep t)
  count : ∀ E : Finset ℕ, (∀ e ∈ E, e < h) →
    ((Finset.range S.length).filter (fun t => dep t ∈ E ∧ mustPair (bas t) = true)).card =
      ((Finset.range S.length).filter (fun t => dep t ∈ E ∧ mustPair (bas t) = false)).card

variable {S : List Base} {bas : ℕ → Base} {dep : ℕ → ℕ} {h : ℕ}

/- The positions carrying `U` or `G`. -/
private def mustSet (S : List Base) (bas : ℕ → Base) : Finset ℕ :=
  (Finset.range S.length).filter (fun t => mustPair (bas t) = true)

/- The end of a pair carrying `U` or `G` (the first one if both do). -/
private def mpEnd (bas : ℕ → Base) (p : ℕ × ℕ) : ℕ :=
  if mustPair (bas p.1) = true then p.1 else p.2

/- The other end of a pair. -/
private def nmEnd (bas : ℕ → Base) (p : ℕ × ℕ) : ℕ :=
  if mustPair (bas p.1) = true then p.2 else p.1

private theorem mpEnd_ends (bas : ℕ → Base) (p : ℕ × ℕ) :
    mpEnd bas p = p.1 ∨ mpEnd bas p = p.2 := by
  unfold mpEnd; split_ifs <;> simp

private theorem nmEnd_ends (bas : ℕ → Base) (p : ℕ × ℕ) :
    nmEnd bas p = p.1 ∨ nmEnd bas p = p.2 := by
  unfold nmEnd; split_ifs <;> simp

private theorem struct_bas (L : Layout S bas dep h) {pair : Base → Base → Prop}
    {P : Finset (ℕ × ℕ)} (hP : IsStructure pair 0 S P) {p : ℕ × ℕ} (hp : p ∈ P) :
    p.1 < S.length ∧ p.2 < S.length ∧ pair (bas p.1) (bas p.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hP.compl p hp
  obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp hb
  rw [L.bas_eq _ h1] at ha
  rw [L.bas_eq _ h2] at hb
  cases ha
  cases hb
  exact ⟨h1, h2, hab⟩

private theorem mpEnd_mem (L : Layout S bas dep h) (w : Bool) {Q : Finset (ℕ × ℕ)}
    (hQ : IsStructure (allowedPair w) 0 S Q) {p : ℕ × ℕ} (hp : p ∈ Q) :
    mpEnd bas p ∈ mustSet S bas := by
  obtain ⟨h1, h2, hpair⟩ := struct_bas L hQ hp
  simp only [mustSet, Finset.mem_filter, Finset.mem_range]
  unfold mpEnd
  split_ifs with hm1
  · exact ⟨h1, hm1⟩
  · rcases allowedPair_mustPair w hpair with hm | hm
    · exact absurd hm hm1
    · exact ⟨h2, hm⟩

private theorem card_le_mustSet (L : Layout S bas dep h) (w : Bool) {Q : Finset (ℕ × ℕ)}
    (hQ : IsStructure (allowedPair w) 0 S Q) : Q.card ≤ (mustSet S bas).card := by
  rw [← Finset.card_image_of_injOn (injOn_of_end hQ _ (mpEnd_ends bas))]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
  exact mpEnd_mem L w hQ hp

private theorem image_mpEnd_eq (L : Layout S bas dep h) (w : Bool) {Q : Finset (ℕ × ℕ)}
    (hQ : IsStructure (allowedPair w) 0 S Q) (hc : Q.card = (mustSet S bas).card) :
    Q.image (mpEnd bas) = mustSet S bas := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    exact mpEnd_mem L w hQ hp
  · rw [Finset.card_image_of_injOn (injOn_of_end hQ _ (mpEnd_ends bas)), hc]

private theorem weaken_struct (w : Bool) {P : Finset (ℕ × ℕ)}
    (hP : IsStructure (allowedPair false) 0 S P) : IsStructure (allowedPair w) 0 S P :=
  ⟨hP.loop, fun p hp => by
    obtain ⟨a, b, ha, hb, hab⟩ := hP.compl p hp
    exact ⟨a, b, ha, hb, allowedPair_of_false w hab⟩, hP.disjoint, hP.noncrossing⟩

private theorem plain_of_card_eq (L : Layout S bas dep h) (w : Bool) {P : Finset (ℕ × ℕ)}
    (hP : IsStructure (allowedPair w) 0 S P) (hc : P.card = (mustSet S bas).card) :
    IsStructure (allowedPair false) 0 S P := by
  have himg := image_mpEnd_eq L w hP hc
  refine ⟨hP.loop, ?_, hP.disjoint, hP.noncrossing⟩
  intro p hp
  obtain ⟨a, b, ha, hb, hab⟩ := hP.compl p hp
  obtain ⟨h1, h2, hpair⟩ := struct_bas L hP hp
  have hla : a = bas p.1 := by rw [L.bas_eq _ h1] at ha; exact (Option.some.inj ha).symm
  have hlb : b = bas p.2 := by rw [L.bas_eq _ h2] at hb; exact (Option.some.inj hb).symm
  refine ⟨a, b, ha, hb, allowedPair_false_of w hab ?_⟩
  intro heq
  subst hla hlb
  have hm1 : mustPair (bas p.1) = true := by
    rcases allowedPair_mustPair w hpair with hm | hm
    · exact hm
    · rw [heq]; exact hm
  have hm2 : mustPair (bas p.2) = true := by rw [← heq]; exact hm1
  have hmem : p.2 ∈ mustSet S bas := by
    simp only [mustSet, Finset.mem_filter, Finset.mem_range]; exact ⟨h2, hm2⟩
  rw [← himg] at hmem
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hmem
  have hqe : q = p := by
    apply struct_unique hP hq hp (s := p.2)
    · rcases mpEnd_ends bas q with hh | hh
      · exact Or.inl (hh.symm.trans hqp)
      · exact Or.inr (hh.symm.trans hqp)
    · exact Or.inr rfl
  subst hqe
  have hlt := struct_lt hP hq
  unfold mpEnd at hqp
  rw [ite_eq_left hm1] at hqp
  omega

private theorem isMaxArcSet_iff (L : Layout S bas dep h) (w : Bool) {R : Finset (ℕ × ℕ)}
    (hR : IsStructure (allowedPair false) 0 S R) (hRc : R.card = (mustSet S bas).card)
    (P : Finset (ℕ × ℕ)) :
    IsMaxArcSet (allowedPair w) S P ↔
      IsStructure (allowedPair false) 0 S P ∧ P.card = (mustSet S bas).card := by
  constructor
  · rintro ⟨hP, hmax⟩
    have hle := card_le_mustSet L w hP
    have hge := hmax R (weaken_struct w hR)
    have hc : P.card = (mustSet S bas).card := le_antisymm hle (by rw [← hRc]; exact hge)
    exact ⟨plain_of_card_eq L w hP hc, hc⟩
  · rintro ⟨hP, hc⟩
    exact ⟨weaken_struct w hP, fun Q hQ => by rw [hc]; exact card_le_mustSet L w hQ⟩

end Layout

/-! ### The sieve applied to a maximum structure -/

section Core

variable {S : List Base} {bas : ℕ → Base} {dep : ℕ → ℕ} {h : ℕ}

/- If no pair of a maximum structure leaves a set `E` of depths below `h`, every position of
those depths is paired. -/
private theorem paired_of_closed (L : Layout S bas dep h) {M : Finset (ℕ × ℕ)}
    (hM : IsStructure (allowedPair false) 0 S M) (hc : M.card = (mustSet S bas).card)
    (E : Finset ℕ) (hE : ∀ e ∈ E, e < h) (hadj : ∀ p ∈ M, (dep p.1 ∈ E ↔ dep p.2 ∈ E)) :
    ∀ t < S.length, dep t ∈ E → ∃ p ∈ M, p.1 = t ∨ p.2 = t := by
  classical
  have himg := image_mpEnd_eq L false hM hc
  set A := M.filter (fun p => dep p.1 ∈ E)
  have hAM : (A : Set (ℕ × ℕ)) ⊆ M := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  set UE := (Finset.range S.length).filter (fun t => dep t ∈ E ∧ mustPair (bas t) = true)
    with hUE
  set CE := (Finset.range S.length).filter (fun t => dep t ∈ E ∧ mustPair (bas t) = false)
    with hCE
  have hAimg : A.image (mpEnd bas) = UE := by
    ext s
    constructor
    · intro hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hpM, hpE⟩ := Finset.mem_filter.mp hp
      have hmem := mpEnd_mem L false hM hpM
      simp only [mustSet, Finset.mem_filter, Finset.mem_range] at hmem
      simp only [hUE, Finset.mem_filter, Finset.mem_range]
      refine ⟨hmem.1, ?_, hmem.2⟩
      unfold mpEnd
      split_ifs
      · exact hpE
      · exact (hadj p hpM).mp hpE
    · intro hs
      simp only [hUE, Finset.mem_filter, Finset.mem_range] at hs
      have hs' : s ∈ mustSet S bas := by
        simp only [mustSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨hs.1, hs.2.2⟩
      rw [← himg] at hs'
      obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hs'
      apply Finset.mem_image_of_mem
      refine Finset.mem_filter.mpr ⟨hpM, ?_⟩
      have hsE := hs.2.1
      unfold mpEnd at hsE
      split_ifs at hsE
      · exact hsE
      · exact (hadj p hpM).mpr hsE
  have hAcard : A.card = UE.card := by
    rw [← hAimg, Finset.card_image_of_injOn ((injOn_of_end hM _ (mpEnd_ends bas)).mono hAM)]
  have hnimg : A.image (nmEnd bas) = CE := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hpM, hpE⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, hpair⟩ := struct_bas L hM hpM
      have hne := allowedPair_false_mustPair hpair
      simp only [hCE, Finset.mem_filter, Finset.mem_range]
      unfold nmEnd
      split_ifs with hm
      · refine ⟨h2, (hadj p hpM).mp hpE, ?_⟩
        rw [hm] at hne
        cases hb : mustPair (bas p.2)
        · rfl
        · exact absurd hb.symm hne
      · exact ⟨h1, hpE, by simpa using hm⟩
    · rw [Finset.card_image_of_injOn ((injOn_of_end hM _ (nmEnd_ends bas)).mono hAM), hAcard,
        hUE, hCE, L.count E hE]
  intro t ht htE
  by_cases hm : mustPair (bas t) = true
  · have hmem : t ∈ UE := by
      simp only [hUE, Finset.mem_filter, Finset.mem_range]; exact ⟨ht, htE, hm⟩
    rw [← hAimg] at hmem
    obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp hmem
    refine ⟨p, (Finset.mem_filter.mp hp).1, ?_⟩
    rcases mpEnd_ends bas p with hh | hh
    · exact Or.inl (hh.symm.trans hpt)
    · exact Or.inr (hh.symm.trans hpt)
  · have hmem : t ∈ CE := by
      simp only [hCE, Finset.mem_filter, Finset.mem_range]
      exact ⟨ht, htE, by simpa using hm⟩
    rw [← hnimg] at hmem
    obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp hmem
    refine ⟨p, (Finset.mem_filter.mp hp).1, ?_⟩
    rcases nmEnd_ends bas p with hh | hh
    · exact Or.inl (hh.symm.trans hpt)
    · exact Or.inr (hh.symm.trans hpt)

/- A pair of a structure joining two depths outside a set `D` of depths whose positions pair
among themselves joins depths with the same parity below `D`. -/
private theorem bpar_eq_of_arc (L : Layout S bas dep h) {M : Finset (ℕ × ℕ)}
    (hM : IsStructure (allowedPair false) 0 S M) (D : Finset ℕ) (hDh : ∀ e ∈ D, e < h)
    (hD : ∀ t < S.length, dep t ∈ D →
      ∃ p ∈ M, (p.1 = t ∨ p.2 = t) ∧ dep p.1 ∈ D ∧ dep p.2 ∈ D)
    {p : ℕ × ℕ} (hp : p ∈ M) (h1 : dep p.1 ∉ D) (h2 : dep p.2 ∉ D) :
    bpar D (dep p.1) = bpar D (dep p.2) := by
  obtain ⟨hl1, hl2, _⟩ := struct_bas L hM hp
  have hlt := struct_lt hM hp
  have e1 := L.par D hDh p.1 hl1 h1
  have e2 := L.par D hDh p.2 hl2 h2
  have hsplit := card_range_filter_split (fun s => dep s ∈ D) hlt h1
  have heven : ((Finset.Ioo p.1 p.2).filter (fun s => dep s ∈ D)).card % 2 = 0 := by
    apply card_even_of_matched hM
    intro s hs
    obtain ⟨hsI, hsD⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_Ioo.mp hsI
    obtain ⟨q, hq, hqs, hq1, hq2⟩ := hD s (by omega) hsD
    have hin := struct_inside hM hp hq
    have hboth : (p.1 < q.1 ∧ q.1 < p.2) ∧ (p.1 < q.2 ∧ q.2 < p.2) := by
      rcases hqs with hqs | hqs
      · have : p.1 < q.1 ∧ q.1 < p.2 := by rw [hqs]; exact ⟨hs1, hs2⟩
        exact ⟨this, hin.mp this⟩
      · have : p.1 < q.2 ∧ q.2 < p.2 := by rw [hqs]; exact ⟨hs1, hs2⟩
        exact ⟨hin.mpr this, this⟩
    refine ⟨q, hq, hqs, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hboth.1, hq1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hboth.2, hq2⟩
  unfold bpar at e1 e2 ⊢
  omega

/- **The core.** In a layout, a structure with as many pairs as positions carrying `U` or `G`
pairs only positions of equal depth below `h`, and pairs every position of depth below `h`. -/
private theorem core (L : Layout S bas dep h) {M : Finset (ℕ × ℕ)}
    (hM : IsStructure (allowedPair false) 0 S M) (hc : M.card = (mustSet S bas).card) :
    (∀ p ∈ M, dep p.1 = dep p.2 ∧ dep p.1 < h) ∧
      ∀ t < S.length, dep t < h → ∃ p ∈ M, p.1 = t ∨ p.2 = t := by
  classical
  have hcol : ∀ p ∈ M, dep p.1 % 2 = dep p.2 % 2 ∧ dep p.1 ≤ h ∧ dep p.2 ≤ h := by
    intro p hp
    obtain ⟨h1, h2, hpair⟩ := struct_bas L hM hp
    refine ⟨?_, L.dep_le _ h1, L.dep_le _ h2⟩
    rw [← L.color_eq _ h1, ← L.color_eq _ h2]
    exact allowedPair_false_color hpair
  let Adj : ℕ → ℕ → Prop := fun a b =>
    ∃ p ∈ M, (dep p.1 = a ∧ dep p.2 = b) ∨ (dep p.1 = b ∧ dep p.2 = a)
  let Closed : Finset ℕ → Prop := fun D => (∀ e ∈ D, e < h) ∧
    ∀ t < S.length, dep t ∈ D → ∃ p ∈ M, (p.1 = t ∨ p.2 = t) ∧ dep p.1 ∈ D ∧ dep p.2 ∈ D
  have hAdj : ∀ p ∈ M, Adj (dep p.1) (dep p.2) := fun p hp => ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
  have hAdjcol : ∀ a b, Adj a b → a % 2 = b % 2 ∧ a ≤ h ∧ b ≤ h := by
    rintro a b ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcol p hp
    · obtain ⟨h1, h2, h3⟩ := hcol p hp
      exact ⟨h1.symm, h3, h2⟩
  have hpar : ∀ D, Closed D → ∀ a b, Adj a b → a ∉ D → b ∉ D → bpar D a = bpar D b := by
    rintro D ⟨hDh, hD⟩ a b ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ha hb
    · exact bpar_eq_of_arc L hM D hDh hD hp ha hb
    · exact (bpar_eq_of_arc L hM D hDh hD hp hb ha).symm
  have hclosed : ∀ E : Finset ℕ, (∀ e ∈ E, e < h) → (∀ a b, Adj a b → (a ∈ E ↔ b ∈ E)) →
      Closed E := by
    intro E hE hEadj
    refine ⟨hE, ?_⟩
    have hadj : ∀ p ∈ M, (dep p.1 ∈ E ↔ dep p.2 ∈ E) := fun p hp => hEadj _ _ (hAdj p hp)
    intro t ht htE
    obtain ⟨p, hp, hpt⟩ := paired_of_closed L hM hc E hE hadj t ht htE
    refine ⟨p, hp, hpt, ?_⟩
    rcases hpt with rfl | rfl
    · exact ⟨htE, (hadj p hp).mp htE⟩
    · exact ⟨(hadj p hp).mpr htE, htE⟩
  -- the first sieve: positions of depth `h` stay at depth `h`
  have hleaf : ∀ b, Adj h b → b = h := by
    refine sieve Adj Closed (Finset.range (h + 1)) h hpar
      (fun E hEW hjE hEadj => hclosed E (fun e he => by
        have := Finset.mem_range.mp (hEW he)
        have : e ≠ h := fun hh => hjE (hh ▸ he)
        omega) hEadj)
      _ ((Finset.range (h + 1)).filter (· % 2 = h % 2))
      ((Finset.range h).filter (· % 2 ≠ h % 2)) rfl ?_ (Finset.filter_subset _ _) ?_ ?_ ?_ ?_
    · simp
    · refine hclosed _ (fun e he => Finset.mem_range.mp (Finset.mem_filter.mp he).1) ?_
      intro a b hab
      have := hAdjcol a b hab
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro a b hab
      have := hAdjcol a b hab
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro e he e' he' hee' hno
      simp only [Finset.mem_filter, Finset.mem_range] at he he'
      have he2 : e' = e + 2 := by
        by_contra hne
        have hmem : e + 2 ∈ (Finset.range (h + 1)).filter (· % 2 = h % 2) := by
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        exact hno (e + 2) hmem ⟨by omega, by omega⟩
      refine bpar_ne_of_unique _ (f := e + 1) ?_ (by omega) (by omega) ?_
      · simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro x hx hex hxe
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        omega
  have hnoleaf : ∀ p ∈ M, dep p.1 < h ∧ dep p.2 < h := by
    intro p hp
    obtain ⟨h1, h2, hpair⟩ := struct_bas L hM hp
    have hle := hcol p hp
    by_contra hcon
    have hboth : dep p.1 = h ∧ dep p.2 = h := by
      rcases Nat.lt_or_ge (dep p.1) h with ha | ha
      · have hb : dep p.2 = h := by omega
        exact ⟨hleaf _ ⟨p, hp, Or.inr ⟨rfl, hb⟩⟩, hb⟩
      · have ha' : dep p.1 = h := by omega
        exact ⟨ha', hleaf _ ⟨p, hp, Or.inl ⟨ha', rfl⟩⟩⟩
    rw [L.leaf _ h1 hboth.1, L.leaf _ h2 hboth.2] at hpair
    exact not_allowedPair_leafBase h hpair
  have hAdjlt : ∀ a b, Adj a b → a % 2 = b % 2 ∧ a < h ∧ b < h := by
    rintro a b ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(hcol p hp).1, hnoleaf p hp⟩
    · exact ⟨(hcol p hp).1.symm, (hnoleaf p hp).2, (hnoleaf p hp).1⟩
  -- the second sieve: positions of each depth `j < h` stay at depth `j`
  have hsame : ∀ j < h, ∀ b, Adj j b → b = j := by
    intro j hj
    refine sieve Adj Closed (Finset.range h) j hpar
      (fun E hEW _ hEadj => hclosed E (fun e he => Finset.mem_range.mp (hEW he)) hEadj)
      _ ((Finset.range h).filter (· % 2 = j % 2))
      ((Finset.range h).filter (· % 2 ≠ j % 2)) rfl ?_ (Finset.filter_subset _ _) ?_ ?_ ?_ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, rfl⟩
    · refine hclosed _ (fun e he => Finset.mem_range.mp (Finset.mem_filter.mp he).1) ?_
      intro a b hab
      have := hAdjlt a b hab
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro a b hab
      have := hAdjlt a b hab
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro e he e' he' hee' hno
      simp only [Finset.mem_filter, Finset.mem_range] at he he'
      have he2 : e' = e + 2 := by
        by_contra hne
        have hmem : e + 2 ∈ (Finset.range h).filter (· % 2 = j % 2) := by
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        exact hno (e + 2) hmem ⟨by omega, by omega⟩
      refine bpar_ne_of_unique _ (f := e + 1) ?_ (by omega) (by omega) ?_
      · simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro x hx hex hxe
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        omega
  refine ⟨fun p hp => ⟨(hsame _ (hnoleaf p hp).1 _ (hAdj p hp)).symm, (hnoleaf p hp).1⟩, ?_⟩
  intro t ht htlt
  refine paired_of_closed L hM hc (Finset.range h) (fun e he => Finset.mem_range.mp he) ?_ t ht
    (Finset.mem_range.mpr htlt)
  intro p hp
  simp only [Finset.mem_range]
  exact ⟨fun _ => (hnoleaf p hp).2, fun _ => (hnoleaf p hp).1⟩

end Core

/-! ### Labelled trees satisfying the depth conditions -/

section Labels

/- `l` is a base pair `AU`/`UA` at even depth `d` and `GC`/`CG` at odd depth. -/
private def IsPairLabel (d : ℕ) (l : Base × Option Base) : Prop :=
  if d % 2 = 0 then l = (.A, some .U) ∨ l = (.U, some .A)
  else l = (.G, some .C) ∨ l = (.C, some .G)

/- `A` and `G`, the first bases of the forward pairs `AU` and `GC`. -/
private def IsOpener (b : Base) : Prop := b = .A ∨ b = .G

/- The conditions at a vertex of depth `d` with label `l` whose children carry the labels `ls`:
depth at most `h`; a base pair of the alphabet of its depth below `h`; the unpaired base, and no
children, at depth `h`; and, at depth at most `h - 2`, at most two children, a forward pair before a
reverse pair when there are two. -/
private def LocalOK (h : ℕ) (l : Base × Option Base) (ls : List (Base × Option Base)) (d : ℕ) :
    Prop :=
  d ≤ h ∧ (d < h → IsPairLabel d l) ∧ (d = h → l = (leafBase h, none) ∧ ls = []) ∧
    (d + 2 ≤ h → ls.length ≤ 2 ∧ ∀ l₁ l₂, ls = [l₁, l₂] → IsOpener l₁.1 ∧ ¬ IsOpener l₂.1)

private def okStep (h : ℕ) (l : Base × Option Base)
    (cs : List ((Base × Option Base) × (ℕ → Prop))) : (Base × Option Base) × (ℕ → Prop) :=
  (l, fun d => LocalOK h l (cs.map Prod.fst) d ∧ ∀ c ∈ cs, c.2 (d + 1))

/- Every vertex of the labelled tree `t`, whose root has depth `d`, satisfies `LocalOK h`. -/
private def OK (h : ℕ) (t : EulerTourTree.Tree (Base × Option Base)) (d : ℕ) : Prop :=
  (foldTree (okStep h) t).2 d

private theorem foldTree_okStep_fst (h : ℕ) (t : EulerTourTree.Tree (Base × Option Base)) :
    (foldTree (okStep h) t).1 = t.root := by
  cases t with
  | node l cs => rw [foldTree_node]; rfl

private theorem OK_node (h : ℕ) (l : Base × Option Base)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ) :
    OK h (.node l cs) d ↔
      LocalOK h l (cs.map EulerTourTree.Tree.root) d ∧ ∀ c ∈ cs, OK h c (d + 1) := by
  have hfst : (Prod.fst ∘ foldTree (okStep h)) = EulerTourTree.Tree.root :=
    funext fun c => foldTree_okStep_fst h c
  unfold OK
  rw [foldTree_node]
  simp only [okStep, List.map_map, hfst, List.forall_mem_map]

private theorem pairLabel_facts {d : ℕ} {l : Base × Option Base} (hl : IsPairLabel d l) :
    ∃ y, l.2 = some y ∧ color l.1 = d % 2 ∧ color y = d % 2 ∧ mustPair l.1 ≠ mustPair y ∧
      allowedPair false l.1 y ∧ (IsOpener l.1 ↔ ¬ IsOpener y) := by
  unfold IsPairLabel at hl
  split_ifs at hl with hd <;> rcases hl with rfl | rfl <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [color, mustPair, allowedPair, IsOpener] <;> omega

private theorem OK_root_facts {h : ℕ} {l : Base × Option Base}
    {cs : List (EulerTourTree.Tree (Base × Option Base))} {d : ℕ}
    (hok : OK h (.node l cs) d) :
    (d < h ∧ ∃ y, l.2 = some y ∧ color l.1 = d % 2 ∧ color y = d % 2 ∧
        mustPair l.1 ≠ mustPair y ∧ allowedPair false l.1 y ∧ (IsOpener l.1 ↔ ¬ IsOpener y)) ∨
      (d = h ∧ l = (leafBase h, none) ∧ cs = []) := by
  obtain ⟨⟨hdh, hpair, hleaf, _⟩, _⟩ := (OK_node h l cs d).mp hok
  rcases Nat.lt_or_ge d h with hlt | hge
  · exact Or.inl ⟨hlt, pairLabel_facts (hpair hlt)⟩
  · have hd : d = h := by omega
    obtain ⟨hl, hls⟩ := hleaf hd
    exact Or.inr ⟨hd, hl, List.map_eq_nil_iff.mp hls⟩

/- The positions of a subtree satisfying the conditions: depth between `d` and `h`, the alphabet
of the depth, and the unpaired base at depth `h`. -/
private theorem toks_facts (h : ℕ) (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d, OK h t d → ∀ x ∈ toks t d,
      d ≤ x.2 ∧ x.2 ≤ h ∧ color x.1 = x.2 % 2 ∧ (x.2 = h → x.1 = leafBase h) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d hok x hx
    have hroot := OK_root_facts hok
    obtain ⟨⟨hdh, _, _, _⟩, hcs⟩ := (OK_node h l cs d).mp hok
    rw [toks_node, List.cons_append] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨le_refl _, hdh, ?_, ?_⟩
      · rcases hroot with ⟨_, y, _, hc, _⟩ | ⟨rfl, rfl, _⟩
        · exact hc
        · exact color_leafBase _
      · intro hd
        rcases hroot with ⟨hlt, _⟩ | ⟨_, rfl, _⟩
        · have : d = h := hd
          omega
        · rfl
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨L', hL', hxL'⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL'
      have := ih c hc (d + 1) (hcs c hc) x hxL'
      exact ⟨by omega, this.2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [Option.mem_toList] at hy
      rcases hroot with ⟨hlt, y', hy', _, hc, _⟩ | ⟨_, rfl, _⟩
      · rw [hy] at hy'
        cases hy'
        exact ⟨le_refl _, hdh, hc, fun hd => absurd (show d = h from hd) (by omega)⟩
      · simp at hy

/- The number of positions of a list whose depth lies in `D`. -/
private def cnt (D : Finset ℕ) (v : List (Base × ℕ)) : ℕ :=
  v.countP (fun x => decide (x.2 ∈ D))

private theorem cnt_append (D : Finset ℕ) (u v : List (Base × ℕ)) :
    cnt D (u ++ v) = cnt D u + cnt D v := by
  simp [cnt, List.countP_append]

private theorem cnt_cons (D : Finset ℕ) (x : Base × ℕ) (v : List (Base × ℕ)) :
    cnt D (x :: v) = (if x.2 ∈ D then 1 else 0) + cnt D v := by
  simp only [cnt, List.countP_cons, decide_eq_true_eq]
  omega

private theorem cnt_nil (D : Finset ℕ) : cnt D [] = 0 := rfl

private theorem cnt_cons_mk (D : Finset ℕ) (b : Base) (e : ℕ) (v : List (Base × ℕ)) :
    cnt D ((b, e) :: v) = (if e ∈ D then 1 else 0) + cnt D v :=
  cnt_cons D (b, e) v

private theorem card_filter_Ico_succ (D : Finset ℕ) {d X : ℕ} (hdX : d < X) :
    (D.filter (fun e => d ≤ e ∧ e < X)).card =
      (if d ∈ D then 1 else 0) + (D.filter (fun e => d + 1 ≤ e ∧ e < X)).card := by
  split_ifs with hd
  · have hnot : d ∉ D.filter (fun e => d + 1 ≤ e ∧ e < X) := by
      intro hm
      have := (Finset.mem_filter.mp hm).2
      omega
    rw [add_comm, ← Finset.card_insert_of_notMem hnot]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, h1, h2⟩
      by_cases hed : e = d
      · exact Or.inl hed
      · exact Or.inr ⟨he, by omega, h2⟩
    · rintro (rfl | ⟨he, h1, h2⟩)
      · exact ⟨hd, le_refl _, hdX⟩
      · exact ⟨he, by omega, h2⟩
  · rw [zero_add]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, h1, h2⟩
      refine ⟨he, ?_, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with hde | hde
      · subst hde
        exact absurd he hd
      · omega
    · rintro ⟨he, h1, h2⟩
      exact ⟨he, by omega, h2⟩

private theorem card_filter_Ico_self (D : Finset ℕ) (d : ℕ) :
    (D.filter (fun e => d ≤ e ∧ e < d)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  omega

private theorem forest_even (D : Finset ℕ)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ)
    (heven : ∀ c ∈ cs, cnt D (toks c d) % 2 = 0) :
    cnt D (cs.map fun c => toks c d).flatten % 2 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ihcs =>
    rw [List.map_cons, List.flatten_cons, cnt_append]
    have h1 := heven c List.mem_cons_self
    have h2 := ihcs fun c' hc' => heven c' (List.mem_cons_of_mem _ hc')
    omega

private theorem forest_par (D : Finset ℕ)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ)
    (htree : ∀ c ∈ cs, ∀ p x q, toks c d = p ++ x :: q → x.2 ∉ D →
      cnt D p % 2 = (D.filter (fun e => d ≤ e ∧ e < x.2)).card % 2)
    (heven : ∀ c ∈ cs, cnt D (toks c d) % 2 = 0) :
    ∀ p x q, (cs.map fun c => toks c d).flatten = p ++ x :: q → x.2 ∉ D →
      cnt D p % 2 = (D.filter (fun e => d ≤ e ∧ e < x.2)).card % 2 := by
  induction cs with
  | nil => intro p x q hpq; simp at hpq
  | cons c cs ihcs =>
    intro p x q hpq hx
    have ih' := ihcs (fun c' hc' => htree c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => heven c' (List.mem_cons_of_mem _ hc'))
    rw [List.map_cons, List.flatten_cons] at hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨as, hp, hrest⟩ | ⟨bs, hc, hxq⟩
    · rw [hp, cnt_append]
      have := ih' as x q hrest hx
      have := heven c List.mem_cons_self
      omega
    · cases bs with
      | nil =>
        rw [List.append_nil] at hc
        rw [List.nil_append] at hxq
        have h0 := ih' [] x q hxq.symm hx
        rw [cnt_nil] at h0
        rw [← hc]
        have := heven c List.mem_cons_self
        omega
      | cons b bs =>
        rw [List.cons_append, List.cons.injEq] at hxq
        obtain ⟨rfl, _⟩ := hxq
        exact htree c List.mem_cons_self p x bs hc hx

/- The parity of the positions of a set `D` of depths below `h` in a subtree: even in total, and,
before a position of depth `e ∉ D`, the parity of the number of elements of `D` in `[d, e)`. -/
private theorem toks_par (h : ℕ) (D : Finset ℕ) (hD : ∀ e ∈ D, e < h)
    (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d, OK h t d → cnt D (toks t d) % 2 = 0 ∧
      ∀ p x q, toks t d = p ++ x :: q → x.2 ∉ D →
        cnt D p % 2 = (D.filter (fun e => d ≤ e ∧ e < x.2)).card % 2 := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d hok
    have hroot := OK_root_facts hok
    obtain ⟨_, hcs⟩ := (OK_node h l cs d).mp hok
    have hev : ∀ c ∈ cs, cnt D (toks c (d + 1)) % 2 = 0 :=
      fun c hc => (ih c hc (d + 1) (hcs c hc)).1
    have htr := fun c hc => (ih c hc (d + 1) (hcs c hc)).2
    have hF := forest_even D cs (d + 1) hev
    have hFp := forest_par D cs (d + 1) htr hev
    rw [toks_node, List.cons_append]
    -- the depth of every position after the root's first one, outside the children, is `d`
    have hY : ∀ y ∈ l.2.toList.map (fun y => (y, d)), y.2 = d := by
      intro y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      rfl
    have hYc : ∀ v, (∀ y ∈ v, y.2 = d) → d ∉ D → cnt D v = 0 := by
      intro v hv hd
      simp only [cnt, List.countP_eq_zero, decide_eq_true_eq]
      intro y hy hyD
      exact hd (hv y hy ▸ hyD)
    constructor
    · rw [cnt_cons_mk, cnt_append]
      rcases hroot with ⟨_, y, hy, _⟩ | ⟨hd, rfl, rfl⟩
      · rw [hy]
        simp only [Option.toList_some, List.map_cons, List.map_nil, cnt_cons_mk, cnt_nil]
        split_ifs <;> omega
      · have hdD : d ∉ D := fun hm => absurd (hD d hm) (by omega)
        simp [hdD, cnt_nil]
    · intro p x q hpq hx
      rcases List.cons_eq_append_iff.mp hpq with ⟨rfl, hxq⟩ | ⟨p', rfl, hrest⟩
      · rw [List.cons.injEq] at hxq
        obtain ⟨rfl, _⟩ := hxq
        rw [cnt_nil, card_filter_Ico_self]
      · rw [cnt_cons_mk]
        rcases List.append_eq_append_iff.mp hrest with ⟨as, hp', hYeq⟩ | ⟨bs, hFeq, hxq⟩
        · -- `x` is the root's second position
          have hxY : x ∈ l.2.toList.map (fun y => (y, d)) := by rw [hYeq]; simp
          have hxd := hY x hxY
          have hdD : d ∉ D := hxd ▸ hx
          have has : cnt D as = 0 :=
            hYc as (fun y hy => hY y (by rw [hYeq]; exact List.mem_append_left _ hy)) hdD
          rw [hp', cnt_append, has, hxd, card_filter_Ico_self, ite_eq_right hdD]
          omega
        · cases bs with
          | nil =>
            rw [List.append_nil] at hFeq
            rw [List.nil_append] at hxq
            have hxY : x ∈ l.2.toList.map (fun y => (y, d)) := by rw [← hxq]; simp
            have hxd := hY x hxY
            have hdD : d ∉ D := hxd ▸ hx
            rw [← hFeq, hxd, card_filter_Ico_self, ite_eq_right hdD]
            omega
          | cons b bs =>
            rw [List.cons_append, List.cons.injEq] at hxq
            obtain ⟨rfl, _⟩ := hxq
            have hxF : x ∈ (cs.map fun c => toks c (d + 1)).flatten := by
              rw [hFeq]; simp
            have hdx : d < x.2 := by
              obtain ⟨L', hL', hxL'⟩ := List.mem_flatten.mp hxF
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL'
              have := (toks_facts h c (d + 1) (hcs c hc) x hxL').1
              omega
            have := hFp p' x bs hFeq hx
            rw [card_filter_Ico_succ D hdx]
            split_ifs <;> omega

private theorem toks_count (h : ℕ) (E : Finset ℕ) (hE : ∀ e ∈ E, e < h)
    (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d, OK h t d →
      (toks t d).countP (fun x => decide (x.2 ∈ E ∧ mustPair x.1 = true)) =
        (toks t d).countP (fun x => decide (x.2 ∈ E ∧ mustPair x.1 = false)) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d hok
    have hroot := OK_root_facts hok
    obtain ⟨_, hcs⟩ := (OK_node h l cs d).mp hok
    rw [toks_node, List.cons_append, List.countP_cons, List.countP_cons, List.countP_append,
      List.countP_append, List.countP_flatten, List.countP_flatten, List.map_map, List.map_map]
    have hsum : (cs.map ((List.countP fun x => decide (x.2 ∈ E ∧ mustPair x.1 = true)) ∘
        fun c => toks c (d + 1))) =
        (cs.map ((List.countP fun x => decide (x.2 ∈ E ∧ mustPair x.1 = false)) ∘
          fun c => toks c (d + 1))) :=
      List.map_congr_left fun c hc => ih c hc (d + 1) (hcs c hc)
    rw [hsum]
    rcases hroot with ⟨_, y, hy, _, _, hne, _⟩ | ⟨hd, rfl, rfl⟩
    · rw [hy]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.countP_cons,
        List.countP_nil, decide_eq_true_eq]
      cases hm : mustPair l.1 <;> cases hm' : mustPair y <;> simp_all
    · have hdE : d ∉ E := fun hm => absurd (hE d hm) (by omega)
      simp [hdE]

end Labels

/-! ### The layout of a labelled tree -/

section TreeLayout

private theorem card_filter_range_eq_countP (w : List (Base × ℕ)) (P : Base × ℕ → Prop)
    [DecidablePred P] : ∀ t ≤ w.length,
      ((Finset.range t).filter (fun s => P (w.getD s (.A, 0)))).card =
        (w.take t).countP (fun x => decide (P x)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hlt : t < w.length := by omega
    have hg : w.getD t (.A, 0) = w[t] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [Finset.range_add_one, Finset.filter_insert, hg, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, List.countP_append,
      List.countP_singleton, ← ih (by omega)]
    by_cases hP : P w[t]
    · simp [hP]
    · simp [hP]

private theorem getElem?_mid {w pre v post : List (Base × ℕ)} (hw : w = pre ++ v ++ post)
    {i : ℕ} (hi : i < v.length) : w[pre.length + i]? = v[i]? := by
  rw [hw, List.append_assoc,
    List.getElem?_append_right (l₁ := pre) (i := pre.length + i) (by omega),
    Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

private theorem getD_eq_of_getElem? {w : List (Base × ℕ)} {s : ℕ} {x : Base × ℕ}
    (hx : w[s]? = some x) : w.getD s (.A, 0) = x := by
  rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]

/- The layout of a labelled tree satisfying the conditions with leaf depth `h`. -/
private theorem layout_of_OK (h : ℕ) (τ : EulerTourTree.Tree (Base × Option Base))
    (hok : OK h τ 0) :
    Layout (sequence τ) (fun t => ((toks τ 0).getD t (.A, 0)).1)
      (fun t => ((toks τ 0).getD t (.A, 0)).2) h := by
  set w := toks τ 0 with hw
  have hS : sequence τ = w.map Prod.fst := (map_fst_toks τ 0).symm
  have hlen : (sequence τ).length = w.length := by rw [hS, List.length_map]
  have hget : ∀ t (ht : t < w.length), w.getD t (.A, 0) = w[t] := fun t ht =>
    getD_eq_of_getElem? (List.getElem?_eq_getElem ht)
  have hfacts : ∀ t < w.length, 0 ≤ (w.getD t (.A, 0)).2 ∧ (w.getD t (.A, 0)).2 ≤ h ∧
      color (w.getD t (.A, 0)).1 = (w.getD t (.A, 0)).2 % 2 ∧
      ((w.getD t (.A, 0)).2 = h → (w.getD t (.A, 0)).1 = leafBase h) := by
    intro t ht
    rw [hget t ht]
    exact toks_facts h τ 0 hok _ (List.getElem_mem ht)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hlen] at ht
    change (sequence τ)[t]? = some (w.getD t (.A, 0)).1
    rw [hS, List.getElem?_map, List.getElem?_eq_getElem ht, hget t ht]
    rfl
  · intro t ht
    rw [hlen] at ht
    exact (hfacts t ht).2.1
  · intro t ht
    rw [hlen] at ht
    exact (hfacts t ht).2.2.1
  · intro t ht
    rw [hlen] at ht
    exact (hfacts t ht).2.2.2
  · intro D hD t ht htD
    rw [hlen] at ht
    have hsplit : w = w.take t ++ w[t] :: w.drop (t + 1) := by
      rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
    have hpar := (toks_par h D hD τ 0 hok).2 (w.take t) w[t] (w.drop (t + 1)) hsplit
      (by rw [← hget t ht]; exact htD)
    have hbr := card_filter_range_eq_countP w (fun x => x.2 ∈ D) t (by omega)
    change ((Finset.range t).filter (fun s => (w.getD s (.A, 0)).2 ∈ D)).card % 2 =
      bpar D (w.getD t (.A, 0)).2
    rw [hbr]
    unfold bpar
    rw [hget t ht]
    have hfil : D.filter (fun e => 0 ≤ e ∧ e < w[t].2) = D.filter (· < w[t].2) := by
      ext e
      simp
    rw [← hfil]
    exact hpar
  · intro E hE
    rw [hlen]
    have h1 := card_filter_range_eq_countP w
      (fun x => x.2 ∈ E ∧ mustPair x.1 = true) w.length le_rfl
    have h2 := card_filter_range_eq_countP w
      (fun x => x.2 ∈ E ∧ mustPair x.1 = false) w.length le_rfl
    simp only [List.take_length] at h1 h2
    change ((Finset.range w.length).filter (fun t => (w.getD t (.A, 0)).2 ∈ E ∧
        mustPair (w.getD t (.A, 0)).1 = true)).card =
      ((Finset.range w.length).filter (fun t => (w.getD t (.A, 0)).2 ∈ E ∧
        mustPair (w.getD t (.A, 0)).1 = false)).card
    rw [h1, h2]
    exact toks_count h E hE τ 0 hok

/- Pairs `(i, j)`, `i < j`, no two sharing a position or crossing. -/
private def Nested (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 < p.2) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

private theorem nested_empty : Nested ∅ := ⟨by simp, by simp⟩

private theorem nested_union {P Q : Finset (ℕ × ℕ)} (hP : Nested P) (hQ : Nested Q) {m : ℕ}
    (hPm : ∀ p ∈ P, p.2 < m) (hQm : ∀ q ∈ Q, m ≤ q.1) : Nested (P ∪ Q) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact hP.1 p hp
    · exact hQ.1 p hp
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact hP.2 p hp q hq hpq
  · have := hP.1 p hp; have := hQ.1 q hq; have := hPm p hp; have := hQm q hq
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega
  · have := hQ.1 p hp; have := hP.1 q hq; have := hQm p hp; have := hPm q hq
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega
  · exact hQ.2 p hp q hq hpq

private theorem nested_root {P : Finset (ℕ × ℕ)} (hP : Nested P) {k m : ℕ} (hkm : k < m)
    (hin : ∀ p ∈ P, k < p.1 ∧ p.2 < m) : Nested (P ∪ {(k, m)}) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact hP.1 p hp
    · rw [Finset.mem_singleton.mp hp]; exact hkm
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact hP.2 p hp q hq hpq
  · rw [Finset.mem_singleton.mp hq]
    have := hP.1 p hp; have := hin p hp
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only <;> omega
  · rw [Finset.mem_singleton.mp hp]
    have := hP.1 q hq; have := hin q hq
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only <;> omega
  · exact absurd ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm) hpq

/- The pairs of a tree whose positions start at `k` are nested pairs of positions in
`[k, k + numPositions t)`. -/
private theorem arcsFrom_facts (t : EulerTourTree.Tree Bool) :
    ∀ k, Nested (arcsFrom t k) ∧ ∀ p ∈ arcsFrom t k, k ≤ p.1 ∧ p.2 < k + numPositions t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    have hforest : ∀ (l : List (EulerTourTree.Tree Bool)), (∀ c ∈ l, ∀ k,
        Nested (arcsFrom c k) ∧ ∀ p ∈ arcsFrom c k, k ≤ p.1 ∧ p.2 < k + numPositions c) →
        ∀ k, Nested (arcsForest l k) ∧
          ∀ p ∈ arcsForest l k, k ≤ p.1 ∧ p.2 < k + (l.map numPositions).sum := by
      intro l
      induction l with
      | nil => intro _ k; exact ⟨nested_empty, by simp [arcsForest]⟩
      | cons c l ihl =>
        intro hl k
        have hc := hl c List.mem_cons_self k
        have hr := ihl (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (k + numPositions c)
        refine ⟨nested_union hc.1 hr.1 (m := k + numPositions c)
          (fun p hp => (hc.2 p hp).2) (fun q hq => (hr.2 q hq).1), ?_⟩
        intro p hp
        simp only [arcsForest] at hp
        rcases Finset.mem_union.mp hp with hp | hp
        · have := hc.2 p hp
          simp only [List.map_cons, List.sum_cons]
          omega
        · have := hr.2 p hp
          simp only [List.map_cons, List.sum_cons]
          omega
    intro k
    have hF := hforest cs ih (k + 1)
    rw [arcsFrom_node, numPositions_node]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
      refine ⟨hF.1, fun p hp => ?_⟩
      have := hF.2 p hp
      omega
    | true =>
      simp only [↓reduceIte]
      refine ⟨nested_root hF.1 (by omega) fun p hp => ?_, fun p hp => ?_⟩
      · have := hF.2 p hp
        omega
      · rcases Finset.mem_union.mp hp with hp | hp
        · have := hF.2 p hp
          omega
        · rw [Finset.mem_singleton.mp hp]
          simp only
          omega

private theorem forest_length (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ) :
    ((cs.map shape).map numPositions).sum = (cs.map fun c => toks c d).flatten.length := by
  rw [List.length_flatten, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => (length_toks c d).symm

end TreeLayout

/-! ### The pairs of a labelled tree and the forcing argument -/

section Forcing

private theorem toks_two_dot (l : Base × Option Base)
    (cs : List (EulerTourTree.Tree (Base × Option Base))) (d : ℕ) {y : Base}
    (hy : l.2 = some y) :
    toks (.node l cs) d = (l.1, d) :: ((cs.map fun c => toks c (d + 1)).flatten ++ [(y, d)]) := by
  rw [toks_node, hy]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append]

private theorem forest_depth {h : ℕ} {cs : List (EulerTourTree.Tree (Base × Option Base))}
    {d : ℕ} (hcs : ∀ c ∈ cs, OK h c (d + 1)) :
    ∀ x ∈ (cs.map fun c => toks c (d + 1)).flatten, d + 1 ≤ x.2 := by
  intro x hx
  obtain ⟨L', hL', hxL'⟩ := List.mem_flatten.mp hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL'
  exact (toks_facts h c (d + 1) (hcs c hc) x hxL').1

/- Reading the positions of a subtree with two dots at its root inside a list: its first and last
positions carry the root's bases at depth `d`, and those between them have larger depth. -/
private theorem read_two_dot {h : ℕ} {w pre post : List (Base × ℕ)} {l : Base × Option Base}
    {cs : List (EulerTourTree.Tree (Base × Option Base))} {d : ℕ} {y : Base}
    (hok : OK h (.node l cs) d) (hy : l.2 = some y)
    (hw : w = pre ++ toks (.node l cs) d ++ post) :
    2 ≤ (toks (.node l cs) d).length ∧ pre.length + (toks (.node l cs) d).length ≤ w.length ∧
      w[pre.length]? = some (l.1, d) ∧
      w[pre.length + (toks (.node l cs) d).length - 1]? = some (y, d) ∧
      ∀ s, pre.length < s → s < pre.length + (toks (.node l cs) d).length - 1 →
        ∃ x, w[s]? = some x ∧ d + 1 ≤ x.2 := by
  obtain ⟨_, hcs⟩ := (OK_node h l cs d).mp hok
  set F := (cs.map fun c => toks c (d + 1)).flatten with hF
  have ht := toks_two_dot l cs d hy
  rw [← hF] at ht
  have hlen : (toks (.node l cs) d).length = F.length + 1 + 1 := by
    rw [ht, List.length_cons, List.length_append, List.length_singleton]
  have hwl : w.length = pre.length + (toks (.node l cs) d).length + post.length := by
    rw [hw]; simp only [List.length_append]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have := getElem?_mid hw (i := 0) (by omega)
    rw [Nat.add_zero] at this
    rw [this, ht, List.getElem?_cons_zero]
  · have := getElem?_mid hw (i := F.length + 1) (by omega)
    rw [show pre.length + (toks (.node l cs) d).length - 1 = pre.length + (F.length + 1) by
      omega, this, ht, List.getElem?_cons_succ, List.getElem?_concat_length]
  · intro s hs1 hs2
    obtain ⟨i, rfl⟩ : ∃ i, s = pre.length + (i + 1) := ⟨s - pre.length - 1, by omega⟩
    have hi : i < F.length := by omega
    refine ⟨F[i], ?_, forest_depth hcs _ (List.getElem_mem hi)⟩
    rw [getElem?_mid hw (i := i + 1) (by omega), ht, List.getElem?_cons_succ,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem arcsForest_leaves {h : ℕ} :
    ∀ (cs : List (EulerTourTree.Tree (Base × Option Base))), (∀ c ∈ cs, OK h c h) →
      ∀ k, arcsForest (cs.map shape) k = ∅ := by
  intro cs
  induction cs with
  | nil => intro _ k; rfl
  | cons c cs ih =>
    intro hcs k
    obtain ⟨l, cs'⟩ := c
    rcases OK_root_facts (hcs _ List.mem_cons_self) with ⟨hlt, _⟩ | ⟨_, rfl, rfl⟩
    · omega
    rw [List.map_cons, arcsForest, ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)),
      shape_node, arcsFrom_node]
    simp [arcsForest]

/- A list split around the positions of each child of a vertex. -/
private theorem split_forest (pre post v : List (Base × ℕ)) (rest : List (List (Base × ℕ))) :
    pre ++ (v :: rest).flatten ++ post = pre ++ v ++ (rest.flatten ++ post) ∧
      pre ++ (v :: rest).flatten ++ post = (pre ++ v) ++ rest.flatten ++ post := by
  exact ⟨by simp, by simp⟩

/- Every pair of a labelled tree joins complementary bases at equal depth. -/
private theorem arcs_compl (h : ℕ) (w : List (Base × ℕ))
    (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d pre post, OK h t d → w = pre ++ toks t d ++ post →
      ∀ p ∈ arcsFrom (shape t) pre.length, ∃ x y e, w[p.1]? = some (x, e) ∧
        w[p.2]? = some (y, e) ∧ allowedPair false x y := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d pre post hok hw p hp
    obtain ⟨_, hcs⟩ := (OK_node h l cs d).mp hok
    rw [shape_node, arcsFrom_node] at hp
    -- the children
    have hforest : ∀ (ds : List (EulerTourTree.Tree (Base × Option Base))), (∀ c ∈ ds, c ∈ cs) →
        ∀ pre' post', w = pre' ++ (ds.map fun c => toks c (d + 1)).flatten ++ post' →
        ∀ p ∈ arcsForest (ds.map shape) pre'.length, ∃ x y e, w[p.1]? = some (x, e) ∧
          w[p.2]? = some (y, e) ∧ allowedPair false x y := by
      intro ds
      induction ds with
      | nil => intro _ pre' post' _ p hp; simp [arcsForest] at hp
      | cons c ds ihds =>
        intro hds pre' post' hw' p hp
        rw [List.map_cons, arcsForest] at hp
        rw [List.map_cons] at hw'
        obtain ⟨hw1, hw2⟩ := split_forest pre' post' (toks c (d + 1))
          (ds.map fun c => toks c (d + 1))
        rcases Finset.mem_union.mp hp with hp | hp
        · exact ih c (hds c List.mem_cons_self) (d + 1) pre' _
            (hcs c (hds c List.mem_cons_self)) (hw'.trans hw1) p hp
        · refine ihds (fun c' hc' => hds c' (List.mem_cons_of_mem _ hc')) (pre' ++ toks c (d + 1))
            post' (hw'.trans hw2) p ?_
          rw [List.length_append, length_toks]
          exact hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases OK_root_facts hok with ⟨_, y, hy, _⟩ | ⟨_, rfl, rfl⟩
      · have ht := toks_two_dot l cs d hy
        rw [ht] at hw
        refine hforest cs (fun c hc => hc) (pre ++ [(l.1, d)]) ([(y, d)] ++ post) ?_ p ?_
        · rw [hw]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        · rw [List.length_append, List.length_singleton]; exact hp
      · simp [arcsForest] at hp
    · rcases OK_root_facts hok with ⟨_, y, hy, _, _, _, hpair, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hy] at hp
        simp only [Option.isSome_some, ↓reduceIte, Finset.mem_singleton] at hp
        obtain ⟨_, _, h0, hlast, _⟩ := read_two_dot hok hy hw
        have hm : (toks (.node l cs) d).length =
            ((cs.map shape).map numPositions).sum + 1 + 1 := by
          rw [toks_two_dot l cs d hy, forest_length cs (d + 1), List.length_cons,
            List.length_append, List.length_singleton]
        rw [hp]
        refine ⟨l.1, y, d, h0, ?_, hpair⟩
        rw [show pre.length + 1 + ((cs.map shape).map numPositions).sum =
          pre.length + (toks (.node l cs) d).length - 1 by omega]
        exact hlast
      · simp at hp

end Forcing

/-! ### Counting the pairs, and forcing a maximum structure -/

section Forcing2

private theorem arcsForest_ge (cs : List (EulerTourTree.Tree Bool)) :
    ∀ k, ∀ p ∈ arcsForest cs k, k ≤ p.1 := by
  induction cs with
  | nil => intro k p hp; simp [arcsForest] at hp
  | cons c cs ih =>
    intro k p hp
    simp only [arcsForest] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ((arcsFrom_facts c k).2 p hp).1
    · have := ih _ p hp
      omega

private theorem mustPair_leafBase (h : ℕ) : mustPair (leafBase h) = false := by
  unfold leafBase; split_ifs <;> rfl

/- The pairs of a labelled tree are as many as its positions carrying `U` or `G`. -/
private theorem arcs_card (h : ℕ) (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d k, OK h t d →
      (arcsFrom (shape t) k).card = (toks t d).countP (fun x => mustPair x.1) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d k hok
    obtain ⟨_, hcs⟩ := (OK_node h l cs d).mp hok
    have hforest : ∀ (ds : List (EulerTourTree.Tree (Base × Option Base))),
        (∀ c ∈ ds, c ∈ cs) → ∀ k', (arcsForest (ds.map shape) k').card =
          (ds.map fun c => toks c (d + 1)).flatten.countP (fun x => mustPair x.1) := by
      intro ds
      induction ds with
      | nil => intro _ k'; simp [arcsForest]
      | cons c ds ihds =>
        intro hds k'
        have hc := hds c List.mem_cons_self
        rw [List.map_cons, arcsForest, List.map_cons, List.flatten_cons, List.countP_append,
          Finset.card_union_of_disjoint, ih c hc (d + 1) k' (hcs c hc),
          ihds (fun c' hc' => hds c' (List.mem_cons_of_mem _ hc'))]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := ((arcsFrom_facts (shape c) k').2 p hp1).2
        have := arcsForest_ge _ _ p hp2
        have := (arcsFrom_facts (shape c) k').1.1 p hp1
        omega
    rw [shape_node, arcsFrom_node, toks_node, List.cons_append, List.countP_cons,
      List.countP_append]
    rcases OK_root_facts hok with ⟨_, y, hy, _, _, hne, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hy]
      simp only [Option.isSome_some, ↓reduceIte, Option.toList_some, List.map_cons,
        List.map_nil, List.countP_cons, List.countP_nil]
      rw [Finset.card_union_of_disjoint, hforest cs (fun c hc => hc) (k + 1),
        Finset.card_singleton]
      · cases hm : mustPair l.1 <;> cases hm' : mustPair y <;> simp_all
      · rw [Finset.disjoint_singleton_right]
        intro hmem
        have := arcsForest_ge _ _ _ hmem
        simp at this
    · simp [arcsForest, mustPair_leafBase]

/- Positions `[k, k + m)` that no pair of `M` leaves. -/
private def IClosed (M : Finset (ℕ × ℕ)) (k m : ℕ) : Prop :=
  ∀ p ∈ M, (k ≤ p.1 ∧ p.1 < k + m) ↔ (k ≤ p.2 ∧ p.2 < k + m)

/- A structure on the bases of `w` whose pairs join positions of equal depth, pairing every
position of depth below `h`. -/
private structure ForceHyp (w : List (Base × ℕ)) (M : Finset (ℕ × ℕ)) (h : ℕ) : Prop where
  struct : IsStructure (allowedPair false) 0 (w.map Prod.fst) M
  same : ∀ p ∈ M, (w.getD p.1 (.A, 0)).2 = (w.getD p.2 (.A, 0)).2
  paired : ∀ t < w.length, (w.getD t (.A, 0)).2 < h → ∃ p ∈ M, p.1 = t ∨ p.2 = t

section

variable {w : List (Base × ℕ)} {M : Finset (ℕ × ℕ)} {h : ℕ}

private theorem force_get (H : ForceHyp w M h) {p : ℕ × ℕ} (hp : p ∈ M) :
    (∃ x, w[p.1]? = some x) ∧ ∃ x, w[p.2]? = some x := by
  obtain ⟨a, b, ha, hb, _⟩ := H.struct.compl p hp
  rw [List.getElem?_map] at ha hb
  obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨x', hx', _⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩

private theorem force_dep (H : ForceHyp w M h) {p : ℕ × ℕ} (hp : p ∈ M) {x x' : Base × ℕ}
    (hx : w[p.1]? = some x) (hx' : w[p.2]? = some x') : x.2 = x'.2 := by
  have := H.same p hp
  rwa [getD_eq_of_getElem? hx, getD_eq_of_getElem? hx'] at this

private theorem force_pair (H : ForceHyp w M h) {p : ℕ × ℕ} (hp : p ∈ M) {x x' : Base × ℕ}
    (hx : w[p.1]? = some x) (hx' : w[p.2]? = some x') : allowedPair false x.1 x'.1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := H.struct.compl p hp
  rw [List.getElem?_map, hx] at ha
  rw [List.getElem?_map, hx'] at hb
  have ha' : some x.1 = some a := ha
  have hb' : some x'.1 = some b := hb
  cases ha'
  cases hb'
  exact hab

private theorem force_paired (H : ForceHyp w M h) {s : ℕ} {x : Base × ℕ} (hx : w[s]? = some x)
    (hlt : x.2 < h) : ∃ p ∈ M, p.1 = s ∨ p.2 = s :=
  H.paired s (List.getElem?_eq_some_iff.mp hx).1 (by rw [getD_eq_of_getElem? hx]; exact hlt)

private theorem iclosed_of_arc (H : ForceHyp w M h) {a n : ℕ} (hn : 2 ≤ n)
    (hab : (a, a + n - 1) ∈ M) : IClosed M a n := by
  intro p hp
  by_cases hpe : p = (a, a + n - 1)
  · subst hpe
    constructor <;> intro _ <;> simp only <;> omega
  have hd := H.struct.disjoint p hp _ hab hpe
  have hin := struct_inside H.struct hab hp
  have hlt := struct_lt H.struct hp
  simp only at hd hin
  constructor
  · intro hh
    have := hin.mp ⟨by omega, by omega⟩
    omega
  · intro hh
    have := hin.mpr ⟨by omega, by omega⟩
    omega

end

private theorem not_allowedPair_openers {a b : Base} (ha : IsOpener a) (hb : IsOpener b) :
    ¬ allowedPair false a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [allowedPair]

end Forcing2

/-! ### The forcing argument -/

section Forcing3

/- **Forcing.** A structure that pairs positions of equal depth, pairs every position of depth
below `h`, and does not leave the positions of a subtree contains the pairs of that subtree. -/
private theorem force (h : ℕ) (w : List (Base × ℕ)) (M : Finset (ℕ × ℕ)) (H : ForceHyp w M h)
    (t : EulerTourTree.Tree (Base × Option Base)) :
    ∀ d pre post, OK h t d → w = pre ++ toks t d ++ post →
      IClosed M pre.length (toks t d).length → arcsFrom (shape t) pre.length ⊆ M := by
  induction t using EulerTourTree.Tree.children_ind with
  | node l cs ih =>
    intro d pre post hok hw hcl
    obtain ⟨⟨_, _, _, hfloral⟩, hcs⟩ := (OK_node h l cs d).mp hok
    rw [shape_node, arcsFrom_node]
    rcases OK_root_facts hok with ⟨hlt, y, hy, _⟩ | ⟨_, rfl, rfl⟩
    swap
    · simp [arcsForest]
    rw [hy]
    simp only [Option.isSome_some, ↓reduceIte]
    obtain ⟨h2m, hkm, h0, hlast, hint⟩ := read_two_dot hok hy hw
    set k := pre.length with hk
    set m := (toks (.node l cs) d).length with hm
    have hsum' : ((cs.map shape).map numPositions).sum + 1 + 1 = m := by
      rw [hm, toks_two_dot l cs d hy, forest_length cs (d + 1), List.length_cons,
        List.length_append, List.length_singleton]
    have hsum : ((cs.map shape).map numPositions).sum = m - 2 := by omega
    -- the root's two positions pair with each other
    have hroot : (k, k + m - 1) ∈ M := by
      obtain ⟨p, hp, hpk⟩ := force_paired H h0 hlt
      have hlt' := struct_lt H.struct hp
      have hc := hcl p hp
      obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := force_get H hp
      have hd12 := force_dep H hp hx1 hx2
      rcases hpk with hpk | hpk
      · have h2 := hc.mp ⟨by omega, by omega⟩
        rw [hpk, h0] at hx1
        cases hx1
        have hp2 : p.2 = k + m - 1 := by
          by_contra hne
          obtain ⟨x, hx, hdx⟩ := hint p.2 (by omega) (by omega)
          rw [hx2] at hx
          cases hx
          simp only at hd12
          omega
        have hpe : p = (k, k + m - 1) := Prod.ext hpk hp2
        rw [← hpe]
        exact hp
      · have h1 := hc.mpr ⟨by omega, by omega⟩
        omega
    -- no pair leaves the positions strictly between them
    have hint_cl : IClosed M (k + 1) (m - 2) := by
      intro p hp
      have hin := struct_inside H.struct hroot hp
      simp only at hin
      constructor
      · intro hh
        have := hin.mp ⟨by omega, by omega⟩
        omega
      · intro hh
        have := hin.mpr ⟨by omega, by omega⟩
        omega
    have hwF : w = (pre ++ [(l.1, d)]) ++ (cs.map fun c => toks c (d + 1)).flatten ++
        ([(y, d)] ++ post) := by
      rw [hw, toks_two_dot l cs d hy]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hpre1 : (pre ++ [(l.1, d)]).length = k + 1 := by
      rw [List.length_append, List.length_singleton, hk]
    refine Finset.union_subset ?_ ?_
    swap
    · rw [Finset.singleton_subset_iff, hsum, show k + 1 + (m - 2) = k + m - 1 by omega]
      exact hroot
    by_cases hd1 : d + 1 = h
    · rw [arcsForest_leaves cs (fun c hc => by have := hcs c hc; rwa [hd1] at this)]
      exact Finset.empty_subset _
    obtain ⟨hlen2, horient⟩ := hfloral (by omega)
    rw [List.length_map] at hlen2
    obtain _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩ := cs
    · simp [arcsForest]
    · -- one child
      have hw1 : w = (pre ++ [(l.1, d)]) ++ toks c1 (d + 1) ++ ([(y, d)] ++ post) := by
        rw [hwF]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
      have hn : (toks c1 (d + 1)).length = m - 2 := by
        have := hsum
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] at this
        rw [length_toks]
        exact this
      have := ih c1 List.mem_cons_self (d + 1) (pre ++ [(l.1, d)]) _ (hcs c1 List.mem_cons_self)
        hw1 (by rw [hpre1, hn]; exact hint_cl)
      rw [hpre1] at this
      simp only [List.map_cons, List.map_nil, arcsForest, Finset.union_empty]
      exact this
    · -- two children: a forward pair, then a reverse pair
      obtain ⟨l1, cs1⟩ := c1
      obtain ⟨l2, cs2⟩ := c2
      have hok1 := hcs _ List.mem_cons_self
      have hok2 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hop1, hop2⟩ := horient l1 l2 rfl
      rcases OK_root_facts hok1 with ⟨_, y1, hy1, _, _, _, _, hiff1⟩ | ⟨hh, _⟩
      swap
      · omega
      rcases OK_root_facts hok2 with ⟨_, y2, hy2, _, _, _, _, hiff2⟩ | ⟨hh, _⟩
      swap
      · omega
      have hopy2 : IsOpener y2 := by
        by_contra hno
        exact hop2 (hiff2.mpr hno)
      have hmn : m = (toks (.node l1 cs1) (d + 1)).length +
          (toks (.node l2 cs2) (d + 1)).length + 2 := by
        have := hsum
        rw [length_toks, length_toks]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] at this
        omega
      have hw1 : w = (pre ++ [(l.1, d)]) ++ toks (.node l1 cs1) (d + 1) ++
          (toks (.node l2 cs2) (d + 1) ++ [(y, d)] ++ post) := by
        rw [hwF]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc]
      have hw2 : w = (pre ++ [(l.1, d)] ++ toks (.node l1 cs1) (d + 1)) ++
          toks (.node l2 cs2) (d + 1) ++ ([(y, d)] ++ post) := by
        rw [hwF]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc]
      have hpre2 : (pre ++ [(l.1, d)] ++ toks (.node l1 cs1) (d + 1)).length =
          k + 1 + (toks (.node l1 cs1) (d + 1)).length := by
        rw [List.length_append, hpre1]
      obtain ⟨h2n1, _, ha, hb, hint1⟩ := read_two_dot hok1 hy1 hw1
      obtain ⟨h2n2, _, ha2, hb2, hint2⟩ := read_two_dot hok2 hy2 hw2
      rw [hpre1] at ha hb hint1
      rw [hpre2] at ha2 hb2 hint2
      set n1 := (toks (.node l1 cs1) (d + 1)).length with hn1
      set n2 := (toks (.node l2 cs2) (d + 1)).length with hn2
      -- the first child's two positions pair with each other
      have hab : (k + 1, k + 1 + n1 - 1) ∈ M := by
        obtain ⟨p, hp, hpa⟩ := force_paired H ha (show d + 1 < h by omega)
        have hlt' := struct_lt H.struct hp
        have hc := hint_cl p hp
        obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := force_get H hp
        have hd12 := force_dep H hp hx1 hx2
        have hb12 := force_pair H hp hx1 hx2
        rcases hpa with hpa | hpa
        · have h2 := hc.mp ⟨by omega, by omega⟩
          rw [hpa, ha] at hx1
          cases hx1
          have hp2 : p.2 = k + 1 + n1 - 1 := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt2 | hgt2
            · obtain ⟨x, hx, hdx⟩ := hint1 p.2 (by omega) (by omega)
              rw [hx2] at hx
              cases hx
              simp only at hd12
              omega
            by_cases hpa2 : p.2 = k + 1 + n1
            · -- then the first child's second position could not pair
              obtain ⟨q, hq, hqb⟩ := force_paired H hb (show d + 1 < h by omega)
              have hin := struct_inside H.struct hp hq
              rw [hpa, hpa2] at hin
              have hltq := struct_lt H.struct hq
              obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := force_get H hq
              have hdz := force_dep H hq hz1 hz2
              rcases hqb with hqb | hqb
              · have := hin.mp ⟨by omega, by omega⟩
                omega
              · have := hin.mpr ⟨by omega, by omega⟩
                obtain ⟨x, hx, hdx⟩ := hint1 q.1 (by omega) (by omega)
                rw [hz1] at hx
                cases hx
                rw [hqb, hb] at hz2
                cases hz2
                simp only at hdz
                omega
            by_cases hpb2 : p.2 = k + 1 + n1 + n2 - 1
            · rw [hpb2, hb2] at hx2
              cases hx2
              exact not_allowedPair_openers hop1 hopy2 hb12
            · obtain ⟨x, hx, hdx⟩ := hint2 p.2 (by omega) (by omega)
              rw [hx2] at hx
              cases hx
              simp only at hd12
              omega
          have hpe : p = (k + 1, k + 1 + n1 - 1) := Prod.ext hpa hp2
          rw [← hpe]
          exact hp
        · have h1 := hc.mpr ⟨by omega, by omega⟩
          omega
      have hcl1 : IClosed M (k + 1) n1 := iclosed_of_arc H h2n1 hab
      have hcl2 : IClosed M (k + 1 + n1) n2 := by
        intro p hp
        have e1 := hint_cl p hp
        have e2 := hcl1 p hp
        constructor
        · intro hh
          have := e1.mp ⟨by omega, by omega⟩
          by_contra hne
          have := e2.mpr ⟨by omega, by omega⟩
          omega
        · intro hh
          have := e1.mpr ⟨by omega, by omega⟩
          by_contra hne
          have := e2.mp ⟨by omega, by omega⟩
          omega
      have hsub1 := ih _ List.mem_cons_self (d + 1) _ _ hok1 hw1 (by rw [hpre1]; exact hcl1)
      have hsub2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self) (d + 1) _ _ hok2 hw2
        (by rw [hpre2]; exact hcl2)
      rw [hpre1] at hsub1
      rw [hpre2] at hsub2
      simp only [List.map_cons, List.map_nil, arcsForest, Finset.union_empty]
      refine Finset.union_subset hsub1 ?_
      rw [← length_toks (.node l1 cs1) (d + 1)]
      exact hsub2
    · rw [List.length_cons, List.length_cons, List.length_cons] at hlen2
      omega

end Forcing3

/-! ### Designs of labelled trees satisfying the conditions -/

section Design

/- **A labelled tree satisfying the depth conditions is a design for its structure**, in both
models. -/
private theorem design_of_OK (h : ℕ) (τ : EulerTourTree.Tree (Base × Option Base))
    (hok : OK h τ 0) (wb : Bool) :
    IsDesignFor (allowedPair wb) (sequence τ) (arcs (shape τ)) := by
  have L := layout_of_OK h τ hok
  have hS : sequence τ = (toks τ 0).map Prod.fst := (map_fst_toks τ 0).symm
  have hlen : (sequence τ).length = (toks τ 0).length := by rw [hS, List.length_map]
  have hR : IsStructure (allowedPair false) 0 (sequence τ) (arcs (shape τ)) := by
    rw [arcs_eq_arcsFrom]
    obtain ⟨hnest, _⟩ := arcsFrom_facts (shape τ) 0
    refine ⟨fun p hp => by have := hnest.1 p hp; omega, fun p hp => ?_,
      fun p hp q hq hpq => (hnest.2 p hp q hq hpq).1, fun p hp q hq => ?_⟩
    · obtain ⟨x, y, e, hx, hy, hxy⟩ := arcs_compl h (toks τ 0) τ 0 [] [] hok (by simp) p hp
      refine ⟨x, y, ?_, ?_, hxy⟩
      · rw [hS, List.getElem?_map, hx]; rfl
      · rw [hS, List.getElem?_map, hy]; rfl
    · by_cases hpq : p = q
      · subst hpq
        have := hnest.1 p hp
        omega
      · exact (hnest.2 p hp q hq hpq).2
  have hRc : (arcs (shape τ)).card =
      (mustSet (sequence τ) (fun t => ((toks τ 0).getD t (.A, 0)).1)).card := by
    rw [arcs_eq_arcsFrom, arcs_card h τ 0 0 hok]
    unfold mustSet
    rw [hlen]
    have hbr := card_filter_range_eq_countP (toks τ 0) (fun x => mustPair x.1 = true)
      (toks τ 0).length le_rfl
    simp only [List.take_length] at hbr
    rw [hbr]
    simp
  intro P
  rw [isMaxArcSet_iff L wb hR hRc P]
  constructor
  · rintro ⟨hP, hc⟩
    obtain ⟨hsame, hpaired⟩ := core L hP hc
    have H : ForceHyp (toks τ 0) P h :=
      { struct := by rw [← hS]; exact hP
        same := fun p hp => (hsame p hp).1
        paired := fun t ht hlt => hpaired t (by rw [hlen]; exact ht) hlt }
    have hsub : arcs (shape τ) ⊆ P := by
      rw [arcs_eq_arcsFrom]
      refine force h (toks τ 0) P H τ 0 [] [] hok (by simp) ?_
      intro p hp
      obtain ⟨h1, h2, _⟩ := struct_bas L hP hp
      have hlt := struct_lt hP hp
      rw [hlen] at h1 h2
      simp only [List.length_nil, Nat.zero_le, true_and, Nat.zero_add]
      constructor <;> intro _ <;> omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, hRc])).symm
  · rintro rfl
    exact ⟨hR, hRc⟩

end Design

/-! ### Vertex data, heights and deleting the deepest vertices -/

section Bridge

variable {α : Type*}

/- The vertex data of a tree whose root has depth `d`. -/
private noncomputable def vd (t : EulerTourTree.Tree α) (d : ℕ) : List (ℕ × α × ℕ) :=
  foldTree (fun a (fs : List (ℕ → List (ℕ × α × ℕ))) d =>
    (d, a, fs.length) :: (fs.map fun f => f (d + 1)).flatten) t d

private theorem vertexData_eq (t : EulerTourTree.Tree α) : vertexData t = vd t 0 := rfl

private theorem vd_node (a : α) (cs : List (EulerTourTree.Tree α)) (d : ℕ) :
    vd (.node a cs) d = (d, a, cs.length) :: (cs.map fun c => vd c (d + 1)).flatten := by
  simp only [vd, foldTree_node, List.length_map, List.map_map, Function.comp_def]

private theorem mem_vd_node {a : α} {cs : List (EulerTourTree.Tree α)} {d : ℕ}
    {v : ℕ × α × ℕ} :
    v ∈ vd (.node a cs) d ↔ v = (d, a, cs.length) ∨ ∃ c ∈ cs, v ∈ vd c (d + 1) := by
  rw [vd_node, List.mem_cons, List.mem_flatten]
  constructor
  · rintro (h | ⟨L, hL, hv⟩)
    · exact Or.inl h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL
      exact Or.inr ⟨c, hc, hv⟩
  · rintro (h | ⟨c, hc, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hv⟩

private theorem vd_depth_ge (t : EulerTourTree.Tree α) : ∀ d, ∀ v ∈ vd t d, d ≤ v.1 := by
  induction t using EulerTourTree.Tree.children_ind with
  | node a cs ih =>
    intro d v hv
    rcases mem_vd_node.mp hv with rfl | ⟨c, hc, hv⟩
    · exact le_refl _
    · have := ih c hc (d + 1) v hv
      omega

/- A recursive height: `0` at a leaf, one more than the largest height of a child otherwise. -/
private noncomputable def ht : EulerTourTree.Tree α → ℕ :=
  foldTree fun _ (hs : List ℕ) => (hs.map (· + 1)).foldr max 0

private theorem ht_node (a : α) (cs : List (EulerTourTree.Tree α)) :
    ht (.node a cs) = (cs.map fun c => ht c + 1).foldr max 0 := by
  simp only [ht, foldTree_node, List.map_map, Function.comp_def]

private theorem foldr_max_init (l : List ℕ) (b : ℕ) :
    l.foldr max b = max (l.foldr max 0) b := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, ih]; omega

private theorem foldr_max_append (l r : List ℕ) :
    (l ++ r).foldr max 0 = max (l.foldr max 0) (r.foldr max 0) := by
  rw [List.foldr_append, foldr_max_init]

private theorem foldr_max_flatten (L : List (List ℕ)) :
    L.flatten.foldr max 0 = (L.map fun l => l.foldr max 0).foldr max 0 := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.flatten_cons, foldr_max_append, ih, List.map_cons, List.foldr_cons]

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx
      omega

private theorem foldr_max_map_add (l : List ℕ) (d : ℕ) :
    max d ((l.map fun x => d + x).foldr max 0) = d + l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    omega

private theorem foldr_max_map_min (l : List ℕ) (K : ℕ) :
    (l.map fun x => min x K).foldr max 0 = min (l.foldr max 0) K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    omega

/- The largest depth in the vertex data of a tree whose root has depth `d` is `d` plus its
recursive height. -/
private theorem foldr_max_vd (t : EulerTourTree.Tree α) :
    ∀ d, ((vd t d).map Prod.fst).foldr max 0 = d + ht t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node a cs ih =>
    intro d
    rw [vd_node, ht_node, List.map_cons, List.foldr_cons, List.map_flatten, foldr_max_flatten]
    simp only [List.map_map, Function.comp_def]
    have hcs : (cs.map fun x => ((vd x (d + 1)).map Prod.fst).foldr max 0) =
        (cs.map fun c => d + (ht c + 1)) :=
      List.map_congr_left fun c hc => by rw [ih c hc (d + 1)]; omega
    rw [hcs]
    have := foldr_max_map_add (cs.map fun c => ht c + 1) d
    simp only [List.map_map, Function.comp_def] at this
    exact this

private theorem height_eq_ht (t : EulerTourTree.Tree α) : height t = ht t := by
  rw [height, vertexData_eq, foldr_max_vd, Nat.zero_add]

private theorem le_height {t : EulerTourTree.Tree α} {v : ℕ × α × ℕ}
    (hv : v ∈ vertexData t) : v.1 ≤ height t :=
  le_foldr_max (List.mem_map.mpr ⟨v, hv, rfl⟩)

/- Deleting the vertices of depth at least `H` from a tree whose root has depth `d`. -/
private noncomputable def dm (H : ℕ) (t : EulerTourTree.Tree α) (d : ℕ) :
    EulerTourTree.Tree α :=
  foldTree (fun a (fs : List (ℕ → EulerTourTree.Tree α)) d =>
    .node a (if d + 1 < H then fs.map fun f => f (d + 1) else [])) t d

private theorem deleteMaxDepth_eq (t : EulerTourTree.Tree α) :
    deleteMaxDepth t = dm (height t) t 0 := rfl

private theorem dm_node (H : ℕ) (a : α) (cs : List (EulerTourTree.Tree α)) (d : ℕ) :
    dm H (.node a cs) d = .node a (if d + 1 < H then cs.map fun c => dm H c (d + 1) else []) := by
  simp only [dm, foldTree_node, List.map_map, Function.comp_def]

private theorem ht_dm (H : ℕ) (t : EulerTourTree.Tree α) :
    ∀ d, ht (dm H t d) = min (ht t) (H - 1 - d) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node a cs ih =>
    intro d
    rw [dm_node, ht_node, ht_node]
    split_ifs with hd
    · rw [List.map_map]
      have hcs : (cs.map ((fun c => ht c + 1) ∘ fun c => dm H c (d + 1))) =
          (cs.map fun c => ht c + 1).map fun x => min x (H - 1 - d) := by
        rw [List.map_map]
        refine List.map_congr_left fun c hc => ?_
        simp only [Function.comp_apply]
        rw [ih c hc (d + 1)]
        omega
      rw [hcs, foldr_max_map_min]
    · simp only [List.map_nil, List.foldr_nil]
      omega

/- Vertices of depth below `H - 1` keep their data when the vertices of depth at least `H` are
deleted. -/
private theorem vd_dm_of (H : ℕ) (t : EulerTourTree.Tree α) :
    ∀ d, ∀ v ∈ vd t d, v.1 + 1 < H → v ∈ vd (dm H t d) d := by
  induction t using EulerTourTree.Tree.children_ind with
  | node a cs ih =>
    intro d v hv hvH
    rw [dm_node]
    rcases mem_vd_node.mp hv with rfl | ⟨c, hc, hv⟩
    · have hvH' : d + 1 < H := hvH
      rw [ite_eq_left hvH']
      exact mem_vd_node.mpr (Or.inl (by simp))
    · have hd := vd_depth_ge c (d + 1) v hv
      rw [ite_eq_left (show d + 1 < H by omega)]
      refine mem_vd_node.mpr (Or.inr ⟨dm H c (d + 1), List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩)
      exact ih c hc (d + 1) v hv hvH

/- The vertices left after deleting those of depth at least `H` come from vertices of the tree,
with their children kept below depth `H - 1`. -/
private theorem vd_dm_inv (H : ℕ) (t : EulerTourTree.Tree α) :
    ∀ d, ∀ v ∈ vd (dm H t d) d, v.1 ≤ max d (H - 1) ∧
      ∃ k, (v.1, v.2.1, k) ∈ vd t d ∧ v.2.2 = if v.1 + 1 < H then k else 0 := by
  induction t using EulerTourTree.Tree.children_ind with
  | node a cs ih =>
    intro d v hv
    rw [dm_node] at hv
    rcases mem_vd_node.mp hv with rfl | ⟨c', hc', hv⟩
    · refine ⟨le_max_left _ _, cs.length, mem_vd_node.mpr (Or.inl rfl), ?_⟩
      simp only
      split_ifs <;> simp
    · split_ifs at hc' with hd
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨hle, k, hk, hv2⟩ := ih c hc (d + 1) v hv
        refine ⟨by omega, k, mem_vd_node.mpr (Or.inr ⟨c, hc, hk⟩), hv2⟩
      · simp at hc'

end Bridge

/-! ### The natural labelling of a perfect tree -/

section Natural

private theorem vd_forall_node {α : Type*} {P : ℕ × α × ℕ → Prop} {a : α}
    {cs : List (EulerTourTree.Tree α)} {d : ℕ} :
    (∀ v ∈ vd (.node a cs) d, P v) ↔ P (d, a, cs.length) ∧ ∀ c ∈ cs, ∀ v ∈ vd c (d + 1), P v := by
  constructor
  · intro hP
    exact ⟨hP _ (mem_vd_node.mpr (Or.inl rfl)),
      fun c hc v hv => hP v (mem_vd_node.mpr (Or.inr ⟨c, hc, hv⟩))⟩
  · rintro ⟨h0, hcs⟩ v hv
    rcases mem_vd_node.mp hv with rfl | ⟨c, hc, hv⟩
    · exact h0
    · exact hcs c hc v hv

/- Every vertex at depth `e` has one dot exactly when `e = H`, and no vertex is deeper than
`H`. -/
private def PU (H : ℕ) (t : EulerTourTree.Tree Bool) (d : ℕ) : Prop :=
  ∀ v ∈ vd t d, (v.2.1 = false ↔ v.1 = H) ∧ v.1 ≤ H

/- Every vertex at depth at most `H - 2` has exactly two children. -/
private def PF (H : ℕ) (t : EulerTourTree.Tree Bool) (d : ℕ) : Prop :=
  ∀ v ∈ vd t d, v.1 + 2 ≤ H → v.2.2 = 2

private theorem PU_leaf {H : ℕ} {t : EulerTourTree.Tree Bool} (hPU : PU H t H) :
    t = .node false [] := by
  obtain ⟨b, cs⟩ := t
  obtain ⟨⟨hb, _⟩, hcs⟩ := vd_forall_node.mp hPU
  have hbf : b = false := hb.mpr rfl
  cases cs with
  | nil => rw [hbf]
  | cons c cs =>
    obtain ⟨c', cs'⟩ := c
    have h' : H + 1 ≤ H := (hcs _ List.mem_cons_self _ (mem_vd_node.mpr (Or.inl rfl))).2
    omega

private theorem naturalLabel_leaf (H i : ℕ) : naturalLabel H H i = (leafBase H, none) := by
  unfold naturalLabel leafBase
  rw [ite_eq_left rfl]
  by_cases hev : Even H
  · rw [ite_eq_left hev, ite_eq_left (Nat.even_iff.mp hev)]
  · rw [ite_eq_right hev, ite_eq_right (fun h => hev (Nat.even_iff.mpr h))]

private theorem naturalLabel_pair {H e i : ℕ} (he : e ≠ H) :
    IsPairLabel e (naturalLabel H e i) := by
  unfold IsPairLabel naturalLabel
  rw [ite_eq_right he]
  by_cases hev : Even e
  · rw [ite_eq_left (Nat.even_iff.mp hev), ite_eq_left hev]
    split_ifs <;> simp
  · rw [ite_eq_right (fun h => hev (Nat.even_iff.mpr h)), ite_eq_right hev]
    split_ifs <;> simp

private theorem naturalLabel_opener {H e i : ℕ} (he : e ≠ H) :
    IsOpener (naturalLabel H e i).1 ↔ Even i := by
  unfold naturalLabel IsOpener
  rw [ite_eq_right he]
  split_ifs <;> simp_all

private noncomputable def nlStep (H : ℕ) (_ : Bool)
    (fs : List (ℕ → (ℕ → ℕ) → EulerTourTree.Tree (Base × Option Base) × (ℕ → ℕ))) (d : ℕ)
    (seen : ℕ → ℕ) : EulerTourTree.Tree (Base × Option Base) × (ℕ → ℕ) :=
  let r := fs.foldl (fun acc f => let x := f (d + 1) acc.2; (acc.1 ++ [x.1], x.2))
    ([], Function.update seen d (seen d + 1))
  (.node (naturalLabel H d (seen d)) r.1, r.2)

/- The natural labelling of a tree whose root has depth `d`, with `seen` counting the vertices
of each depth met so far. -/
private noncomputable def nl (H : ℕ) (t : EulerTourTree.Tree Bool) (d : ℕ) (s : ℕ → ℕ) :
    EulerTourTree.Tree (Base × Option Base) × (ℕ → ℕ) :=
  foldTree (nlStep H) t d s

private theorem naturalLabelling_eq (t : EulerTourTree.Tree Bool) :
    naturalLabelling t = (nl (height t) t 0 fun _ => 0).1 := rfl

private noncomputable def nlKids (H d : ℕ) : List (EulerTourTree.Tree Bool) →
    List (EulerTourTree.Tree (Base × Option Base)) × (ℕ → ℕ) →
    List (EulerTourTree.Tree (Base × Option Base)) × (ℕ → ℕ)
  | [], acc => acc
  | c :: cs, acc => nlKids H d cs (acc.1 ++ [(nl H c (d + 1) acc.2).1], (nl H c (d + 1) acc.2).2)

private theorem foldl_nlStep (H d : ℕ) (cs : List (EulerTourTree.Tree Bool)) :
    ∀ acc, (cs.map (foldTree (nlStep H))).foldl
      (fun acc f => (acc.1 ++ [(f (d + 1) acc.2).1], (f (d + 1) acc.2).2)) acc =
        nlKids H d cs acc := by
  induction cs with
  | nil => intro acc; rfl
  | cons c cs ih =>
    intro acc
    rw [List.map_cons, List.foldl_cons, ih]
    rfl

private theorem nl_node (H : ℕ) (b : Bool) (cs : List (EulerTourTree.Tree Bool)) (d : ℕ)
    (s : ℕ → ℕ) :
    nl H (.node b cs) d s =
      (.node (naturalLabel H d (s d)) (nlKids H d cs ([], Function.update s d (s d + 1))).1,
        (nlKids H d cs ([], Function.update s d (s d + 1))).2) := by
  unfold nl
  rw [foldTree_node]
  simp only [nlStep]
  rw [foldl_nlStep]

private theorem nlKids_leaves (H d : ℕ) (hd : d + 1 = H) :
    ∀ (cs : List (EulerTourTree.Tree Bool)), (∀ c ∈ cs, c = .node false []) →
      ∀ acc s, (nlKids H d cs (acc, s)).1 = acc ++ cs.map (fun _ => .node (leafBase H, none) []) ∧
        ∀ e < H, (nlKids H d cs (acc, s)).2 e = s e := by
  intro cs
  induction cs with
  | nil => intro _ acc s; simp [nlKids]
  | cons c cs ih =>
    intro hcs acc s
    have hc := hcs c List.mem_cons_self
    subst hc
    have hnl : nl H (.node false []) (d + 1) s =
        (.node (leafBase H, none) [], Function.update s (d + 1) (s (d + 1) + 1)) := by
      rw [nl_node, hd, naturalLabel_leaf]
      rfl
    simp only [nlKids]
    rw [hnl]
    obtain ⟨h1, h2⟩ := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) _ _
    refine ⟨by rw [h1]; simp, fun e he => ?_⟩
    rw [h2 e he]
    exact Function.update_of_ne (show e ≠ d + 1 by omega) _ _

/- The vertices of depth `e` with `d < e ≤ H - 1` already met are `2 ^ (e - d)` times as many as
those of depth `d`. -/
private def Inv (H d : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ e, d < e → e + 1 ≤ H → s e = 2 ^ (e - d) * s d

private theorem pow_sub_succ {e d : ℕ} (hde : d < e) : 2 ^ (e - d) = 2 ^ (e - (d + 1)) * 2 := by
  rw [← pow_succ]
  congr 1
  omega

/- **The natural labelling of a perfect tree.** It satisfies the depth conditions, has the tree as
its shape, labels the root by the count of its depth met so far, and adds `2 ^ (e - d)` to the count
of each depth `e` with `d ≤ e ≤ H - 1`. -/
private theorem nl_perfect (H : ℕ) (t : EulerTourTree.Tree Bool) :
    ∀ d s, PU H t d → PF H t d → Inv H d s →
      OK H (nl H t d s).1 d ∧ shape (nl H t d s).1 = t ∧
        (nl H t d s).1.root = naturalLabel H d (s d) ∧
        (∀ e < d, (nl H t d s).2 e = s e) ∧
        (∀ e, d ≤ e → e + 1 ≤ H → (nl H t d s).2 e = s e + 2 ^ (e - d)) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    intro d s hPU hPF hInv
    obtain ⟨⟨hb, hdH⟩, hcsPU⟩ := vd_forall_node.mp hPU
    obtain ⟨hlen, hcsPF⟩ := vd_forall_node.mp hPF
    have hb' : b = false ↔ d = H := hb
    have hdH' : d ≤ H := hdH
    have hlen' : d + 2 ≤ H → cs.length = 2 := hlen
    rw [nl_node]
    rcases Nat.lt_or_ge d H with hlt | hge
    swap
    · -- a leaf of depth `H`
      have hd : d = H := by omega
      have hbf : b = false := hb'.mpr hd
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c cs =>
          obtain ⟨c', cs'⟩ := c
          have h' : d + 1 ≤ H :=
            (hcsPU _ List.mem_cons_self _ (mem_vd_node.mpr (Or.inl rfl))).2
          omega
      subst hbf hcs
      refine ⟨?_, ?_, rfl, fun e he => ?_, fun e h1 h2 => absurd h2 (by omega)⟩
      · change OK H (.node (naturalLabel H d (s d)) []) d
        rw [OK_node, hd, naturalLabel_leaf]
        exact ⟨⟨le_refl _, fun h => absurd h (lt_irrefl _), fun _ => ⟨rfl, rfl⟩,
          fun h => absurd h (by omega)⟩, by simp⟩
      · change shape (.node (naturalLabel H d (s d)) []) = .node false []
        rw [shape_node, hd, naturalLabel_leaf]
        rfl
      · change Function.update s d (s d + 1) e = s e
        exact Function.update_of_ne (by omega) _ _
    have hbt : b = true := by
      cases b
      · exact absurd (hb'.mp rfl) (by omega)
      · rfl
    subst hbt
    have hpair := naturalLabel_pair (H := H) (i := s d) (show d ≠ H by omega)
    obtain ⟨y, hy, _⟩ := pairLabel_facts hpair
    by_cases hd1 : d + 1 = H
    · -- the children are leaves of depth `H`
      have hleaves : ∀ c ∈ cs, c = .node false [] := fun c hc =>
        PU_leaf (hd1 ▸ hcsPU c hc)
      obtain ⟨hk1, hk2⟩ := nlKids_leaves H d hd1 cs hleaves [] (Function.update s d (s d + 1))
      rw [List.nil_append] at hk1
      refine ⟨?_, ?_, rfl, fun e he => ?_, fun e h1 h2 => ?_⟩
      · change OK H (.node (naturalLabel H d (s d))
          (nlKids H d cs ([], Function.update s d (s d + 1))).1) d
        rw [OK_node, hk1]
        refine ⟨⟨by omega, fun _ => hpair, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩, fun c hc => ?_⟩
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
        rw [OK_node]
        exact ⟨⟨by omega, fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩,
          fun h => absurd h (by omega)⟩, by simp⟩
      · change shape (.node (naturalLabel H d (s d))
          (nlKids H d cs ([], Function.update s d (s d + 1))).1) = .node true cs
        rw [shape_node, hk1, hy]
        have hmap : (cs.map fun _ => (EulerTourTree.Tree.node (leafBase H, none) [] :
            EulerTourTree.Tree (Base × Option Base))).map shape = cs := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id cs]
          refine List.map_congr_left fun c hc => ?_
          rw [hleaves c hc]
          simp [shape_node]
        rw [hmap]
        rfl
      · change (nlKids H d cs ([], Function.update s d (s d + 1))).2 e = s e
        rw [hk2 e (by omega), Function.update_of_ne (show e ≠ d by omega)]
      · have he : e = d := by omega
        rw [he]
        change (nlKids H d cs ([], Function.update s d (s d + 1))).2 d = s d + 2 ^ (d - d)
        rw [hk2 d (by omega), Function.update_self, Nat.sub_self, pow_zero]
    · -- two children
      have hcs2 : cs.length = 2 := hlen' (by omega)
      obtain _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩ := cs
      · simp at hcs2
      · simp at hcs2
      swap
      · simp at hcs2
      have hPU1 := hcsPU c1 List.mem_cons_self
      have hPU2 := hcsPU c2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hPF1 := hcsPF c1 List.mem_cons_self
      have hPF2 := hcsPF c2 (List.mem_cons_of_mem _ List.mem_cons_self)
      set s1 := Function.update s d (s d + 1) with hs1
      have hs1d : s1 d = s d + 1 := by rw [hs1, Function.update_self]
      have hs1e : ∀ e, e ≠ d → s1 e = s e := fun e he => by
        rw [hs1, Function.update_of_ne he]
      have hsd1 : s (d + 1) = 2 * s d := by
        rw [hInv (d + 1) (by omega) (by omega), Nat.add_sub_cancel_left, pow_one]
      have hInv1 : Inv H (d + 1) s1 := by
        intro e he1 he2
        rw [hs1e e (by omega), hs1e (d + 1) (by omega), hInv e (by omega) he2, hsd1,
          pow_sub_succ (show d < e by omega)]
        ring
      obtain ⟨hok1, hsh1, hr1, hlo1, hhi1⟩ := ih c1 List.mem_cons_self (d + 1) s1 hPU1 hPF1 hInv1
      set s2 := (nl H c1 (d + 1) s1).2 with hs2
      have hInv2 : Inv H (d + 1) s2 := by
        intro e he1 he2
        rw [hhi1 e (by omega) he2, hhi1 (d + 1) le_rfl (by omega), hs1e e (by omega),
          hs1e (d + 1) (by omega), hInv e (by omega) he2, hsd1,
          pow_sub_succ (show d < e by omega), Nat.sub_self, pow_zero]
        ring
      obtain ⟨hok2, hsh2, hr2, hlo2, hhi2⟩ := ih c2 (List.mem_cons_of_mem _ List.mem_cons_self)
        (d + 1) s2 hPU2 hPF2 hInv2
      have hkids : nlKids H d [c1, c2] ([], s1) =
          ([(nl H c1 (d + 1) s1).1, (nl H c2 (d + 1) s2).1], (nl H c2 (d + 1) s2).2) := rfl
      refine ⟨?_, ?_, rfl, fun e he => ?_, fun e h1 h2 => ?_⟩
      · change OK H (.node (naturalLabel H d (s d)) (nlKids H d [c1, c2] ([], s1)).1) d
        rw [hkids, OK_node]
        refine ⟨⟨by omega, fun _ => hpair, fun h => absurd h (by omega),
          fun _ => ⟨by simp, ?_⟩⟩, ?_⟩
        · intro l₁ l₂ hl
          rw [List.map_cons, List.map_cons, List.map_nil] at hl
          have hl1 : (nl H c1 (d + 1) s1).1.root = l₁ := (List.cons.inj hl).1
          have hl2 : (nl H c2 (d + 1) s2).1.root = l₂ := (List.cons.inj (List.cons.inj hl).2).1
          have hne : d + 1 ≠ H := by omega
          rw [← hl1, ← hl2, hr1, hr2, naturalLabel_opener (H := H) (e := d + 1) hne,
            naturalLabel_opener (H := H) (e := d + 1) hne,
            hhi1 (d + 1) le_rfl (by omega), hs1e (d + 1) (by omega), hsd1, Nat.sub_self, pow_zero,
            Nat.even_iff, Nat.even_iff]
          omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hok1
          · rw [List.mem_singleton.mp hc]
            exact hok2
      · change shape (.node (naturalLabel H d (s d)) (nlKids H d [c1, c2] ([], s1)).1) =
          .node true [c1, c2]
        rw [hkids, shape_node, hy]
        simp only [Option.isSome_some, List.map_cons, List.map_nil, hsh1, hsh2]
      · change (nlKids H d [c1, c2] ([], s1)).2 e = s e
        rw [hkids]
        change (nl H c2 (d + 1) s2).2 e = s e
        rw [hlo2 e (by omega), hlo1 e (by omega), hs1e e (by omega)]
      · change (nlKids H d [c1, c2] ([], s1)).2 e = s e + 2 ^ (e - d)
        rw [hkids]
        change (nl H c2 (d + 1) s2).2 e = s e + 2 ^ (e - d)
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
        · rw [hlo2 d (by omega), hlo1 d (by omega), hs1d, Nat.sub_self, pow_zero]
        · rw [hhi2 e (by omega) h2, hhi1 e (by omega) h2, hs1e e (by omega),
            pow_sub_succ hlt']
          ring

end Natural

/-! ### Completing a floral tree, and pruning back -/

section Complete

/- The tree with two dots at every vertex whose vertices of depth below `n` have two children
and whose vertices of depth `n` are leaves. -/
private def fullT : ℕ → EulerTourTree.Tree Bool
  | 0 => .node true []
  | n + 1 => .node true [fullT n, fullT n]

private theorem fullT_facts (n : ℕ) : ∀ e, ∀ v ∈ vd (fullT n) e,
    e ≤ v.1 ∧ v.1 ≤ e + n ∧ v.2.1 = true ∧ (v.1 < e + n → v.2.2 = 2) := by
  induction n with
  | zero =>
    intro e v hv
    rw [fullT, vd_node] at hv
    simp only [List.map_nil, List.flatten_nil, List.mem_singleton] at hv
    subst hv
    simp
  | succ n ih =>
    intro e v hv
    rw [fullT] at hv
    rcases mem_vd_node.mp hv with rfl | ⟨c, hc, hv⟩
    · simp
    · have hc' : c = fullT n := by
        rcases List.mem_cons.mp hc with hc | hc
        · exact hc
        · exact List.mem_singleton.mp hc
      subst hc'
      have := ih (e + 1) v hv
      refine ⟨by omega, by omega, this.2.2.1, fun h => this.2.2.2 (by omega)⟩

private theorem ht_fullT (n : ℕ) : ht (fullT n) = n := by
  induction n with
  | zero => rw [fullT, ht_node]; rfl
  | succ n ih =>
    rw [fullT, ht_node]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, ih]
    omega

private def cstep (H : ℕ) (b : Bool) (fs : List (ℕ → EulerTourTree.Tree Bool)) (d : ℕ) :
    EulerTourTree.Tree Bool :=
  .node b (fs.map (fun f => f (d + 1)) ++
    if d + 2 ≤ H then List.replicate (2 - fs.length) (fullT (H - 2 - d)) else [])

/- Completing a floral tree whose root has depth `d` to a perfect one: every vertex of depth at
most `H - 2` receives full trees after its children until it has two. -/
private noncomputable def complete (H : ℕ) (t : EulerTourTree.Tree Bool) (d : ℕ) :
    EulerTourTree.Tree Bool :=
  foldTree (cstep H) t d

private theorem complete_node (H : ℕ) (b : Bool) (cs : List (EulerTourTree.Tree Bool)) (d : ℕ) :
    complete H (.node b cs) d = .node b (cs.map (fun c => complete H c (d + 1)) ++
      if d + 2 ≤ H then List.replicate (2 - cs.length) (fullT (H - 2 - d)) else []) := by
  simp only [complete, foldTree_node, cstep, List.map_map, Function.comp_def, List.length_map]

/- Every vertex at depth at most `H - 2` has at most two children. -/
private def FL (H : ℕ) (t : EulerTourTree.Tree Bool) (d : ℕ) : Prop :=
  ∀ v ∈ vd t d, v.1 + 2 ≤ H → v.2.2 ≤ 2

private theorem complete_facts (H : ℕ) (t : EulerTourTree.Tree Bool) :
    ∀ d, PU H t d → FL H t d → PU H (complete H t d) d ∧ PF H (complete H t d) d ∧
      ht (complete H t d) = max (ht t) (H - 1 - d) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    intro d hPU hFL
    obtain ⟨⟨hb, hdH⟩, hcsPU⟩ := vd_forall_node.mp hPU
    obtain ⟨hlen, hcsFL⟩ := vd_forall_node.mp hFL
    have hb' : b = false ↔ d = H := hb
    have hdH' : d ≤ H := hdH
    have hlen' : d + 2 ≤ H → cs.length ≤ 2 := hlen
    have hfull : ∀ v ∈ vd (fullT (H - 2 - d)) (d + 1), d + 2 ≤ H →
        ((v.2.1 = false ↔ v.1 = H) ∧ v.1 ≤ H) ∧ (v.1 + 2 ≤ H → v.2.2 = 2) := by
      intro v hv hd2
      obtain ⟨h1, h2, h3, h4⟩ := fullT_facts (H - 2 - d) (d + 1) v hv
      refine ⟨⟨by rw [h3]; simp only [Bool.true_eq_false, false_iff]; omega, by omega⟩,
        fun h => h4 (by omega)⟩
    rw [complete_node]
    refine ⟨?_, ?_, ?_⟩
    · refine vd_forall_node.mpr ⟨⟨hb', hdH'⟩, fun c hc v hv => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact (ih c' hc' (d + 1) (hcsPU c' hc') (hcsFL c' hc')).1 v hv
      · split_ifs at hc with hd2
        · rw [(List.mem_replicate.mp hc).2] at hv
          exact (hfull v hv hd2).1
        · simp at hc
    · refine vd_forall_node.mpr ⟨fun hd2 => ?_, fun c hc v hv => ?_⟩
      · have hd2' : d + 2 ≤ H := hd2
        simp only [List.length_append, List.length_map, ite_eq_left hd2', List.length_replicate]
        have := hlen' hd2'
        omega
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact (ih c' hc' (d + 1) (hcsPU c' hc') (hcsFL c' hc')).2.1 v hv
        · split_ifs at hc with hd2
          · rw [(List.mem_replicate.mp hc).2] at hv
            exact (hfull v hv hd2).2
          · simp at hc
    · rw [ht_node, ht_node, List.map_append, foldr_max_append, List.map_map]
      have hcs : (cs.map ((fun c => ht c + 1) ∘ fun c => complete H c (d + 1))) =
          (cs.map fun c => ht c + 1).map fun x => max x (H - 1 - d) := by
        rw [List.map_map]
        refine List.map_congr_left fun c hc => ?_
        simp only [Function.comp_apply]
        rw [(ih c hc (d + 1) (hcsPU c hc) (hcsFL c hc)).2.2]
        omega
      rw [hcs]
      have hmax : ∀ l : List ℕ, l ≠ [] →
          (l.map fun x => max x (H - 1 - d)).foldr max 0 = max (l.foldr max 0) (H - 1 - d) := by
        intro l hl
        induction l with
        | nil => exact absurd rfl hl
        | cons x l ihl =>
          cases l with
          | nil => simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; omega
          | cons y l =>
            have := ihl (by simp)
            simp only [List.map_cons, List.foldr_cons] at this ⊢
            omega
      split_ifs with hd2
      · simp only [List.map_replicate]
        rw [ht_fullT]
        have hx : H - 2 - d + 1 = H - 1 - d := by omega
        have hrep : ∀ n : ℕ, (List.replicate n (H - 2 - d + 1)).foldr max 0 =
            if n = 0 then 0 else H - 1 - d := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [List.replicate_succ, List.foldr_cons, ihn, ite_eq_right (Nat.add_one_ne_zero n), hx]
            by_cases hn : n = 0
            · rw [ite_eq_left hn]
              exact Nat.max_zero _
            · rw [ite_eq_right hn]
              exact Nat.max_self _
        rw [hrep]
        rcases cs with _ | ⟨c, cs⟩
        · simp <;> omega
        · rw [hmax ((c :: cs).map fun c => ht c + 1) (by simp)]
          split_ifs <;> omega
      · simp only [List.map_nil, List.foldr_nil]
        rcases cs with _ | ⟨c, cs⟩
        · simp <;> omega
        · rw [hmax ((c :: cs).map fun c => ht c + 1) (by simp)]
          omega

/- Pruning `σ` to the shape of `t`: at each vertex keep the leading children, as many as `t`
has. -/
private noncomputable def prune (t : EulerTourTree.Tree Bool)
    (σ : EulerTourTree.Tree (Base × Option Base)) : EulerTourTree.Tree (Base × Option Base) :=
  foldTree (fun _ (fs : List (EulerTourTree.Tree (Base × Option Base) →
      EulerTourTree.Tree (Base × Option Base))) σ =>
    .node σ.root (List.zipWith (fun f p => f p) fs σ.children)) t σ

private theorem prune_node (b : Bool) (cs : List (EulerTourTree.Tree Bool))
    (σ : EulerTourTree.Tree (Base × Option Base)) :
    prune (.node b cs) σ = .node σ.root (List.zipWith (fun c p => prune c p) cs σ.children) := by
  simp only [prune, foldTree_node, List.zipWith_map_left]

private theorem prune_root (t : EulerTourTree.Tree Bool)
    (σ : EulerTourTree.Tree (Base × Option Base)) : (prune t σ).root = σ.root := by
  obtain ⟨b, cs⟩ := t
  rw [prune_node]
  rfl

private theorem shape_prune (H : ℕ) (t : EulerTourTree.Tree Bool) :
    ∀ d σ, shape σ = complete H t d → shape (prune t σ) = t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    intro d σ hσ
    obtain ⟨a, ps⟩ := σ
    rw [shape_node, complete_node, EulerTourTree.Tree.node.injEq] at hσ
    obtain ⟨hab, hps⟩ := hσ
    rw [prune_node, shape_node]
    simp only [EulerTourTree.Tree.root, EulerTourTree.Tree.children]
    rw [hab]
    congr 1
    have key : ∀ (ds : List (EulerTourTree.Tree Bool)) (qs : List (EulerTourTree.Tree
        (Base × Option Base))) (E : List (EulerTourTree.Tree Bool)), (∀ c ∈ ds, c ∈ cs) →
        qs.map shape = ds.map (fun c => complete H c (d + 1)) ++ E →
        (List.zipWith (fun c p => prune c p) ds qs).map shape = ds := by
      intro ds
      induction ds with
      | nil => intro qs E _ _; simp
      | cons c ds ihds =>
        intro qs E hds hqs
        cases qs with
        | nil => simp at hqs
        | cons q qs =>
          rw [List.map_cons, List.map_cons, List.cons_append, List.cons.injEq] at hqs
          rw [List.zipWith_cons_cons, List.map_cons,
            ih c (hds c List.mem_cons_self) (d + 1) q hqs.1,
            ihds qs E (fun c' hc' => hds c' (List.mem_cons_of_mem _ hc')) hqs.2]
    exact key cs ps _ (fun c hc => hc) hps

private theorem isPruning_node {α : Type*} (τ : EulerTourTree.Tree α) (a : α)
    (ps : List (EulerTourTree.Tree α)) :
    IsPruning τ (.node a ps) ↔ τ.root = a ∧ ∃ qs : List (EulerTourTree.Tree α → Prop),
      qs.Sublist (ps.map fun p c => IsPruning c p) ∧
        List.Forall₂ (fun c q => q c) τ.children qs := by
  unfold IsPruning
  rw [foldTree_node]

private theorem isPruning_prune (t : EulerTourTree.Tree Bool) :
    ∀ σ, IsPruning (prune t σ) σ := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    intro σ
    obtain ⟨a, ps⟩ := σ
    rw [isPruning_node, prune_node]
    refine ⟨rfl, (ps.take cs.length).map (fun p c => IsPruning c p),
      (List.take_sublist _ _).map _, ?_⟩
    simp only [EulerTourTree.Tree.children]
    have key : ∀ (ds : List (EulerTourTree.Tree Bool)) (qs : List (EulerTourTree.Tree
        (Base × Option Base))), (∀ c ∈ ds, c ∈ cs) →
        List.Forall₂ (fun c q => q c) (List.zipWith (fun c p => prune c p) ds qs)
          ((qs.take ds.length).map fun p c => IsPruning c p) := by
      intro ds
      induction ds with
      | nil => intro qs _; simp
      | cons c ds ihds =>
        intro qs hds
        cases qs with
        | nil => simp
        | cons q qs =>
          rw [List.zipWith_cons_cons, List.length_cons, List.take_succ_cons, List.map_cons]
          exact List.Forall₂.cons (ih c (hds c List.mem_cons_self) q)
            (ihds qs fun c' hc' => hds c' (List.mem_cons_of_mem _ hc'))
    exact key cs ps fun c hc => hc

private theorem OK_prune (H : ℕ) (t : EulerTourTree.Tree Bool) :
    ∀ d σ, OK H σ d → OK H (prune t σ) d := by
  induction t using EulerTourTree.Tree.children_ind with
  | node b cs ih =>
    intro d σ hok
    obtain ⟨a, ps⟩ := σ
    obtain ⟨⟨hdH, hpair, hleaf, hfloral⟩, hps⟩ := (OK_node H a ps d).mp hok
    rw [prune_node]
    simp only [EulerTourTree.Tree.root, EulerTourTree.Tree.children]
    have hpre : ∀ (ds : List (EulerTourTree.Tree Bool))
        (qs : List (EulerTourTree.Tree (Base × Option Base))),
        (List.zipWith (fun c p => prune c p) ds qs).map EulerTourTree.Tree.root <+:
          qs.map EulerTourTree.Tree.root := by
      intro ds
      induction ds with
      | nil => intro qs; simp
      | cons c ds ihds =>
        intro qs
        cases qs with
        | nil => simp
        | cons q qs =>
          obtain ⟨r, hr⟩ := ihds qs
          refine ⟨r, ?_⟩
          rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, prune_root, List.cons_append,
            hr]
    have hmem : ∀ (ds : List (EulerTourTree.Tree Bool))
        (qs : List (EulerTourTree.Tree (Base × Option Base))), (∀ c ∈ ds, c ∈ cs) →
        (∀ q ∈ qs, q ∈ ps) → ∀ x ∈ List.zipWith (fun c p => prune c p) ds qs, OK H x (d + 1) := by
      intro ds
      induction ds with
      | nil => intro qs _ _ x hx; simp at hx
      | cons c ds ihds =>
        intro qs hds hqs x hx
        cases qs with
        | nil => simp at hx
        | cons q qs =>
          rw [List.zipWith_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ih c (hds c List.mem_cons_self) (d + 1) q (hps q (hqs q List.mem_cons_self))
          · exact ihds qs (fun c' hc' => hds c' (List.mem_cons_of_mem _ hc'))
              (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')) x hx
    have hP := hpre cs ps
    rw [OK_node]
    refine ⟨⟨hdH, hpair, fun hd => ⟨(hleaf hd).1, ?_⟩, fun hd2 => ⟨?_, ?_⟩⟩,
      hmem cs ps (fun c hc => hc) (fun q hq => hq)⟩
    · have hnil := (hleaf hd).2
      rw [hnil] at hP
      exact List.prefix_nil.mp hP
    · exact hP.length_le.trans (hfloral hd2).1
    · intro l₁ l₂ hl
      rw [hl] at hP
      have heq := hP.eq_of_length (by
        have := (hfloral hd2).1
        have := hP.length_le
        simp only [List.length_cons, List.length_nil] at this ⊢
        omega)
      exact (hfloral hd2).2 l₁ l₂ heq.symm

end Complete

/-! ### From the hypotheses of the theorem to the depth conditions -/

section Final

private theorem PU_of_isPUnsaturated {T : EulerTourTree.Tree Bool} (h : IsPUnsaturated T) :
    PU (height T) T 0 := fun v hv => ⟨h v hv, le_height hv⟩

private theorem height_deleteMaxDepth (T : EulerTourTree.Tree Bool) :
    height (deleteMaxDepth T) = height T - 1 := by
  rw [deleteMaxDepth_eq, height_eq_ht (dm _ _ _), ht_dm, height_eq_ht T, Nat.sub_zero]
  omega

private theorem PF_of_isPerfectFloral {T : EulerTourTree.Tree Bool} (h : IsPerfectFloral T) :
    PF (height T) T 0 := by
  intro v hv hv2
  have hmem := vd_dm_of (height T) T 0 v hv (by omega)
  rcases h v hmem with h2 | ⟨_, hdep⟩
  · exact h2
  · rw [height_deleteMaxDepth] at hdep
    omega

private theorem FL_of_isFloral {T : EulerTourTree.Tree Bool} (h : IsFloral T) :
    FL (height T) T 0 := by
  intro v hv hv2
  exact h v (vd_dm_of (height T) T 0 v hv (by omega))

private theorem part1 {T : EulerTourTree.Tree Bool} (hPU : PU (height T) T 0)
    (hPF : PF (height T) T 0) :
    OK (height T) (naturalLabelling T) 0 ∧ shape (naturalLabelling T) = T := by
  obtain ⟨hok, hsh, -⟩ := nl_perfect (height T) T 0 (fun _ => 0) hPU hPF
    (fun e _ _ => by simp)
  exact ⟨hok, hsh⟩

private theorem designable_of_OK {h : ℕ} {τ : EulerTourTree.Tree (Base × Option Base)}
    (hok : OK h τ 0) (wb : Bool) :
    IsDesignable (allowedPair wb) (numPositions (shape τ)) (arcs (shape τ)) :=
  ⟨sequence τ, by rw [← map_fst_toks τ 0, List.length_map, length_toks], design_of_OK h τ hok wb⟩

private theorem complete_perfect {T : EulerTourTree.Tree Bool} (hPU : PU (height T) T 0)
    (hFL : FL (height T) T 0) :
    IsPUnsaturated (complete (height T) T 0) ∧ IsPerfectFloral (complete (height T) T 0) ∧
      PU (height (complete (height T) T 0)) (complete (height T) T 0) 0 ∧
      PF (height (complete (height T) T 0)) (complete (height T) T 0) 0 ∧
      height (complete (height T) T 0) = height T := by
  obtain ⟨hPU', hPF', hht⟩ := complete_facts (height T) T 0 hPU hFL
  have hH : height (complete (height T) T 0) = height T := by
    rw [height_eq_ht, hht, ← height_eq_ht]
    omega
  refine ⟨fun v hv => by rw [hH]; exact (hPU' v hv).1, ?_, by rw [hH]; exact hPU',
    by rw [hH]; exact hPF', hH⟩
  intro v hv
  have hv' : v ∈ vd (dm (height T) (complete (height T) T 0) 0) 0 := by
    have h1 := hv
    rw [vertexData_eq, deleteMaxDepth_eq, hH] at h1
    exact h1
  obtain ⟨hle, k, hk, hv2⟩ := vd_dm_inv (height T) _ 0 v hv'
  rw [height_deleteMaxDepth, hH]
  split_ifs at hv2 with hlt
  · exact Or.inl (hv2.trans (hPF' _ hk (show v.1 + 2 ≤ height T by omega)))
  · exact Or.inr ⟨hv2, by omega⟩

end Final

end Domains.Biology.ComputationalBiology.CombinatorialRNADesign

namespace WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted

open Cslib.Algorithms.Lean Domains.Biology.ComputationalBiology.CombinatorialRNADesign

/-- **Designability of P-unsaturated floral trees** (Jedwab, Petrie and Simon, *Theoret. Comput.
Sci.* 833 (2020) 147–163, Theorem 3.3 and Corollaries 3.4 and 3.5). Let the allowed base pairs be
`{G, C}` and `{A, U}` (`wobble = false`), or `{G, C}`, `{A, U}` and `{G, U}` (`wobble = true`),
and consider trees whose root has two dots, so that the first and last positions pair.

1. If `T` is P-unsaturated and perfect floral, the secondary structure `arcs T` of `T` on its
`numPositions T` positions is designable, and the sequence of the natural labelling of `T` is a
design for it: `arcs T` is its unique maximum-size arc set.

2. If `T` is P-unsaturated and floral, `arcs T` is designable, and some P-unsaturated perfect floral
tree `T'` has a labelled subtree `τ` of its natural labelling whose unlabelled tree is `T` and whose
sequence is a design for `arcs T`.

3. Both hold for either choice of the allowed pairs. -/
public theorem designable_of_isPUnsaturated (wobble : Bool) :
    (∀ T : EulerTourTree.Tree Bool, T.root = true → IsPUnsaturated T → IsPerfectFloral T →
      IsDesignable (allowedPair wobble) (numPositions T) (arcs T) ∧
        IsDesignFor (allowedPair wobble) (sequence (naturalLabelling T)) (arcs T)) ∧
    ∀ T : EulerTourTree.Tree Bool, T.root = true → IsPUnsaturated T → IsFloral T →
      IsDesignable (allowedPair wobble) (numPositions T) (arcs T) ∧
        ∃ T' : EulerTourTree.Tree Bool, IsPUnsaturated T' ∧ IsPerfectFloral T' ∧
          ∃ τ, IsPruning τ (naturalLabelling T') ∧ shape τ = T ∧
            IsDesignFor (allowedPair wobble) (sequence τ) (arcs T) := by
  refine ⟨fun T _ hPU hPF => ?_, fun T _ hPU hFL => ?_⟩
  · obtain ⟨hok, hsh⟩ := part1 (PU_of_isPUnsaturated hPU) (PF_of_isPerfectFloral hPF)
    have hd := designable_of_OK hok wobble
    have hD := design_of_OK _ _ hok wobble
    rw [hsh] at hd hD
    exact ⟨hd, hD⟩
  · have hPU0 := PU_of_isPUnsaturated hPU
    obtain ⟨hPU', hPF', hPUc, hPFc, hH⟩ := complete_perfect hPU0 (FL_of_isFloral hFL)
    obtain ⟨hokc, hshc⟩ := part1 hPUc hPFc
    rw [hH] at hokc
    have hokτ := OK_prune (height T) T 0 _ hokc
    have hshτ := shape_prune (height T) T 0 _ hshc
    have hd := designable_of_OK hokτ wobble
    have hD := design_of_OK _ _ hokτ wobble
    rw [hshτ] at hd hD
    exact ⟨hd, _, hPU', hPF', _, isPruning_prune T _, hshτ, hD⟩

end WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted
