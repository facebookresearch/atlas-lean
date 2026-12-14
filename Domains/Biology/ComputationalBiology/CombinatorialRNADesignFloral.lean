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

/-!
# Designability of P-unsaturated floral trees

Infrastructure for the designability of P-unsaturated floral trees
(`Domains.Biology.ComputationalBiology.CombinatorialRNADesign`).

* Unfolding the folds over trees: `numPositions`, `sequence`, `shape` and `arcs` at a node, and
  the positions of a labelled tree read together with their depths.
* A sieve on depths: if, for every set `D` of depths whose positions pair among themselves, every
  pair joins two depths with the same parity of the number of elements of `D` below them, then
  repeatedly splitting off the depths of the wrong parity isolates a single depth.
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

/-- The step of the fold defining `arcs`. -/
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

/-- The pairs of a tree of secondary structure whose positions start at `k`. -/
private noncomputable def arcsFrom (t : EulerTourTree.Tree Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  (foldTree arcsStep t).2 k

/-- The pairs of a list of trees whose positions start at `k`, read one after the other. -/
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

/-- The positions of a labelled tree whose root has depth `d`, each read as its base together with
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

/-- The parity of the number of elements of `D` below `a`. -/
private def bpar (D : Finset ℕ) (a : ℕ) : ℕ := (D.filter (· < a)).card % 2

private theorem bpar_lt_two (D : Finset ℕ) (a : ℕ) : bpar D a < 2 :=
  Nat.mod_lt _ (by norm_num)

/-- If `f` is the only element of `E` in `[a, b)`, the parities below `a` and below `b`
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

/-- **The sieve.** Let `Adj a b` say that some pair joins depth `a` to depth `b`, and let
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
  push_neg at hF
  obtain ⟨x, hxF, hxj⟩ := hF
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

/-- `U` and `G`, the bases that every pair of a maximum structure must use. -/
private def mustPair : Base → Bool
  | .U => true
  | .G => true
  | _ => false

/-- The alphabet of a base: `0` for `A` and `U`, `1` for `G` and `C`. -/
private def color : Base → ℕ
  | .A => 0
  | .U => 0
  | .G => 1
  | .C => 1

/-- The unpaired base at depth `h`. -/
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

/-- A set of positions each paired, inside the set, by some pair of a structure has an even number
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

/-- A sequence `S` whose position `t` carries the base `bas t` and belongs to a vertex of depth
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

/-- The positions carrying `U` or `G`. -/
private def mustSet (S : List Base) (bas : ℕ → Base) : Finset ℕ :=
  (Finset.range S.length).filter (fun t => mustPair (bas t) = true)

/-- The end of a pair carrying `U` or `G` (the first one if both do). -/
private def mpEnd (bas : ℕ → Base) (p : ℕ × ℕ) : ℕ :=
  if mustPair (bas p.1) = true then p.1 else p.2

/-- The other end of a pair. -/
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
  rw [if_pos hm1] at hqp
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

/-- If no pair of a maximum structure leaves a set `E` of depths below `h`, every position of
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

/-- A pair of a structure joining two depths outside a set `D` of depths whose positions pair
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

/-- **The core.** In a layout, a structure with as many pairs as positions carrying `U` or `G`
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
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hj, rfl⟩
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

end Domains.Biology.ComputationalBiology.CombinatorialRNADesign
