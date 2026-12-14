/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Hex crossings on an alternating boundary

The combinatorial board is described by its triangles. Boundary vertices run along nonempty
blue and yellow arcs, in cyclic order $B_0,Y_0,B_1,Y_1,\ldots$. Interior sites may be colored
arbitrarily. The proof counts triangle sides, not paths in a presumed pairing of interfaces.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, gives crossing existence
on a simply connected filled Hex board with nonempty interior and at least two boundary
segments of each color. The finite triangle-incidence model and its parity argument are
developed here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.AlternatingBoundaryHex

open Finset SimpleGraph

variable {n : ℕ} {I T : Type*}

/-- **Interior and rim sites.** Each color has $n+2$ arcs, and arc $(b,i)$ contains
$\mathrm{len}(b,i)+1$ successive rim vertices. Interior sites have type $I$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, allows several boundary
segments of each color in Hex. The interior type, $n+2$ indexing and assignment of a
positive number of vertices to each arc are defined here. -/
abbrev Site (I : Type*) (len : Bool → Fin (n + 2) → ℕ) :=
  I ⊕ (Σ b : Bool, Σ i : Fin (n + 2), Fin (len b i + 1))

variable {len : Bool → Fin (n + 2) → ℕ}

/-- **An indexed rim vertex** lies at position $k$ on arc $i$ of color $b$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, uses colored boundary
segments. The color, arc and within-arc coordinate triple is an indexing convention defined
here. -/
abbrev rim (b : Bool) (i : Fin (n + 2)) (k : Fin (len b i + 1)) : Site I len := .inr ⟨b, i, k⟩

/-- **Color of a site.** The interior receives the supplied coloring; a rim site has its arc's
color.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, assumes a filled board
with colored boundary segments. The coloring map on the disjoint interior and indexed rim is
defined here. -/
def paint (c : I → Bool) : Site I len → Bool := Sum.elim c (fun a => a.1)

/-- **The rim edges form an alternating cycle.** Internal arc steps join successive sites.
The last site of $B_i$ joins the first of $Y_i$, and the last of $Y_i$ joins the first of
$B_{i+1}$, with cyclic indexing.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, concerns crossings
between like-colored boundary segments. The cyclic successor rule on the discrete rim is
defined here. -/
def RimEdge [DecidableEq I] (e : Finset (Site I len)) : Prop :=
  (∃ (b : Bool) (i : Fin (n + 2)) (k : Fin (len b i)), e = {rim b i k.castSucc, rim b i k.succ}) ∨
  (∃ i, e = {rim true i (Fin.last _), rim false i 0}) ∨
  ∃ i, e = {rim false i (Fin.last _), rim true (i + 1) 0}

/-- **The board graph joins distinct vertices sharing a triangle.** Triangles are specified by
injective triples of sites; paths in this graph follow their edges.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, concerns paths on a
filled Hex board. The simple graph formed from injective triples of sites is defined here. -/
def boardGraph {V : Type*} (tri : T → Fin 3 ↪ V) : SimpleGraph V where
  Adj x y := ∃ t i j, i ≠ j ∧ tri t i = x ∧ tri t j = y
  symm := ⟨by rintro x y ⟨t, i, j, h, hi, hj⟩; exact ⟨t, j, i, h.symm, hj, hi⟩⟩
  loopless := ⟨by rintro x ⟨t, i, j, h, hi, hj⟩; exact h ((tri t).injective (hi.trans hj.symm))⟩

/-- **Side occurrences distinguish boundary from interior edges.** For a board with finitely many
triangular faces, among the three sides of every face, a prescribed rim edge occurs once. Every
other vertex pair occurs twice if used, or not at all. The condition does not mention colors on
interior sites.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, assumes a simply
connected Hex board with nonempty interior. The one-face rim and zero-or-two-face non-rim
incidence condition is a separate combinatorial hypothesis defined here. -/
def HasRimIncidence [Fintype T] [DecidableEq I] (tri : T → Fin 3 ↪ Site I len) : Prop :=
  ∀ e : Finset (Site I len), let k := (univ.filter fun d : T × Fin 3 =>
      ({tri d.1 d.2, tri d.1 (d.2 + 1)} : Finset _) = e).card
    (RimEdge e → k = 1) ∧ (¬ RimEdge e → k = 0 ∨ k = 2)

private def Access (G : SimpleGraph (Site I len)) (c : I → Bool) (b : Bool) (v : Site I len) :=
  ∃ (k : Fin (len b 0 + 1)) (p : G.Walk (rim b 0 k) v), ∀ x ∈ p.support,
    paint c x = b ∧ (x.isLeft ∨ x = rim b 0 k ∨ x = v)

private theorem access_start (G : SimpleGraph (Site I len)) (c : I → Bool) (b : Bool)
    (k : Fin (len b 0 + 1)) : Access G c b (rim b 0 k) := by
  exact ⟨k, .nil, by simp [paint, rim]⟩

private theorem access_color {G : SimpleGraph (Site I len)} {c b v} (h : Access G c b v) :
    paint c v = b := by obtain ⟨_, p, hp⟩ := h; exact (hp _ p.end_mem_support).1

private def marked {V : Type*} (P : Bool → V → Prop) (e : Finset V) :=
  (∃ x ∈ e, P true x) ∧ ∃ y ∈ e, P false y

private theorem mark_pair {V : Type*} [DecidableEq V] (P : Bool → V → Prop) (x y : V) :
    marked P {x,y} ↔ (P true x ∨ P true y) ∧ (P false x ∨ P false y) := by simp [marked]

private theorem bits_even (v : Fin 3 → Bool) :
    (∑ j : Fin 3, (if (v j = true ∨ v (j+1) = true) ∧ (v j = false ∨ v (j+1) = false)
      then 1 else 0 : ZMod 2)) = 0 := by decide +revert

private theorem triangle_even {V : Type*} (v : Fin 3 → V) (c : V → Bool)
    (P : Bool → V → Prop) [∀ b, DecidablePred (P b)] (hcolor : ∀ b x, P b x → c x = b)
    (hprop : ∀ b i j, P b (v i) → c (v j) = b → P b (v j)) :
    (∑ j : Fin 3, (if (P true (v j) ∨ P true (v (j+1))) ∧ (P false (v j) ∨ P false (v (j+1)))
      then 1 else 0 : ZMod 2)) = 0 := by
  by_cases h : ∀ b, ∃ i, P b (v i)
  · have eq (b j) : P b (v j) ↔ c (v j) = b := by
      obtain ⟨i, hi⟩ := h b
      exact ⟨hcolor b (v j), hprop b i j hi⟩
    simpa only [eq, Function.comp_apply] using (bits_even (c ∘ v))
  · push Not at h
    obtain ⟨b, hb⟩ := h
    cases b <;> simp [hb]

/-- **Every full coloring yields a monochromatic path between distinct arcs of one color.**
Let a finite triangulated board have $n+2$ blue and $n+2$ yellow boundary arcs in cyclic
alternation. Assume each rim edge has one incident face and every used non-rim edge has two.
For any coloring of the interior, a simple path joins sites of two different like-colored
arcs. All its vertices have that color, and only the two endpoints may lie on the rim.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, gives existence of a
like-colored crossing for a simply connected filled Hex board with nonempty interior and at
least two segments per color. The simple path with internal sites off the rim, under the
stated triangle-incidence hypotheses rather than simple connectivity, is proved here. -/
theorem alternating_boundary_crossing [Finite I] [Fintype T] [DecidableEq I]
    (tri : T → Fin 3 ↪ Site I len) (hinc : HasRimIncidence tri) (c : I → Bool) :
    ∃ (b : Bool) (i j : Fin (n + 2)), i ≠ j ∧ ∃ (u : Fin (len b i + 1)) (v : Fin (len b j + 1))
      (p : (boardGraph tri).Path (rim b i u) (rim b j v)), ∀ x ∈ p.val.support,
        paint c x = b ∧ (x.isLeft ∨ x = rim b i u ∨ x = rim b j v) := by
  classical
  let _ := Fintype.ofFinite I
  by_contra hn
  let P := Access (boardGraph tri) c
  have rim_iff (b d : Bool) (j : Fin (n+2)) (k : Fin (len d j + 1)) :
      P b (rim d j k) ↔ d = b ∧ j = 0 := by
    refine ⟨fun ha => ?_, ?_⟩
    · have ed : d = b := access_color ha
      subst d
      by_cases ej : j = 0
      · exact ⟨rfl, ej⟩
      · obtain ⟨u, p, hp⟩ := ha
        exact (hn ⟨b, 0, j, Ne.symm ej, u, k, p.toPath,
          fun x hx => hp x (p.support_toPath_subset_support hx)⟩).elim
    · rintro ⟨rfl, rfl⟩
      exact access_start ..
  have extend {b x y} (hx : P b x) (he : (boardGraph tri).Adj x y) (hy : paint c y = b) :
      P b y := by
    cases x with
    | inl z =>
      obtain ⟨k, p, hp⟩ := hx
      refine ⟨k, p.concat he, ?_⟩
      intro u hu
      rw [p.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨hc, hi | e | rfl⟩ := hp u hu
        exacts [⟨hc, Or.inl hi⟩, ⟨hc, Or.inr (Or.inl e)⟩, ⟨hc, Or.inl rfl⟩]
      · exact ⟨hy, Or.inr (Or.inr rfl)⟩
    | inr r =>
      rcases r with ⟨d, j, k⟩
      obtain ⟨rfl, rfl⟩ := (rim_iff b d j k).mp hx
      refine ⟨k, he.toWalk, ?_⟩
      intro u hu
      change u ∈ _ :: _ :: [] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      exacts [⟨rfl, Or.inr (Or.inl rfl)⟩, ⟨hy, Or.inr (Or.inr rfl)⟩]
  let side (d : T × Fin 3) : Finset (Site I len) := {tri d.1 d.2, tri d.1 (d.2+1)}
  let special : Finset (Site I len) := {rim true 0 (Fin.last _), rim false 0 0}
  have unique (e) : RimEdge e ∧ marked P e ↔ e = special := by
    constructor
    · rintro ⟨hi | hi | hi, hm⟩
      · obtain ⟨b, j, k, rfl⟩ := hi
        simp only [mark_pair, rim_iff] at hm
        grind
      · obtain ⟨i, rfl⟩ := hi
        have h : i = 0 := by simpa [mark_pair, rim_iff] using hm
        subst i; rfl
      · obtain ⟨i, rfl⟩ := hi
        have hh : i + 1 = 0 ∧ i = 0 := by simpa [mark_pair, rim_iff] using hm
        obtain ⟨h, rfl⟩ := hh
        simp at h
    · rintro rfl
      exact ⟨Or.inr (Or.inl ⟨0, rfl⟩), (mark_pair ..).mpr
        ⟨Or.inl (access_start ..), Or.inr (access_start ..)⟩⟩
  have localSum (t : T) : (∑ j : Fin 3, (if marked P (side (t,j)) then 1 else 0 : ZMod 2)) = 0 := by
    simp only [side, mark_pair]
    apply triangle_even _ (paint c) P (fun _ _ h => access_color h)
    intro b i j hi hj
    by_cases h : i = j
    · exact h ▸ hi
    · exact extend hi ⟨t, i, j, h, rfl, rfl⟩ hj
  let f (d : T × Fin 3) : ZMod 2 := if marked P (side d) then 1 else 0
  have hsum : ∑ d, f d = 0 := by rw [Fintype.sum_prod_type]; simp only [f, localSum, sum_const_zero]
  have hfiber (e : Finset (Site I len)) :
      ∑ d ∈ univ.filter (fun d => side d = e), f d = (if e = special then 1 else 0) := by
    have he := hinc e
    by_cases hm : marked P e
    · have h : ∑ d ∈ univ.filter (fun d => side d = e), f d =
          ((univ.filter (fun d => side d = e)).card : ZMod 2) := calc
        _ = ∑ _d ∈ univ.filter (fun d => side d = e), (1 : ZMod 2) :=
          sum_congr rfl fun d hd => by simp [f, (mem_filter.mp hd).2, hm]
        _ = _ := by simp
      rw [h]
      by_cases hr : RimEdge e
      · have h1 : (univ.filter (fun d => side d = e)).card = 1 := he.1 hr
        rw [h1, ite_eq_left ((unique e).mp ⟨hr, hm⟩)]; rfl
      · have hn' : e ≠ special := fun h => hr ((unique e).mpr h).1
        rw [ite_eq_right hn']
        have h02 : (univ.filter (fun d => side d = e)).card = 0 ∨
            (univ.filter (fun d => side d = e)).card = 2 := he.2 hr
        rcases h02 with h0 | h2
        · rw [h0]; decide
        · rw [h2]; decide
    · have hn' : e ≠ special := fun h => hm ((unique e).mpr h).2
      rw [ite_eq_right hn']
      exact sum_eq_zero fun d hd => by simp [f, (mem_filter.mp hd).2, hm]
  have contra : (0 : ZMod 2) = 1 := calc
    _ = ∑ d, f d := hsum.symm
    _ = ∑ e : Finset (Site I len), ∑ d ∈ univ.filter (fun d => side d = e), f d :=
      (sum_fiberwise univ side f).symm
    _ = 1 := by simp_rw [hfiber]; simp
  exact zero_ne_one contra

private theorem cell_on_walk {G : SimpleGraph (Site I len)} {x y : Site I len} (p : G.Walk x y)
    (hne : x ≠ y) (hna : ¬ G.Adj x y) (h : ∀ u ∈ p.support, u.isLeft ∨ u = x ∨ u = y) :
    ∃ z : I, Sum.inl z ∈ p.support := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x v y e q =>
    have hm : v ∈ (Walk.cons e q).support := List.mem_cons_of_mem _ q.start_mem_support
    obtain hi | he | he := h v hm
    · cases v with
      | inl z => exact ⟨z, hm⟩
      | inr _ => cases hi
    · exact (e.ne he.symm).elim
    · exact (hna (he ▸ e)).elim

/-- **A crossing between exterior goal arcs uses an interior cell.** On a finite triangulated
board, suppose, in addition to the rim incidence condition, that no edge directly joins different
rim arcs of the same color. Then some like-colored arcs are joined by a simple monochromatic path
with a nonempty interior portion. Removing the two rim endpoints leaves only interior sites.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.4, Theorem 1.2.11, p. 26, gives crossing existence
on its simply connected Hex board. Under the additional no-direct-edge hypothesis the
nonempty interior portion of a path in this finite incidence model is proved here. -/
theorem crossing_through_cells [Finite I] [Fintype T] [DecidableEq I]
    (tri : T → Fin 3 ↪ Site I len) (hinc : HasRimIncidence tri) (c : I → Bool)
    (hlocal : ∀ b i j u v, (boardGraph tri).Adj (rim b i u) (rim b j v) → i = j) :
    ∃ (b : Bool) (i j : Fin (n + 2)), i ≠ j ∧ ∃ (u : Fin (len b i + 1)) (v : Fin (len b j + 1))
      (p : (boardGraph tri).Path (rim b i u) (rim b j v)), (∃ z : I, Sum.inl z ∈ p.val.support) ∧
      ∀ x ∈ p.val.support, paint c x = b ∧ (x.isLeft ∨ x = rim b i u ∨ x = rim b j v) := by
  obtain ⟨b, i, j, hij, u, v, p, hp⟩ := alternating_boundary_crossing tri hinc c
  refine ⟨b, i, j, hij, u, v, p, cell_on_walk p.val ?_ (fun e => hij (hlocal _ _ _ _ _ e))
    (fun x hx => (hp x hx).2), hp⟩
  intro e
  let idx : Site I len → Fin (n + 2) := Sum.elim (fun _ => 0) (fun r => r.2.1)
  exact hij (congrArg idx e)

end MathlibExt.GameTheory.AlternatingBoundaryHex
