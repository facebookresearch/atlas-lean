/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.CoprodI
public import MathlibExt.Combinatorics.Digraph.DirectedCayley
public import MathlibExt.Combinatorics.Digraph.HighlyArcTransitive
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Locally finite highly arc-transitive digraphs with universal alternating reachability

Use the edges of a biregular tree as vertices. In free-product coordinates, first moving in one
factor and then the other gives one directed step. Translations and permutations of the letters
of reduced words match finite arcs. For universality we connect their tails via common successors.

Source: M. DeVos, B. Mohar and R. Šámal,
*Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1, pp. 4–6](https://arxiv.org/pdf/1110.2945v2#page=4),
for the biregular-tree construction and the existence result for every composite degree.
The free-product coordinates and reduced-word proof are given here; the absence of 2-cycles
is also proved here.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

/-!
Source: Open Problem Garden, Universal highly arc transitive digraphs (node 677; P. J. Cameron, C.
E. Praeger and N. C. Wormald),
http://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs. UnsolvedMath record
UM-00003302 (`OPG-677`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Definitions follow the source page: digraphs are Mathlib `Digraph`s; an `s`-arc is a sequence `(x 0,
…, x s)` with each `x i → x (i + 1)` an arc and `x (i - 1) ≠ x (i + 1)` for `1 ≤ i ≤ s - 1`; highly
arc transitive means that for every `s ≥ 0` the automorphisms act transitively on `s`-arcs (for `s =
0`, on vertices). The digraphs have no loops and no 2-cycles (the arc relation is asymmetric): with
2-cycles allowed, the complete symmetric digraph on three vertices would be a finite, highly arc
transitive, universal witness, contradicting the page's remark that the only finite highly arc
transitive digraphs are directed cycles. Without 2-cycles the condition `x (i - 1) ≠ x (i + 1)`
holds for every directed walk, so the page's `s`-arcs are exactly those of DeVos-Mohar-Šámal
(Section 1: all directed walks), whose Theorem 2.1 answers the question; their digraph `G_{a,b}` has
no 2-cycles (an arc and its reverse would give a 4-cycle in the tree `T_{a,b}`). Universal means
that for any two arcs `e`, `f` some alternating walk has first arc `e` and last arc `f`; this is
the endpoint formulation of the page’s alternating-walk condition. Local finiteness means that each
vertex has finitely many incoming and outgoing neighbors. As in DeVos–Mohar–Šámal, each vertex
lies on an arc; together with `Nonempty V` this excludes arcless witnesses.
-/

/-- **Alternating arc of a vertex sequence.** Given $v_0,v_1,\ldots$ and a choice of initial
orientation, the $j$-th arc is $(v_j,v_{j+1})$ if $j$ is even and the initial orientation
is forward, or if $j$ is odd and the initial orientation is backward. Otherwise it is
$(v_{j+1},v_j)$.

Source: Open Problem Garden, problem 677, [*Universal highly arc transitive digraphs*](https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs),
for alternation of the orientations (not read; unverified).
The initial orientation is made explicit here. -/
def alternatingArc {V : Type} (v : ℕ → V) (b : Bool) (j : ℕ) : V × V :=
  if decide (Even j) = b then (v j, v (j + 1)) else (v (j + 1), v j)

/-- **Alternating walk in a digraph.** For an integer $s\ge1$, the vertices
$v_0,\ldots,v_s$ form an alternating walk with a specified initial orientation if every
consecutive pair is an arc in the required direction, alternating forward and backward
from that initial orientation.

Source: Open Problem Garden, problem 677, [*Universal highly arc transitive digraphs*](https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs),
for the definition of an alternating walk (not read; unverified). -/
def IsAlternatingWalk {V : Type} (D : Digraph V) (s : ℕ) (v : ℕ → V) (b : Bool) : Prop :=
  0 < s ∧ ∀ j < s, D.Adj (alternatingArc v b j).1 (alternatingArc v b j).2

/-- **Universal alternating reachability.** For every pair of arcs $e,f$ of the digraph,
there is an alternating walk whose first arc is $e$ and whose last arc is $f$.

Source: Open Problem Garden, problem 677, [*Universal highly arc transitive digraphs*](https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs),
for universality (not read; unverified).
The endpoint formulation uses the portion of the walk joining the given arcs. -/
def IsUniversal {V : Type} (D : Digraph V) : Prop :=
  ∀ e f : V × V, D.Adj e.1 e.2 → D.Adj f.1 f.2 →
    ∃ (s : ℕ) (v : ℕ → V) (b : Bool), IsAlternatingWalk D s v b ∧
      alternatingArc v b 0 = e ∧ alternatingArc v b (s - 1) = f

/-- **The Cameron–Praeger–Wormald existence question.** Is there a nonempty digraph without
loops, opposite arcs or isolated vertices, with finitely many incoming and outgoing neighbors
at each vertex, in which every pair of arcs is linked by an alternating walk and the
automorphisms act transitively on the $s$-arcs for every $s\ge0$?

Source: Open Problem Garden, problem 677, [*Universal highly arc transitive digraphs*](https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs),
for the question of Cameron, Praeger and Wormald (not read; unverified). -/
def universalHighlyArcTransitiveExists : Prop :=
  ∃ (V : Type) (D : Digraph V), Nonempty V ∧ (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
    (∀ v, ∃ w, D.Adj v w ∨ D.Adj w v) ∧
    (∀ v, {w | D.Adj v w}.Finite ∧ {w | D.Adj w v}.Finite) ∧
    IsHighlyArcTransitive D ∧ IsUniversal D

end MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

namespace MathlibExt.Combinatorics.BiregularEdgeDigraph

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

section Alternation

variable {V : Type} (D : Digraph V)

private def prepend (x z : V) (p : ℕ → V) : ℕ → V
  | 0 => x
  | 1 => z
  | j + 2 => p j

private theorem prepend_arc (x z : V) (p : ℕ → V) (j : ℕ) :
    alternatingArc (prepend x z p) true (j + 2) = alternatingArc p true j := by
  simp [alternatingArc, prepend, Nat.even_add]

private theorem prepend_walk {x z : V} {p : ℕ → V} {s : ℕ} (xz : D.Adj x z) (pz : D.Adj (p 0) z)
    (hp : IsAlternatingWalk D s p true) : IsAlternatingWalk D (s + 2) (prepend x z p) true := by
  refine ⟨by omega, ?_⟩; intro j hj
  rcases j with _ | _ | j
  · exact xz
  · exact pz
  · rw [show j + 1 + 1 = j + 2 by omega, prepend_arc]; exact hp.2 _ (by omega)

private abbrev TailsLinked (x y : V) :=
  Relation.ReflTransGen (fun a b ↦ ∃ z, D.Adj a z ∧ D.Adj b z) x y

private theorem neighboring_tails {s : ℕ} {v : ℕ → V} {b : Bool} (h : IsAlternatingWalk D s v b)
    {j : ℕ} (hj : j + 1 < s) :
    TailsLinked D (alternatingArc v b j).1 (alternatingArc v b (j + 1)).1 := by
  have one := h.2 j (by omega); have two := h.2 (j + 1) hj
  cases b <;> by_cases even : Even j <;>
    simp only [alternatingArc, Nat.even_add_one, even, decide_true, decide_false, not_true_eq_false,
      not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true, ite_true,
      ite_false] at one two ⊢ <;>
    first | exact .refl | exact .single ⟨_, one, two⟩

/-- **Alternating reachability is connectivity of the arc tails through common successors.**
Any two arcs are the ends of an alternating walk if and only if any two vertices with outgoing
arcs can be joined by a finite chain in which consecutive vertices have a common successor.
No condition is imposed on vertices with no outgoing arc.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, proof of Theorem 2.1, pp. 5–6](https://arxiv.org/pdf/1110.2945v2#page=5),
for alternating walks connecting arcs at different tails in their example. The equivalence
for an arbitrary digraph is proved here. -/
theorem universal_iff_common_successors : IsUniversal D ↔
    ∀ x y, (∃ u, D.Adj x u) → (∃ v, D.Adj y v) →
      Relation.ReflTransGen (fun a b ↦ ∃ z, D.Adj a z ∧ D.Adj b z) x y := by
  constructor
  · rintro univ x y ⟨u, xu⟩ ⟨v, yv⟩
    obtain ⟨s, p, b, walk, start, finish⟩ := univ (x, u) (y, v) xu yv
    have chain (j : ℕ) (hj : j < s) :
        TailsLinked D (alternatingArc p b 0).1 (alternatingArc p b j).1 := by
      induction j with
      | zero => exact .refl
      | succ j ih => exact (ih (by omega)).trans (neighboring_tails D walk hj)
    have found := chain (s - 1) (by have := walk.1; omega)
    rwa [start, finish] at found
  intro conn
  rintro ⟨x, u⟩ ⟨y, v⟩ first last
  have build {a : V} (path : Relation.ReflTransGen (fun i j ↦ ∃ z, D.Adj i z ∧ D.Adj j z) a y) :
      ∃ n p, p 0 = a ∧ IsAlternatingWalk D (2 * n + 1) p true ∧
        alternatingArc p true (2 * n) = (y, v) := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      let p : ℕ → V := fun j ↦ if j = 0 then y else v
      exact ⟨0, p, rfl, ⟨by decide, fun j h ↦ by
        have eq : j = 0 := by omega
        subst j; exact last⟩, rfl⟩
    | @head a b edge _ ih =>
      obtain ⟨z, az, bz⟩ := edge
      obtain ⟨n, p, start, walk, finish⟩ := ih
      refine ⟨n + 1, prepend a z p, rfl, ?_, ?_⟩
      · exact prepend_walk D az (start ▸ bz) walk
      · rw [show 2 * (n + 1) = 2 * n + 2 by omega, prepend_arc, finish]
  obtain ⟨n, p, start, walk, finish⟩ := build (conn x y ⟨u, first⟩ ⟨v, last⟩)
  refine ⟨2 * n + 1 + 2, prepend x u p, true, prepend_walk D first (start ▸ first) walk, rfl, ?_⟩
  rw [show 2 * n + 1 + 2 - 1 = 2 * n + 2 by omega, prepend_arc, finish]

end Alternation

open Monoid Monoid.CoprodI

variable (G : Bool → Type) [∀ i, Group (G i)]

/-- **Two successive factor moves in a free product of two groups.** Vertices are elements of
the free product of two groups. An arc from $x$ ends at $bax$, using a nonidentity letter
$a$ of the first group and a nonidentity letter $b$ of the second.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1, Fig. 2, pp. 4–5](https://arxiv.org/pdf/1110.2945v2#page=5),
for the construction on edges of the biregular tree, expressed here in free-product coordinates. -/
def digraph : Digraph (CoprodI G) :=
  ⟨fun x y ↦ ∃ (a : G false) (b : G true), a ≠ 1 ∧ b ≠ 1 ∧ y = of b * (of a * x)⟩

/-- **Inversion identifies two-factor steps with Cayley arcs.** In the free product of two
groups, $x\to y$ is an arc of the two-factor digraph exactly when $x^{-1}\to y^{-1}$ is
an arc of the right Cayley digraph whose generators are the products $ab$ of a nonidentity
letter $a$ of the first factor and a nonidentity letter $b$ of the second.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[proof of Theorem 2.1, Fig. 2, pp. 4–5](https://arxiv.org/pdf/1110.2945v2#page=5), for the tree
construction. The right Cayley description in free-product coordinates is derived here. -/
theorem cayley_iff (x y : CoprodI G) : (digraph G).Adj x y ↔
    (MetaMathlibExt.directedCayleyGraph
      {g : CoprodI G | ∃ (a : G false) (b : G true), a ≠ 1 ∧ b ≠ 1 ∧ g = of a * of b}).Adj
      x⁻¹ y⁻¹ := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨of a⁻¹ * of b⁻¹, ⟨a⁻¹, b⁻¹, inv_ne_one.mpr ha, inv_ne_one.mpr hb, rfl⟩, ?_⟩
    simp [mul_assoc]
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, eq⟩
    refine ⟨a⁻¹, b⁻¹, inv_ne_one.mpr ha, inv_ne_one.mpr hb, ?_⟩
    simpa [mul_assoc] using (congrArg Inv.inv eq).symm

private abbrev Linked (x y : CoprodI G) := TailsLinked (digraph G) x y

-- At a first-factor panel choose a third head so the two tails have a common successor.
private theorem first_link (spare : ∀ t : G false, ∃ p : G false, p ≠ 1 ∧ p ≠ t)
    {b : G true} (hb : b ≠ 1) (a : G false) (x : CoprodI G) : Linked G x (of a * x) := by
  obtain ⟨p, hp, pa⟩ := spare a
  refine .single ⟨of b * (of p * x), ⟨p, b, hp, hb, rfl⟩,
    p * a⁻¹, b, fun e ↦ pa (mul_inv_eq_one.mp e), hb, ?_⟩
  simp [map_mul, mul_assoc]

-- Move sideways in each first-factor panel before joining the two second-factor tails.
private theorem second_link (spare : ∀ t : G false, ∃ p : G false, p ≠ 1 ∧ p ≠ t)
    (reserve : ∀ t : G true, ∃ p : G true, p ≠ 1 ∧ p ≠ t) (b : G true) (x : CoprodI G) :
    Linked G x (of b * x) := by
  obtain ⟨p, hp, pb⟩ := reserve b; obtain ⟨a, ha, _⟩ := spare 1
  have start := first_link G spare hp a⁻¹ x
  have finish := first_link G spare hp a (of a⁻¹ * (of b * x))
  have bridge : Linked G (of a⁻¹ * x) (of a⁻¹ * (of b * x)) := by
    refine .single ⟨of p * x, ⟨a, p, ha, hp, ?_⟩, a, p * b⁻¹, ha,
      fun e ↦ pb (mul_inv_eq_one.mp e), ?_⟩ <;>
      simp [map_mul, mul_assoc]
  exact start.trans (bridge.trans (by simpa using finish))

private theorem univ_of_spare (spare : ∀ i (t : G i), ∃ p : G i, p ≠ 1 ∧ p ≠ t) :
    IsUniversal (digraph G) := by
  apply (universal_iff_common_successors _).mpr
  have fromOne (g : CoprodI G) : Linked G 1 g := by
    induction g using CoprodI.induction_left with
    | one => exact .refl
    | @mul i a x ih =>
      cases i with
      | false => exact ih.trans (first_link G (spare false) (spare true 1).choose_spec.1 a x)
      | true => exact ih.trans (second_link G (spare false) (spare true) a x)
  intro x y _ _
  let _ : Std.Symm (fun a b ↦ ∃ z, (digraph G).Adj a z ∧ (digraph G).Adj b z) :=
    ⟨fun _ _ ⟨z, ha, hb⟩ ↦ ⟨z, hb, ha⟩⟩
  exact (Std.Symm.symm _ _ (fromOne x)).trans (fromOne y)

/-- **Sharp branching threshold for universal reachability in the two-factor construction.**
If both groups are nontrivial, the alternating reachability relation of the free-product
digraph is universal if and only if each group has at least three elements.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1 and Fig. 3, pp. 4–6](https://arxiv.org/pdf/1110.2945v2#page=6),
for sufficiency at finite tree degrees at least three. Sufficiency for infinite factors and
necessity of the threshold for nontrivial factors in this construction are proved here. -/
theorem universal_iff_spare [∀ i, Nontrivial (G i)] : IsUniversal (digraph G) ↔
    ∀ i (t : G i), ∃ p : G i, p ≠ 1 ∧ p ≠ t := by
  refine ⟨?_, univ_of_spare G⟩
  intro univ i t
  by_contra! no
  let π : CoprodI G →* G i := lift (Pi.mulSingle i (MonoidHom.id (G i)))
  have advance {x y} (h : (digraph G).Adj x y) : π y = t * π x := by
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    cases i with
    | false => simp [π, map_mul, lift_of, no a ha]
    | true => simp [π, map_mul, lift_of, no b hb]
  obtain ⟨a, ha⟩ := exists_ne (1 : G false); obtain ⟨b, hb⟩ := exists_ne (1 : G true)
  have out (x : CoprodI G) : ∃ y, (digraph G).Adj x y := ⟨_, a, b, ha, hb, rfl⟩
  obtain ⟨c, hc⟩ := exists_ne (1 : G i)
  have path := (universal_iff_common_successors _).mp univ 1 (of c) (out 1) (out _)
  have stable (x y) (h : ∃ z, (digraph G).Adj x z ∧ (digraph G).Adj y z) : π x = π y := by
    obtain ⟨z, hx, hy⟩ := h
    exact mul_left_cancel ((advance hx).symm.trans (advance hy))
  have eq : Relation.ReflTransGen Eq (π 1) (π (of c)) :=
    Relation.ReflTransGen.lift π stable 1 (of c) path
  rw [Relation.reflTransGen_eq_self] at eq
  exact hc ((of_leftInverse i c).symm.trans (eq.symm.trans π.map_one))

/-! ## Symmetries of the reduced words -/

private abbrev Colors := ∀ (_ : ℕ) (i : Bool), Equiv.Perm (G i)
private abbrev Fixes (P : Colors G) := ∀ n i, P n i 1 = 1

-- Recolor each letter by its factor and its distance from the end of the word. The identity
-- stays fixed, so neither the length nor the sequence of factor indices changes.
private def paintAux (P : Colors G) (hP : Fixes G P) (w : Word G) :
    {v : Word G // v.fstIdx = w.fstIdx ∧ v.toList.length = w.toList.length} :=
  Word.consRecOn (motive := fun w ↦ {v : Word G // v.fstIdx = w.fstIdx ∧
    v.toList.length = w.toList.length}) w ⟨Word.empty, rfl, rfl⟩
    fun i m t ht hm u ↦ ⟨Word.cons (P t.toList.length i m) u.1 (fun e ↦ ht (u.2.1.symm.trans e))
      (fun eq ↦ hm ((P _ i).injective (eq.trans (hP _ i).symm))),
      by simp, by simpa using u.2.2⟩

private abbrev paint (P : Colors G) (hP : Fixes G P) (w : Word G) := (paintAux G P hP w).1

private theorem paint_cons (P : Colors G) (hP : Fixes G P) {i} (a : G i) (w : Word G) (hi hn) :
    paint G P hP (Word.cons a w hi hn) = Word.cons (P w.toList.length i a) (paint G P hP w)
      ((paintAux G P hP w).2.1 ▸ hi)
      (fun eq ↦ hn ((P _ i).injective (eq.trans (hP _ i).symm))) := rfl

private theorem unpaint (P Q : Colors G) (hP : Fixes G P) (hQ : Fixes G Q)
    (inverse : ∀ n i x, Q n i (P n i x) = x) (w : Word G) : paint G Q hQ (paint G P hP w) = w := by
  induction w using Word.consRecOn with
  | empty => rfl
  | cons i m t ht hm ih =>
    apply Word.ext
    simp only [paint_cons, Word.cons_toList, ih]
    have len : (paint G P hP t).toList.length = t.toList.length := (paintAux G P hP t).2.2
    rw [len, inverse]

private def paintPerm (P : Colors G) (hP : Fixes G P) : Equiv.Perm (Word G) :=
  let hinv : Fixes G (fun n i ↦ (P n i).symm) := fun n i ↦ (P n i).symm_apply_eq.mpr (hP n i).symm
  { toFun := paint G P hP
    invFun := paint G (fun n i ↦ (P n i).symm) hinv
    left_inv := unpaint G _ _ _ _ (fun n i ↦ (P n i).left_inv)
    right_inv := unpaint G _ _ _ _ (fun n i ↦ (P n i).right_inv) }

variable [∀ i, DecidableEq (G i)]

private def coordinatePerm (P : Colors G) (hP : Fixes G P) : Equiv.Perm (CoprodI G) :=
  Word.equiv.trans ((paintPerm G P hP).trans Word.equiv.symm)

private theorem coord_apply (P : Colors G) (hP : Fixes G P) (x : CoprodI G) :
    coordinatePerm G P hP x = (paint G P hP (Word.equiv x)).prod := rfl

private theorem word_mul {i} (m : G i) (x : CoprodI G) :
    Word.equiv (of m * x) = of m • (Word.equiv x : Word G) := by
  change (of m * x) • (Word.empty : Word G) = of m • (x • Word.empty)
  rw [mul_smul]

private theorem paint_rcons (P : Colors G) (hP : Fixes G P) {i} (p : Word.Pair G i) :
    (paint G P hP (Word.rcons p)).prod = of (P p.tail.toList.length i p.head) *
      (paint G P hP p.tail).prod := by
  by_cases one : p.head = 1
  · simp [Word.rcons, one, hP]
  · simp only [Word.rcons, dite_eq_right one, paint_cons]; exact Word.prod_cons ..

-- Factor moves change just the head of the unique factor-specific decomposition. After
-- recoloring, the quotient of the two new heads is again a nonidentity letter.
private theorem coord_step (P : Colors G) (hP : Fixes G P) {i} (m : G i) (hm : m ≠ 1)
    (x : CoprodI G) : ∃ k : G i, k ≠ 1 ∧ coordinatePerm G P hP (of m * x) =
      of k * coordinatePerm G P hP x := by
  let w : Word G := Word.equiv x
  let p := Word.equivPair i w
  let perm := P p.tail.toList.length i
  have old : coordinatePerm G P hP x = of (perm p.head) * (paint G P hP p.tail).prod := by
    rw [coord_apply]; change (paint G P hP w).prod = _
    have eq : Word.rcons p = w := (Word.equivPair i).symm_apply_apply w
    conv_lhs => rw [← eq, paint_rcons]
  have new : coordinatePerm G P hP (of m * x) =
      of (perm (m * p.head)) * (paint G P hP p.tail).prod := by
    rw [coord_apply, word_mul, Word.of_smul_def, paint_rcons]
  refine ⟨perm (m * p.head) * (perm p.head)⁻¹, ?_, ?_⟩
  · intro eq; have h := perm.injective (mul_inv_eq_one.mp eq)
    exact hm (mul_right_cancel (b := p.head) (h.trans (one_mul _).symm))
  · rw [new, old]; simp [map_mul, mul_assoc]

private theorem coord_forward (P : Colors G) (hP : Fixes G P) {x y : CoprodI G}
    (edge : (digraph G).Adj x y) :
    (digraph G).Adj (coordinatePerm G P hP x) (coordinatePerm G P hP y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := edge
  obtain ⟨c, hc, e₁⟩ := coord_step G P hP a ha x
  obtain ⟨d, hd, e₂⟩ := coord_step G P hP b hb (of a * x)
  exact ⟨c, d, hc, hd, by rw [e₂, e₁]⟩

private theorem coord_auto (P : Colors G) (hP : Fixes G P) :
    IsAutomorphism (digraph G) (coordinatePerm G P hP) := by
  intro x y; refine ⟨fun edge ↦ ?_, coord_forward G P hP⟩
  let Q : Colors G := fun n i ↦ (P n i).symm
  have hQ : Fixes G Q := fun n i ↦ (P n i).symm_apply_eq.mpr (hP n i).symm
  have cancel (z : CoprodI G) : coordinatePerm G Q hQ (coordinatePerm G P hP z) = z := by
    exact (coordinatePerm G P hP).symm_apply_apply z
  simpa only [cancel] using coord_forward G Q hQ edge

private theorem word_one : Word.equiv (1 : CoprodI G) = Word.empty := by
  change (1 : CoprodI G) • (Word.empty : Word G) = _
  rw [one_smul]

private def twoLetters (w : Word G) (hw : w.fstIdx ≠ some false) {a : G false} {b : G true}
    (ha : a ≠ 1) (hb : b ≠ 1) :=
  Word.cons b (Word.cons a w hw ha) (by simp) hb

private theorem word_pair (x : CoprodI G) (hx : (Word.equiv x).fstIdx ≠ some false)
    {a : G false} {b : G true} (ha : a ≠ 1) (hb : b ≠ 1) :
    Word.equiv (of b * (of a * x)) = twoLetters G _ hx ha hb := by
  rw [word_mul, word_mul]; unfold twoLetters; rw [Word.cons_eq_smul, Word.cons_eq_smul]

-- After translating the initial vertex to the identity, every successive pair of letters
-- prepends without cancellation; the next first-factor move always meets the other factor.
private theorem path_shape {s : ℕ} (x : ℕ → CoprodI G) (h0 : x 0 = 1)
    (h : ∀ i < s, (digraph G).Adj (x i) (x (i + 1))) {i : ℕ} (hi : i ≤ s) :
    (Word.equiv (x i)).fstIdx ≠ some false ∧ (Word.equiv (x i)).toList.length = 2 * i := by
  induction i with
  | zero => rw [h0, word_one]; exact ⟨nofun, rfl⟩
  | succ i ih =>
    obtain ⟨a, b, ha, hb, step⟩ := h i (by omega)
    obtain ⟨idx, len⟩ := ih (by omega)
    rw [step, word_pair G _ idx ha hb]
    simp [twoLetters, len, Nat.mul_add]

private theorem coord_pair (P : Colors G) (hP : Fixes G P) (x : CoprodI G)
    (hx : (Word.equiv x).fstIdx ≠ some false) {a : G false} {b : G true} (ha : a ≠ 1) (hb : b ≠ 1) :
    let n := (Word.equiv x).toList.length
    coordinatePerm G P hP (of b * (of a * x)) = of (P (n + 1) true b) *
      (of (P n false a) * coordinatePerm G P hP x) := by
  dsimp only
  rw [coord_apply, word_pair G _ hx ha hb]
  simp only [twoLetters, paint_cons, Word.prod_cons, Word.cons_toList, List.length_cons,
    coord_apply]

omit [∀ i, DecidableEq (G i)] in
private theorem right_auto (g : CoprodI G) : IsAutomorphism (digraph G) (Equiv.mulRight g) := by
  intro x y; constructor
  · rintro ⟨a, b, ha, hb, h⟩; refine ⟨a, b, ha, hb, ?_⟩
    change y * g = of b * (of a * (x * g)) at h
    exact mul_right_cancel (b := g) (by simpa only [mul_assoc] using h)
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, hb, by simp [mul_assoc]⟩

private def letterSwap {H : Type} [DecidableEq H] {s : ℕ} (a b : Fin s → H) (n : ℕ) :
    Equiv.Perm H :=
  if h : n / 2 < s then Equiv.swap (a ⟨n / 2, h⟩) (b ⟨n / 2, h⟩) else Equiv.refl _

private theorem swap_fixes {H : Type} [One H] [DecidableEq H] {s : ℕ} (a b : Fin s → H)
    (ha : ∀ i, a i ≠ 1) (hb : ∀ i, b i ≠ 1) (n : ℕ) : letterSwap a b n 1 = 1 := by
  unfold letterSwap; split
  · exact Equiv.swap_apply_of_ne_of_ne (ha _).symm (hb _).symm
  · rfl

private theorem swap_matches {H : Type} [DecidableEq H] {s : ℕ} (a b : Fin s → H)
    (i : Fin s) (n : ℕ) (h : n / 2 = i.val) : letterSwap a b n (a i) = b i := by
  simp [letterSwap, h, i.isLt]

omit [∀ i, DecidableEq (G i)] in
/-- **High arc transitivity of the free-product digraph.** Any two directed $s$-arcs are
matched pointwise by a single digraph automorphism, including for $s=0$. The two factors
can be arbitrary groups.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1, pp. 4–5](https://arxiv.org/pdf/1110.2945v2#page=5), for finite
tree degrees at least three. The assertion for arbitrary factors in these coordinates is
proved here. -/
theorem highlyArcTransitive : IsHighlyArcTransitive (digraph G) := by
  classical
  intro s x y hx hy
  let X := fun i ↦ x i * (x 0)⁻¹
  let Y := fun i ↦ y i * (y 0)⁻¹
  have x0 : X 0 = 1 := mul_inv_cancel _
  have y0 : Y 0 = 1 := mul_inv_cancel _
  have xarc (i : ℕ) (h : i < s) : (digraph G).Adj (X i) (X (i + 1)) :=
    (right_auto G _ _ _).mpr (hx.1 _ h)
  have yarc (i : ℕ) (h : i < s) : (digraph G).Adj (Y i) (Y (i + 1)) :=
    (right_auto G _ _ _).mpr (hy.1 _ h)
  choose a b ha hb hX using fun i : Fin s ↦ xarc i i.isLt
  choose c d hc hd hY using fun i : Fin s ↦ yarc i i.isLt
  -- At depths 2i and 2i+1 swap the source letters of step i with their target letters.
  let P : Colors G := fun n i ↦ match i with
    | false => letterSwap a c n
    | true => letterSwap b d n
  have fixed : Fixes G P := by
    intro n i; cases i
    · exact swap_fixes a c ha hc n
    · exact swap_fixes b d hb hd n
  let T := coordinatePerm G P fixed
  have matchAt {i : ℕ} (hi : i ≤ s) : T (X i) = Y i := by
    induction i with
    | zero => rw [x0, y0]; change (paint G P fixed (Word.equiv 1)).prod = 1; rw [word_one]; rfl
    | succ i ih =>
      let j : Fin s := ⟨i, by omega⟩
      obtain ⟨idx, len⟩ := path_shape G X x0 xarc (show i ≤ s by omega)
      rw [hX j, hY j]; change coordinatePerm G P fixed (of (b j) * (of (a j) * X i)) = _
      rw [coord_pair G P fixed _ idx (ha j) (hb j), len]
      have A : P (2 * i) false (a j) = c j := swap_matches a c j _ (by dsimp [j]; omega)
      have B : P (2 * i + 1) true (b j) = d j := swap_matches b d j _ (by dsimp [j]; omega)
      rw [A, B]; exact congrArg (fun z ↦ of (d j) * (of (c j) * z)) (ih (by omega))
  let σ := ((Equiv.mulRight (x 0)⁻¹).trans T).trans (Equiv.mulRight (y 0))
  refine ⟨σ, ?_, ?_⟩
  · intro u v
    exact (right_auto G _ _ _).trans ((coord_auto G P fixed _ _).trans (right_auto G _ _ _))
  · intro i hi; change T (X i) * y 0 = y i; rw [matchAt hi]; simp [Y, mul_assoc]

/-- **A directed walk has two reduced syllables per step.** If $x_0,\ldots,x_s$ is a directed
walk, the reduced word for $x_s x_0^{-1}$ has length $2s$. In particular no positive-length
directed walk is closed. This includes walks of length two without any nonbacktracking assumption.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, proof of Theorem 2.1, p. 5](https://arxiv.org/pdf/1110.2945v2#page=5), for
the corresponding path alternating given and intermediate tree edges. The exact reduced-word
formula is proved here. -/
theorem walk_length (s : ℕ) (x : ℕ → CoprodI G) (h : ∀ i < s, (digraph G).Adj (x i) (x (i + 1))) :
    (Word.equiv (x s * (x 0)⁻¹)).toList.length = 2 * s ∧ (0 < s → x s ≠ x 0) := by
  have len := (path_shape G (fun i ↦ x i * (x 0)⁻¹) (mul_inv_cancel _)
    (fun i hi ↦ (right_auto G _ _ _).mpr (h i hi)) (le_refl s)).2
  refine ⟨len, ?_⟩; intro pos eq
  change (Word.equiv (x s * (x 0)⁻¹)).toList.length = 2 * s at len
  rw [eq, mul_inv_cancel, word_one] at len; change 0 = 2 * s at len; omega

omit [∀ i, DecidableEq (G i)] in
private theorem asymmetric {x y : CoprodI G} (xy : (digraph G).Adj x y) :
    ¬ (digraph G).Adj y x := by
  classical
  intro yx
  let p : ℕ → CoprodI G := fun i ↦ if i = 1 then y else x
  apply (walk_length G 2 p _).2 (by decide) rfl
  intro i hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact xy
  · exact yx

/-! ## Counting neighbors and realizing composite degrees -/

private abbrev Steps := {a : G false // a ≠ 1} × {b : G true // b ≠ 1}
private def multiplier (p : Steps G) : CoprodI G := of p.2.val * of p.1.val

omit [∀ i, DecidableEq (G i)] in
private theorem multiplier_inj : Function.Injective (multiplier G) := by
  classical
  have letters (p : Steps G) :
      (Word.equiv (multiplier G p)).toList = [⟨true, p.2.val⟩, ⟨false, p.1.val⟩] := by
    rw [multiplier, ← mul_one (of p.1.val),
      word_pair G 1 (by rw [word_one]; exact nofun) p.1.2 p.2.2]
    simp only [twoLetters, Word.cons_toList, word_one, Word.empty_toList]
  intro p q eq
  have words := congrArg (fun z : CoprodI G ↦ (Word.equiv z).toList) eq
  have := (letters p).symm.trans (words.trans (letters q))
  have both : p.2.val = q.2.val ∧ p.1.val = q.1.val := by simpa using this
  exact Prod.ext (Subtype.ext both.2) (Subtype.ext both.1)

omit [∀ i, DecidableEq (G i)] in
private theorem step_iff (x y : CoprodI G) :
    (digraph G).Adj x y ↔ ∃ p : Steps G, multiplier G p * x = y := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), mul_assoc ..⟩
  · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a.val, b.val, a.2, b.2, mul_assoc ..⟩

omit [∀ i, DecidableEq (G i)] in
/-- **Exact degrees in the free-product digraph.** With finite factors of orders $a$ and $b$,
every vertex has $(a-1)(b-1)$ distinct successors and the same number of predecessors.
The formula also holds for a trivial factor, in which case there are no arcs.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1, pp. 4–5](https://arxiv.org/pdf/1110.2945v2#page=4), for the
degree product at tree degrees at least three. The count for all finite factors is proved here. -/
theorem degrees [∀ i, Finite (G i)] (x : CoprodI G) :
    let n := (Nat.card (G false) - 1) * (Nat.card (G true) - 1)
    {y | (digraph G).Adj x y}.Finite ∧ {y | (digraph G).Adj y x}.Finite ∧
      {y | (digraph G).Adj x y}.ncard = n ∧ {y | (digraph G).Adj y x}.ncard = n := by
  classical
  let _ (i : Bool) : Fintype (G i) := Fintype.ofFinite _
  intro n
  have cards (i : Bool) : Fintype.card {a : G i // a ≠ 1} = Fintype.card (G i) - 1 := by
    rw [Fintype.card_subtype_compl (· = 1)]; simp
  have num : Nat.card (Steps G) = n := by
    dsimp [n]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, cards]
  have out : {y | (digraph G).Adj x y} = Set.range (fun p : Steps G ↦ multiplier G p * x) :=
    Set.ext (fun y ↦ step_iff G x y)
  have inc : {y | (digraph G).Adj y x} = Set.range (fun p : Steps G ↦ (multiplier G p)⁻¹ * x) := by
    ext y; change (digraph G).Adj y x ↔ _; rw [step_iff]
    exact exists_congr fun p ↦ by rw [inv_mul_eq_iff_eq_mul, eq_comm]
  rw [out, inc]; refine ⟨Set.finite_range _, Set.finite_range _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective (fun i j h ↦ multiplier_inj G (mul_right_cancel h)), num]
  · rw [Set.ncard_range_of_injective
      (fun i j h ↦ multiplier_inj G (inv_injective (mul_right_cancel h))), num]

omit [∀ i, DecidableEq (G i)] in
private theorem infinite_vertices {a : G false} {b : G true} (ha : a ≠ 1) (hb : b ≠ 1) :
    Infinite (CoprodI G) := by
  classical
  let t : CoprodI G := of b * of a
  have shape (n : ℕ) : (Word.equiv (t ^ n)).toList.length = 2 * n :=
    (path_shape G (fun j ↦ t ^ j) (pow_zero _)
      (fun i _ ↦ ⟨a, b, ha, hb, by rw [pow_succ']; exact mul_assoc ..⟩) (le_refl n)).2
  apply Infinite.of_injective (fun n : ℕ ↦ t ^ n)
  intro i j eq; have h := congrArg (fun g : CoprodI G ↦ (Word.equiv g).toList.length) eq
  change (Word.equiv (t ^ i)).toList.length = (Word.equiv (t ^ j)).toList.length at h
  rw [shape, shape] at h; omega

private abbrev CyclicFactors (m n : ℕ) (i : Bool) :=
  Multiplicative (ZMod ((if i then n else m) + 1))

/-- **Infinite universal highly arc-transitive digraphs of every composite degree.** For any
$m,n\ge2$, there is an infinite digraph without loops or opposite arcs whose in- and out-degrees
are both $mn$ everywhere. Every two directed arcs are linked by an alternating walk, and any two
$s$-arcs are in the same automorphism orbit for every $s\ge0$.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Theorem 2.1, pp. 4–6](https://arxiv.org/pdf/1110.2945v2#page=4), for the
whole family of composite degrees. Their biregular-tree construction is expressed here in
free-product coordinates; its absence of 2-cycles is proved here. -/
theorem exists_of_factors (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (V : Type) (D : Digraph V), Infinite V ∧ (∀ x y, D.Adj x y → ¬ D.Adj y x) ∧
      (∀ x, {y | D.Adj x y}.Finite ∧ {y | D.Adj y x}.Finite ∧
        {y | D.Adj x y}.ncard = m * n ∧ {y | D.Adj y x}.ncard = m * n) ∧
      IsHighlyArcTransitive D ∧ IsUniversal D := by
  classical
  let H := CyclicFactors m n
  have card (i : Bool) : Fintype.card (H i) = (if i then n else m) + 1 := by
    exact (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card _)
  have spare (i : Bool) (z : H i) : ∃ p : H i, p ≠ 1 ∧ p ≠ z := by
    have small : ({1, z} : Finset (H i)).card ≤ 2 := Finset.card_le_two
    have big : 2 < Fintype.card (H i) := by rw [card]; cases i <;> simp <;> omega
    obtain ⟨p, _, avoid⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := {1, z}) (t := Finset.univ)
      (by rw [Finset.card_univ]; omega)
    exact ⟨p, by simpa using avoid⟩
  have inf := infinite_vertices H (spare false 1).choose_spec.1 (spare true 1).choose_spec.1
  refine ⟨CoprodI H, digraph H, inf,
    fun _ _ ↦ asymmetric H, ?_, highlyArcTransitive H, univ_of_spare H spare⟩
  intro x
  simpa only [Nat.card_eq_fintype_card, card, Bool.false_eq_true, ite_false, ite_true,
    Nat.add_sub_cancel] using degrees H x

end MathlibExt.Combinatorics.BiregularEdgeDigraph

namespace MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

/-- **A locally finite universal highly arc-transitive digraph exists.** There is a nonempty
digraph with no loops, opposite arcs or isolated vertices and with finite in- and out-degrees.
For every $s\ge0$, any two $s$-arcs are matched pointwise by an automorphism. Every pair
of arcs occurs as the first and last arcs of an alternating walk.

Sources:
- Open Problem Garden, problem 677, [*Universal highly arc transitive digraphs*](https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs),
  for the question of Cameron, Praeger and Wormald (not read; unverified).
- DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
  [Theorem 2.1, pp. 4–6](https://arxiv.org/pdf/1110.2945v2#page=4),
  for its affirmative answer; the absence of 2-cycles required here is proved here. -/
public theorem universalHighlyArcTransitiveExists_holds : universalHighlyArcTransitiveExists := by
  obtain ⟨V, D, inf, asymm, degrees, hat, univ⟩ :=
    MathlibExt.Combinatorics.BiregularEdgeDigraph.exists_of_factors 2 2 le_rfl le_rfl
  let _ : Infinite V := inf
  refine ⟨V, D, inferInstance, asymm, ?_, fun v ↦ ⟨(degrees v).1, (degrees v).2.1⟩, hat, univ⟩
  intro v
  have pos : 0 < {w | D.Adj v w}.ncard := by rw [(degrees v).2.2.1]; decide
  obtain ⟨w, adj⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  exact ⟨w, Or.inl adj⟩

end MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted
