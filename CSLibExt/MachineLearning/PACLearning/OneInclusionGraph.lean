/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.VCDim
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.InformationTheory.Hamming

@[expose] public section

set_option autoImplicit false

namespace OneInclusion

/-- The one-inclusion graph of a finite family `S` of labelings `ι → Bool`, with `ι` finite:
its vertices are the members of `S`, and two of them are adjacent when their Hamming distance
is 1, that is, when they differ in exactly one coordinate. -/
noncomputable def graph {ι : Type*} [Fintype ι] (S : Finset (ι → Bool)) :
    SimpleGraph S where
  Adj f g := hammingDist f.val g.val = 1
  symm := ⟨fun f g h ↦ by simpa only [hammingDist_comm] using h⟩
  loopless := ⟨fun f h ↦ by simp at h⟩

/-- An edge in direction `i` changes exactly the label at `i`. -/
def inDirection {ι : Type*} (f g : ι → Bool) (i : ι) : Prop :=
  f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j

/-- Boolean labelings represented as a finite family of positive subsets. -/
noncomputable def positiveFamily {ι : Type*} [Fintype ι]
    (S : Finset (ι → Bool)) : Finset (Finset ι) := by
  classical
  exact S.image fun f ↦ Finset.univ.filter fun i ↦ f i = true

/-- The number of edges whose tail is `v` in the directed graph `D`. -/
noncomputable def outdegree {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w ↦ D.Adj v w).card

/-- Distinct sample points together with the test point. -/
noncomputable def points {X : Type*} {m : ℕ} (s : Fin m → X × Bool) (x : X) :
    Finset X := by
  classical
  exact insert x (Finset.univ.image fun j ↦ (s j).1)

/-- The test point viewed as a coordinate of the finite restriction. -/
noncomputable def testCoordinate {X : Type*} {m : ℕ} (s : Fin m → X × Bool) (x : X) :
    points s x := by
  classical
  exact ⟨x, Finset.mem_insert_self x _⟩

/-- Restricted labelings, deduplicated independently of their realizing concepts. -/
noncomputable def labelings {X : Type*} (C : Set (X → Bool)) (U : Finset X) :
    Finset (U → Bool) := by
  classical
  exact Finset.univ.filter fun f ↦ ∃ c ∈ C, ∀ u : U, f u = c u.val

/-- Vertices of the restriction that agree with every labeled sample point. -/
noncomputable def consistent {X : Type*} (C : Set (X → Bool)) {m : ℕ}
    (s : Fin m → X × Bool) (x : X) : Finset (labelings C (points s x)) := by
  classical
  exact Finset.univ.filter fun f ↦
    ∀ j, ∀ u : points s x, u.val = (s j).1 → f.val u = (s j).2


end OneInclusion

end

public section

namespace OneInclusion

private theorem dir_unique {ι : Type*} {f g : ι → Bool} {i j : ι}
    (hi : inDirection f g i) (hj : inDirection f g j) : i = j :=
  by_contra fun h => hi.1 (hj.2 i h)

private theorem dir_symm {ι : Type*} {f g : ι → Bool} {i : ι} (h : inDirection f g i) :
    inDirection g f i := ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

private theorem bool_other {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem neighbor_unique {ι : Type*} {f g h : ι → Bool} {i : ι}
    (hg : inDirection f g i) (hh : inDirection f h i) : g = h := by
  funext j
  by_cases e : j = i
  · subst j; exact bool_other hg.1 hh.1
  · exact (hg.2 j e).symm.trans (hh.2 j e)

/-- **One-inclusion edges have one direction.** Two restricted labelings are adjacent exactly
when there is a unique coordinate at which they disagree and all other coordinates agree.

Source: Aden-Ali et al., [*The One-Inclusion Graph Algorithm is not Always Optimal*, §3,
Definition 3.2](https://arxiv.org/pdf/2212.09270#page=9). -/
theorem adj_iff_unique_direction {ι : Type*} [Fintype ι] (S : Finset (ι → Bool)) (f g : S) :
    (graph S).Adj f g ↔ ∃! i, inDirection f.val g.val i := by
  classical
  change (Finset.univ.filter fun i => f.val i ≠ g.val i).card = 1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have lookup (j : ι) : f.val j ≠ g.val j ↔ j = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        (Finset.ext_iff.mp hi j)
    have hdir : inDirection f.val g.val i := ⟨(lookup i).mpr rfl, fun j hj =>
      by_contra fun ne => hj ((lookup j).mp ne)⟩
    exact ⟨i, hdir, fun _ other => dir_unique other hdir⟩
  · rintro ⟨i, hi, _⟩
    refine ⟨i, ?_⟩; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun ne => h (hi.2 j ne), fun e => e ▸ hi.1⟩

/-- **Prediction with one coordinate hidden.** Starting with a realized labeling, reverse its
label at the hidden coordinate exactly when it has an outgoing neighbor in that direction.
For an orientation this returns the label at the head of the ambiguous edge.

Source: Aden-Ali et al., [*The One-Inclusion Graph Algorithm is not Always Optimal*,
§3, Algorithm 1](https://arxiv.org/pdf/2212.09270#page=10), for the head-label rule. -/
@[expose] noncomputable def hiddenLabel {ι : Type*} {S : Finset (ι → Bool)}
    (D : Digraph S) (f : S) (i : ι) : Bool := by
  classical
  exact if ∃ g, D.Adj f g ∧ inDirection f.val g.val i then !(f.val i) else f.val i

private theorem wrong_iff {ι : Type*} {S : Finset (ι → Bool)}
    (D : Digraph S) (f : S) (i : ι) : hiddenLabel D f i ≠ f.val i ↔
      ∃ g, D.Adj f g ∧ inDirection f.val g.val i := by
  classical
  unfold hiddenLabel; split <;> simp_all

open Classical in
/-- **The number of leave-one-coordinate-out errors equals the outdegree.** For a realized
Boolean labeling and an orientation of its one-inclusion graph, hiding each coordinate in
turn causes one mistake per outgoing edge. Thus any bound on outdegree bounds this error
count, without an assumption on the distribution of coordinates.

Source: Aden-Ali et al., [§3, Definitions 3.2–3.3 and Algorithm 1](https://arxiv.org/pdf/2212.09270#page=9),
for the graph, outdegree and prediction rule of Haussler, Littlestone and Warmuth. The exact
count for binary labelings in this representation is proved here. -/
theorem card_hiddenLabel_errors {ι : Type*} [Fintype ι] {S : Finset (ι → Bool)} (D : Digraph S)
    (hD : ∀ f g : S, D.Adj f g → (graph S).Adj f g) (f : S) :
    (Finset.univ.filter fun i => hiddenLabel D f i ≠ f.val i).card = outdegree D f := by
  classical
  let bad := Finset.univ.filter fun i => hiddenLabel D f i ≠ f.val i
  have arc (i) (hi : i ∈ bad) := (wrong_iff D f i).mp (Finset.mem_filter.mp hi).2
  change bad.card = (Finset.univ.filter (D.Adj f)).card
  apply Finset.card_bij (fun i hi => (arc i hi).choose)
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (arc i hi).choose_spec.1⟩
  · intro i hi j hj e
    apply dir_unique (arc i hi).choose_spec.2
    rw [e]; exact (arc j hj).choose_spec.2
  · intro g hg
    have fg := (Finset.mem_filter.mp hg).2
    obtain ⟨i, hdir, _⟩ := (adj_iff_unique_direction S f g).mp (hD f g fg)
    have hi : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (wrong_iff D f i).mpr
      ⟨g, fg, hdir⟩⟩
    exact ⟨i, hi, Subtype.ext (neighbor_unique (arc i hi).choose_spec.2 hdir)⟩

open Classical in
/-- **One-inclusion coordinate predictions with a certified error bound.** If each arc joins
neighboring labelings and every outdegree is at most $d$, then for each realized labeling the
predictions make at most $d$ errors among all choices of the hidden coordinate. In particular
$d$ can be the VC dimension for an orientation with that bound.

Source: Aden-Ali et al., [§3, Theorem 3.5 and Algorithm 1](https://arxiv.org/pdf/2212.09270#page=10),
for the orientation bound and the predictor. Here the bounded orientation is supplied, not
constructed. -/
noncomputable def coordinateRule {ι : Type*} [Fintype ι] {S : Finset (ι → Bool)}
    (D : Digraph S) (hD : ∀ f g : S, D.Adj f g → (graph S).Adj f g)
    {d : ℕ} (bound : ∀ f : S, outdegree D f ≤ d) (f : S) :
    { L : ι → Bool // (Finset.univ.filter fun i => L i ≠ f.val i).card ≤ d } :=
  ⟨hiddenLabel D f, (card_hiddenLabel_errors D hD f).trans_le (bound f)⟩

private theorem agrees_off {X : Type*} {C : Set (X → Bool)} {m : ℕ}
    {s : Fin m → X × Bool} {x : X} {f g : labelings C (points s x)}
    (hf : f ∈ consistent C s x) (hg : g ∈ consistent C s x) :
    ∀ j, j ≠ testCoordinate s x → f.val j = g.val j := by
  classical
  intro j ne
  obtain hx | ⟨k, _, hk⟩ := (Finset.mem_insert.mp j.property).imp_right Finset.mem_image.mp
  · exact (ne (Subtype.ext hx)).elim
  · exact ((Finset.mem_filter.mp hf).2 k j hk.symm).trans
      ((Finset.mem_filter.mp hg).2 k j hk.symm).symm

private theorem nonempty_consistent {X : Type*} {C : Set (X → Bool)} {m : ℕ}
    {s : Fin m → X × Bool} {x : X} (realized : ∃ c ∈ C, ∀ j, c (s j).1 = (s j).2) :
    (consistent C s x).Nonempty := by
  classical
  obtain ⟨c, hc, hs⟩ := realized
  refine ⟨⟨fun u => c u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, fun _ => rfl⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k u hu => ?_⟩⟩
  dsimp; rw [hu, hs]

private theorem head_correct {ι : Type*} {S : Finset (ι → Bool)} {D : Digraph S}
    (asym : ∀ f g : S, D.Adj f g → ¬D.Adj g f) {f g : S} {i : ι}
    (fg : D.Adj f g) (h : inDirection f.val g.val i) :
    hiddenLabel D f i = g.val i ∧ hiddenLabel D g i = g.val i := by
  constructor
  · exact bool_other ((wrong_iff D f i).mpr ⟨g, fg, h⟩).symm h.1
  · by_contra e
    obtain ⟨u, gu, hu⟩ := (wrong_iff D g i).mp e
    have uf : u = f := Subtype.ext (neighbor_unique hu (dir_symm h))
    exact asym f g fg (uf ▸ gu)

private theorem two_vertices {X : Type*} {C : Set (X → Bool)} {m : ℕ}
    {s : Fin m → X × Bool} {x : X} {u v : labelings C (points s x)}
    (hu : u ∈ consistent C s x) (hv : v ∈ consistent C s x)
    (ne : u.val (testCoordinate s x) ≠ v.val (testCoordinate s x)) :
    ∀ z ∈ consistent C s x, z = u ∨ z = v := by
  intro z hz
  let q := testCoordinate s x
  by_cases eq : z.val q = u.val q
  · left; apply Subtype.ext; funext j
    by_cases hj : j = q
    · simpa [hj] using eq
    · exact agrees_off hz hu j hj
  · right
    exact Subtype.ext (neighbor_unique (i := q) ⟨Ne.symm eq, agrees_off hu hz⟩
      ⟨ne, agrees_off hu hv⟩)

open Classical in
/-- **The one-inclusion graph predictor relative to a fixed orientation.** The one-inclusion
graph of a finite Boolean labeling family joins precisely the labelings that differ in one
unique coordinate, its edge direction. An orientation assigns exactly one tail to each edge;
outdegree counts the edges with that tail. For a binary class `C` on an arbitrary domain `X`,
take as given one such orientation for every finite restriction, with outdegree at most the
VC dimension of its positive-set family. On a realizable sample, allowing repeated points,
the predictor returns the observed label if the test point has appeared in the sample.
Otherwise it uses the realized labelings on the distinct sample points and the test point.
The consistent labelings are nonempty; if they agree at the test point, it returns that label.
If they disagree, there are exactly two, joined by an edge in the test-point direction,
and it returns the label of the head in the supplied orientation.
Source: D. Haussler, N. Littlestone and M. K. Warmuth, "Predicting {0, 1}-Functions on Randomly
Drawn Points", Information and Computation, 1994. -/
noncomputable def predictor {X : Type*} (C : Set (X → Bool))
    (orient : ∀ U : Finset X, Digraph (labelings C U))
    (orientation : ∀ U, ∀ f g : labelings C U,
      (graph (labelings C U)).Adj f g ↔ (orient U).Adj f g ∨ (orient U).Adj g f)
    (asymmetric : ∀ U, ∀ f g : labelings C U,
      (orient U).Adj f g → ¬ (orient U).Adj g f)
    (bounded : ∀ U, ∀ f : labelings C U,
      outdegree (orient U) f ≤ (positiveFamily (labelings C U)).vcDim) :
    {predict : ∀ m : ℕ, (Fin m → X × Bool) → X → Bool //
      (∀ (ι : Type*) [Fintype ι] (S : Finset (ι → Bool)), ∀ f g : S,
        (graph S).Adj f g ↔ ∃! i, inDirection f.val g.val i) ∧
      ∀ m s x, (∃ c ∈ C, ∀ j, c (s j).1 = (s j).2) →
        (∀ j, x = (s j).1 → predict m s x = (s j).2) ∧
        ((∀ j, x ≠ (s j).1) →
          let U := points s x
          let q := testCoordinate s x
          let T := consistent C s x
          T.Nonempty ∧
          (∀ b : Bool, (∀ f ∈ T, f.val q = b) → predict m s x = b) ∧
          ((∃ f ∈ T, ∃ g ∈ T, f.val q ≠ g.val q) →
            ∃ tail ∈ T, ∃ head ∈ T,
              tail ≠ head ∧
              (∀ f ∈ T, f = tail ∨ f = head) ∧
              (graph (labelings C U)).Adj tail head ∧
              inDirection tail.val head.val q ∧
              (orient U).Adj tail head ∧
              predict m s x = head.val q))} := by
  classical
  let predict (m : ℕ) (s : Fin m → X × Bool) (x : X) :=
    if h : (consistent C s x).Nonempty then
      if ∃ j, x = (s j).1 then h.choose.val (testCoordinate s x)
      else (coordinateRule (orient (points s x))
        (fun f g fg => (orientation _ f g).mpr (Or.inl fg)) (bounded (points s x)) h.choose).val
          (testCoordinate s x)
    else false
  refine ⟨predict, fun _ _ S f g => adj_iff_unique_direction S f g, ?_⟩
  intro m s x realized
  have nonempty : (consistent C s x).Nonempty := nonempty_consistent realized
  let f := nonempty.choose
  have hf : f ∈ consistent C s x := nonempty.choose_spec
  let q := testCoordinate s x
  let D := orient (points s x)
  have seen (j : Fin m) (eq : x = (s j).1) : predict m s x = (s j).2 := by
    have yes : ∃ k, x = (s k).1 := ⟨j, eq⟩
    simpa [predict, dite_eq_left nonempty, ite_eq_left yes, f, q] using
      (Finset.mem_filter.mp hf).2 j q eq
  refine ⟨seen, fun unseen => ?_⟩
  dsimp only
  have no : ¬∃ j, x = (s j).1 := fun ⟨j, hj⟩ => unseen j hj
  have result : predict m s x = hiddenLabel D f q := by
    simp [predict, nonempty, no, D, f, q, coordinateRule]
  refine ⟨nonempty, ?_, ?_⟩
  · intro b all_agree
    rw [result, ← all_agree f hf]
    by_contra e
    obtain ⟨g, _, hfg⟩ := (wrong_iff D f q).mp e
    have hg : g ∈ consistent C s x := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      intro j u hu
      have ne : u ≠ q := fun he => unseen j (by simpa [he, q, testCoordinate] using hu)
      exact (hfg.2 u ne).symm.trans ((Finset.mem_filter.mp hf).2 j u hu)
    exact hfg.1 ((all_agree f hf).trans (all_agree g hg).symm)
  · rintro ⟨u, hu, v, hv, ne⟩
    have dir : inDirection u.val v.val q := ⟨ne, agrees_off hu hv⟩
    have edge : (graph (labelings C (points s x))).Adj u v :=
      (adj_iff_unique_direction _ u v).mpr ⟨q, dir, fun _ hd => dir_unique hd dir⟩
    have only := two_vertices hu hv ne
    have une : u ≠ v := fun e => ne (e ▸ rfl)
    rcases (orientation _ u v).mp edge with forward | backward
    · refine ⟨u, hu, v, hv, une, only, edge, dir, forward, ?_⟩
      rw [result]
      have hh := head_correct (asymmetric _) forward dir
      rcases only f hf with eq | eq
      · rw [eq]; exact hh.1
      · rw [eq]; exact hh.2
    · refine ⟨v, hv, u, hu, une.symm, fun z hz => (only z hz).symm, edge.symm, dir_symm dir,
        backward, ?_⟩
      rw [result]
      have hh := head_correct (asymmetric _) backward (dir_symm dir)
      rcases only f hf with eq | eq
      · rw [eq]; exact hh.2
      · rw [eq]; exact hh.1

end OneInclusion
