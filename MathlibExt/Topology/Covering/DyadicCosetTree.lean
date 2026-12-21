/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DyadicAffineCoordinates
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.CompactOpen
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic

/-! # The infinite rooted-direction dyadic tree -/
public noncomputable section
open Function Set Topology
namespace DoublingCircle

/-- Two dyadic numbers are `Near` at level $j$ when their difference is an integer
multiple of $2^j$. -/
@[expose]
def Near (j : ℤ) (p q : Dyadic) : Prop :=
  ∃ z : ℤ, q = p + form j z

lemma Near.refl (p : Dyadic) (j : ℤ) : Near j p p :=
  ⟨0, by simp [form]⟩

lemma Near.symm {j p q} (h : Near j p q) : Near j q p := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨-z, by rw [form_neg]; abel⟩

lemma Near.trans {j p q r} (h : Near j p q) (k : Near j q r) : Near j p r := by
  obtain ⟨u, rfl⟩ := h; obtain ⟨v, rfl⟩ := k; exact ⟨u + v, by rw [form_add]; abel⟩

lemma Near.lower {j k p q} (h : Near j p q) (le : k ≤ j) : Near k p q := by
  obtain ⟨z, rfl⟩ := h; exact ⟨_, congrArg (p + ·) (down_form le z)⟩

lemma Near.move {j p q} (h : Near j p q) (g : Aff) :
    Near (g.level + j) (g.offset + unit g.level * p) (g.offset + unit g.level * q) := by
  obtain ⟨z, rfl⟩ := h; exact ⟨z, by rw [mul_add, unit_form]; abel⟩

-- The common ancestor with the zero vertex lies at the smaller of the current height
-- and this (nonpositive) height. Zero itself can follow the zero line all the way.
private def anchor : Dyadic → ℤ
  | .zero => 0
  | .ofOdd _ k _ => min 0 (-k)

private lemma odd_form (n k : ℤ) (h : n % 2 = 1) : Dyadic.ofOdd n k h = form (-k) n :=
  Dyadic.toRat_inj.mp (by rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, rat_form, mul_comm])

private lemma anchor_iff (q : Dyadic) (j : ℤ) : j ≤ anchor q ↔ j ≤ 0 ∧ Near j 0 q := by
  cases q with
  | zero => exact ⟨fun h ↦ ⟨h, Near.refl ..⟩, And.left⟩
  | ofOdd n k hn =>
    change j ≤ min 0 (-k) ↔ _; rw [le_min_iff]; apply and_congr_right; intro _
    rw [odd_form n k hn]; constructor
    · intro le; exact ⟨_, by rw [zero_add]; exact down_form le n⟩
    · rintro ⟨w, eq⟩; rw [zero_add] at eq; by_contra! gt
      have le : -k + 1 ≤ j := by omega
      rw [down_form le w, show -k + 1 = -k + (1 : ℕ) by norm_num, form_down] at eq
      have h := form_inj (-k) eq; simp only [pow_one] at h; omega

private lemma anchor_in (q : Dyadic) : Near (anchor q) 0 q :=
  ((anchor_iff q _).mp le_rfl).2

private lemma anchor_nonpos (q : Dyadic) : anchor q ≤ 0 :=
  ((anchor_iff q _).mp le_rfl).1

private lemma anchors {p q : Dyadic} {j : ℤ} (h : Near j p q) :
    min j (anchor p) = min j (anchor q) := by
  have le {p q : Dyadic} (e : Near j p q) : min j (anchor p) ≤ min j (anchor q) := by
    let l := min j (anchor p); have a : l ≤ j := min_le_left ..
    have b : l ≤ anchor p := min_le_right ..; obtain ⟨u, v⟩ := (anchor_iff p l).mp b
    exact le_min a ((anchor_iff q l).mpr ⟨u, v.trans (e.lower a)⟩)
  exact le_antisymm (le h) (le h.symm)

/-- Pairs of a dyadic label and a real height. -/
abbrev Lines :=
  Σ _q : Dyadic, ℝ

/-- Two labelled heights are identified when the heights agree and the labels are `Near` at the
ceiling of the height. -/
@[expose]
def branches : Setoid Lines where
  r p q := p.2 = q.2 ∧ Near ⌈p.2⌉ p.1 q.1
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, Near.refl ..⟩, fun {_ _} e ↦ ⟨e.1.symm, e.1 ▸ e.2.symm⟩,
      fun {_ _ _} e f ↦ ⟨e.1.trans f.1, e.2.trans (e.1 ▸ f.2)⟩⟩

/-- The quotient of `Lines` by `branches`. -/
@[expose]
def Tree :=
  Quotient branches

/-- The quotient topology on `Tree`. -/
instance treeTopology : TopologicalSpace Tree :=
  inferInstanceAs (TopologicalSpace (Quotient branches))

/-- The point of `Tree` with label $q$ at height $h$. -/
@[expose]
def along (q : Dyadic) (h : ℝ) : Tree :=
  Quotient.mk branches ⟨q, h⟩

/-- The quotient map from `Lines` to `Tree`. -/
@[expose]
def chartLines (p : Lines) :=
  along p.1 p.2

lemma linesQ : IsQuotientMap chartLines := by
  exact @isQuotientMap_quotient_mk' Lines _ branches

lemma alongC (q : Dyadic) : Continuous (along q) :=
  linesQ.continuous.comp (continuous_sigmaMk (i := q))

lemma along_eq (p q : Dyadic) (h k : ℝ) : along p h = along q k ↔ h = k ∧ Near ⌈h⌉ p q :=
  Quotient.eq

lemma along_same {p q h} (e : Near ⌈h⌉ p q) : along p h = along q h :=
  (along_eq ..).mpr ⟨rfl, e⟩

lemma along_surj (x : Tree) : ∃ q h, x = along q h := by
  obtain ⟨⟨q, h⟩, rfl⟩ := linesQ.surjective x; exact ⟨q, h, rfl⟩

/-- The height of a point of `Tree`. -/
@[expose]
def height : Tree → ℝ :=
  Quotient.lift Sigma.snd (fun _ _ e ↦ e.1)

lemma height_at (q : Dyadic) (h : ℝ) : height (along q h) = h := by rfl

lemma heightC : Continuous height :=
  linesQ.continuous_iff.mpr (continuous_sigma_iff.mpr (fun _ ↦ continuous_id))

private def meet (q : Dyadic) (h : ℝ) : ℝ :=
  min h (anchor q : ℤ)

private lemma meet_eq {q r : Dyadic} {h : ℝ} (e : Near ⌈h⌉ q r) : meet q h = meet r h := by
  have eq := congrArg (fun n : ℤ ↦ (n : ℝ)) (anchors e)
  simp only [Int.cast_min] at eq; change min h _ = min h _
  calc
    _ = min h (min (⌈h⌉ : ℝ) (anchor q)) := by
      rw [← min_assoc, min_eq_left (Int.le_ceil h)]
    _ = _ := by rw [eq, ← min_assoc, min_eq_left (Int.le_ceil h)]

private def mid (x : Tree) : ℝ :=
  Quotient.liftOn x (fun p ↦ meet p.1 p.2)
    (by rintro ⟨p, h⟩ ⟨q, k⟩ ⟨e, w⟩; change h = k at e; subst k; exact meet_eq w)

private lemma midC : Continuous mid :=
  linesQ.continuous_iff.mpr
    (continuous_sigma_iff.mpr fun q ↦
      (show Continuous (fun t : ℝ ↦ min t (anchor q : ℝ)) from
        continuous_id.min continuous_const))

private def downTo (t : unitInterval) (q : Dyadic) (h : ℝ) :=
  (1 - t.val) * h + t.val * meet q h

private lemma down_le (t : unitInterval) (q : Dyadic) (h : ℝ) : downTo t q h ≤ h := by
  unfold downTo meet
  nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_left h (anchor q : ℝ)))]

private def shrink (t : unitInterval) (x : Tree) : Tree :=
  Quotient.liftOn x (fun p ↦ along p.1 (downTo t p.1 p.2))
    (by
      rintro ⟨p, h⟩ ⟨q, k⟩ ⟨e, w⟩; change h = k at e; subst k; apply (along_eq ..).mpr
      refine ⟨?_, w.lower (Int.ceil_mono (down_le t p h))⟩; unfold downTo
      rw [meet_eq w])

private lemma shrinkC : Continuous (Function.uncurry shrink) := by
  apply linesQ.continuous_lift_prod_right
  let f (z : Σ _q : Dyadic, ℝ × unitInterval) := along z.1 (downTo z.2.2 z.1 z.2.1)
  have c : Continuous f := by
    apply continuous_sigma_iff.mpr; intro q
    change Continuous (fun p : ℝ × unitInterval ↦ along q (downTo p.2 q p.1))
    apply (alongC q).comp; unfold downTo meet; fun_prop
  exact
    c.comp
      ((Homeomorph.sigmaProdDistrib (X := fun _ : Dyadic ↦ ℝ) (Y :=
            unitInterval)).continuous.comp
        continuous_swap)

private lemma shrink0 (x : Tree) : shrink 0 x = x := by
  obtain ⟨q, h, rfl⟩ := along_surj x; change along q (downTo 0 q h) = _; simp [downTo]

private lemma shrink1 (x : Tree) : shrink 1 x = along 0 (mid x) := by
  obtain ⟨q, h, rfl⟩ := along_surj x; change along q (downTo 1 q h) = along 0 (meet q h)
  simp only [downTo, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  apply along_same; exact (anchor_in q).symm.lower (Int.ceil_le.mpr (min_le_right ..))

/-- `Tree` is contractible. -/
instance treeContractible : ContractibleSpace Tree := by
  let f : C(Tree, Tree) := ⟨fun x ↦ along 0 (mid x), (alongC 0).comp midC⟩
  let H : (ContinuousMap.id Tree).Homotopy f :=
    { toFun := Function.uncurry shrink, continuous_toFun := shrinkC,
      map_zero_left := shrink0, map_one_left := shrink1 }
  let K : f.Homotopy (.const Tree (along 0 0)) :=
    { toFun := fun p ↦ along 0 ((1 - p.1.val) * mid p.2),
      continuous_toFun :=
        (alongC 0).comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (midC.comp continuous_snd)),
      map_zero_left := fun x ↦ by change along 0 ((1 - (0 : ℝ)) * mid x) = _; simp [f],
      map_one_left := fun x ↦ by simp }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨H.trans K⟩⟩

/-- The points of `Tree` at integer height. -/
abbrev Vertex :=
  { x : Tree // ∃ j : ℤ, height x = (j : ℝ) }

/-- The vertex with label $p$ at height $j$. -/
def vertex (p : Dyadic) (j : ℤ) : Vertex :=
  ⟨along p (j : ℝ), j, rfl⟩

lemma vertex_eq (p q : Dyadic) (j k : ℤ) :
    vertex p j = vertex q k ↔ j = k ∧ Near j p q := by
  rw [Subtype.ext_iff]
  change along p (j : ℝ) = along q (k : ℝ) ↔ _
  rw [along_eq, Int.ceil_intCast, Int.cast_inj]

private lemma vertex_repr (v : Vertex) : ∃ p j, v = vertex p j := by
  obtain ⟨j, hj⟩ := v.property; obtain ⟨p, h, eq⟩ := along_surj v.val
  rw [eq, height_at] at hj; exact ⟨p, j, Subtype.ext (eq.trans (congrArg (along p) hj))⟩

/-- The graph on `Vertex` joining the vertices with the same label at heights $j$ and $j+1$. -/
def incidence : SimpleGraph Vertex where
  Adj v
    w :=
    ∃ p j,
      (v = vertex p j ∧ w = vertex p (j + 1)) ∨ (w = vertex p j ∧ v = vertex p (j + 1))
  symm := ⟨by rintro v w ⟨p, j, h⟩; exact ⟨p, j, h.symm⟩⟩
  loopless :=
    ⟨by
      rintro v ⟨p, j, h | h⟩ <;> have t := ((vertex_eq ..).mp (h.1.symm.trans h.2)).1 <;>
        omega⟩

private lemma adjacent (p : Dyadic) (j : ℤ) :
    incidence.Adj (vertex p j) (vertex p (j + 1)) :=
  ⟨p, j, .inl ⟨rfl, rfl⟩⟩

private lemma descend (q : Dyadic) {j k : ℤ} (le : j ≤ k) :
    incidence.Reachable (vertex q j) (vertex q k) := by
  have go (n : ℕ) : incidence.Reachable (vertex q j) (vertex q (j + n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (adjacent ..).reachable
  exact (show j + ((k - j).toNat : ℤ) = k by omega) ▸ go (k - j).toNat

private lemma incidence_conn : incidence.Connected := by
  let root := vertex 0 0
  have reach (v : Vertex) : incidence.Reachable root v := by
    obtain ⟨q, j, rfl⟩ := vertex_repr v; let l := min j (anchor q)
    have a : l ≤ j := min_le_left ..; have b : l ≤ anchor q := min_le_right ..
    obtain ⟨c, d⟩ := (anchor_iff q l).mp b
    have eq : vertex 0 l = vertex q l := (vertex_eq ..).mpr ⟨rfl, d⟩
    exact (descend 0 c).symm.trans (eq.symm ▸ descend q a)
  exact { preconnected := fun u v ↦ (reach u).symm.trans (reach v), nonempty := ⟨root⟩ }

-- Cutting one edge separates the descendants of its upper endpoint from the parent.
private def subtree (p : Dyadic) (j : ℤ) : Set Vertex :=
  {v | ∃ q k, v = vertex q k ∧ j ≤ k ∧ Near j p q}

private lemma subtree_at (p q : Dyadic) (j k : ℤ) :
    vertex q k ∈ subtree p j ↔ j ≤ k ∧ Near j p q := by
  constructor
  · rintro ⟨r, l, e, lb, eq⟩; obtain ⟨rfl, v⟩ := (vertex_eq ..).mp e
    exact ⟨lb, eq.trans (v.symm.lower lb)⟩
  · rintro ⟨le, v⟩; exact ⟨q, k, rfl, le, v⟩

private lemma boundary {p j u v} (adj : incidence.Adj u v) (hin : u ∈ subtree p (j + 1))
    (hout : v ∉ subtree p (j + 1)) : u = vertex p (j + 1) ∧ v = vertex p j := by
  obtain ⟨q, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj
  · obtain ⟨le, e⟩ := (subtree_at ..).mp hin
    exact (hout ((subtree_at ..).mpr ⟨by omega, e⟩)).elim
  · obtain ⟨le, e⟩ := (subtree_at ..).mp hin
    have small : k < j + 1 := lt_of_not_ge (fun h ↦ hout ((subtree_at ..).mpr ⟨h, e⟩))
    have eq : k = j := by omega
    subst k
    exact
      ⟨(vertex_eq ..).mpr ⟨rfl, e.symm⟩,
        (vertex_eq ..).mpr ⟨rfl, e.symm.lower (by omega)⟩⟩

private lemma bridge (p : Dyadic) (j : ℤ) :
    incidence.IsBridge s(vertex p (j + 1), vertex p j) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  rintro ⟨walk, h⟩
  obtain ⟨dart, hm, inS, outS⟩ :=
    walk.exists_boundary_dart (subtree p (j + 1))
      ((subtree_at ..).mpr ⟨le_rfl, Near.refl ..⟩) (by rw [subtree_at]; omega)
  obtain ⟨u, v⟩ := boundary dart.adj inS outS
  exact
    h
      (by
        simpa only [SimpleGraph.Dart.edge, u, v] using
          SimpleGraph.Walk.edge_mem_edges_of_mem_darts hm)

/-- **The incidence graph of the dyadic lattice cosets is a tree.**

Take all cosets of the lattices $2^j\mathbb Z$ in the dyadic rationals, keeping the integer
level $j$ as part of the vertex. Join a coset to its containing coset one level lower. The
resulting undirected graph is connected and has no cycles.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
theorem incidence_tree : incidence.IsTree := by
  refine ⟨incidence_conn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro _ _ ⟨p, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [Sym2.eq_swap]; exact bridge p j
  · exact bridge p j

private lemma parity_step {p q j} (h : Near j p q) :
    Near (j + 1) p q ∨ Near (j + 1) (p + unit j) q := by
  obtain ⟨z, rfl⟩ := h; have e := Int.emod_add_mul_ediv z 2
  rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h
  · left; refine ⟨z / 2, ?_⟩
    rw [show j + 1 = j + (1 : ℕ) by norm_num, form_down, pow_one]
    exact congrArg (fun n ↦ p + form j n) (by omega)
  · right; refine ⟨z / 2, ?_⟩
    rw [show j + 1 = j + (1 : ℕ) by norm_num, form_down, pow_one,
      show unit j = form j 1 by simp [form], add_assoc, ← form_add]
    exact congrArg (fun n ↦ p + form j n) (by omega)

/-- **The neighbors of a vertex in the dyadic coset tree.**

At level $j$ a vertex is represented by a dyadic rational $q$ modulo $2^j\mathbb Z$. Its
neighbors are the class of $q$ at level $j-1$ and the classes of $q$ and $q+2^j$ at level
$j+1$.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
lemma neighbors (p : Dyadic) (j : ℤ) (v : Vertex) :
    incidence.Adj (vertex p j) v ↔
      v = vertex p (j - 1) ∨ v = vertex p (j + 1) ∨ v = vertex (p + unit j) (j + 1) := by
  constructor
  · rintro ⟨q, k, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩
    · obtain ⟨eq, hnear⟩ := (vertex_eq ..).mp e; subst k; right
      rcases parity_step hnear with h | h
      · exact .inl ((vertex_eq ..).mpr ⟨rfl, h.symm⟩)
      · exact .inr ((vertex_eq ..).mpr ⟨rfl, h.symm⟩)
    · obtain ⟨hj, h⟩ := (vertex_eq ..).mp e; left
      exact (vertex_eq ..).mpr ⟨by omega, h.symm.lower (by omega)⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨p, j - 1, .inr ⟨rfl, congrArg (vertex p) (by omega)⟩⟩
    · exact adjacent ..
    · exact ⟨p + unit j, j, .inl ⟨(vertex_eq ..).mpr ⟨rfl, 1, by simp [form]⟩, rfl⟩⟩

lemma children_ne (p : Dyadic) (j : ℤ) :
    vertex p (j + 1) ≠ vertex (p + unit j) (j + 1) := by
  intro h
  obtain ⟨z, eq⟩ := ((vertex_eq ..).mp h).2; have e := add_left_cancel eq
  rw [show j + 1 = j + (1 : ℕ) by norm_num, form_down, pow_one,
    show unit j = form j 1 by simp [form]] at e
  have he := form_inj j e; omega

lemma trivalent (p : Dyadic) (j : ℤ) :
    Nat.card (incidence.neighborSet (vertex p j)) = 3 := by
  let f : Fin 3 → incidence.neighborSet (vertex p j) :=
    ![⟨_, (neighbors ..).mpr (.inl rfl)⟩, ⟨_, (neighbors ..).mpr (.inr (.inl rfl))⟩,
      ⟨_, (neighbors ..).mpr (.inr (.inr rfl))⟩]
  have sep (q : Dyadic) : vertex p (j - 1) ≠ vertex q (j + 1) := fun eq ↦
    (by have he := ((vertex_eq ..).mp eq).1; omega)
  have inj : Injective f := by
    intro i k h
    fin_cases i <;> fin_cases k <;>
      first
      | rfl
      | exact False.elim (sep _ (congrArg Subtype.val h))
      | exact False.elim (sep _ (congrArg Subtype.val h.symm))
      | exact False.elim (children_ne p j (congrArg Subtype.val h))
      | exact False.elim (children_ne p j (congrArg Subtype.val h.symm))
  have sur : Surjective f := by
    rintro ⟨v, h⟩
    rcases (neighbors ..).mp h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm).trans (Nat.card_fin _)

/-- The action of `g` on `Tree`: the label $p$ goes to
$\mathrm{offset}+2^{\mathrm{level}}p$, and the height increases by the level. -/
def actTree (g : Aff) (x : Tree) : Tree :=
  Quotient.liftOn x (fun p ↦ along (g.offset + unit g.level * p.1) ((g.level : ℝ) + p.2))
    (by
      intro p q e; apply (along_eq ..).mpr; constructor
      · rw [show p.2 = q.2 from e.1]
      · rw [Int.ceil_intCast_add]; exact e.2.move g)

lemma act_along (g : Aff) (p : Dyadic) (h : ℝ) :
    actTree g (along p h) = along (g.offset + unit g.level * p) ((g.level : ℝ) + h) := by
  rfl

lemma act_cont (g : Aff) : Continuous (actTree g) := by
  apply linesQ.continuous_iff.mpr
  apply continuous_sigma_iff.mpr; intro q
  change
    Continuous (fun h : ℝ ↦ along (g.offset + unit g.level * q) ((g.level : ℝ) + h))
  exact (alongC _).comp (continuous_const.add continuous_id)

lemma act_id (x : Tree) : actTree 1 x = x := by
  obtain ⟨q, h, rfl⟩ := along_surj x
  rw [act_along, one_coords.1, one_coords.2, unit_zero, one_mul, zero_add, Int.cast_zero,
    zero_add]

lemma act_comp (g k : Aff) (x : Tree) : actTree (g * k) x = actTree g (actTree k x) := by
  obtain ⟨q, h, rfl⟩ := along_surj x
  rw [act_along, act_along, act_along, mul_level, mul_offset, unit_add, Int.cast_add]
  congr 1 <;> ring

/-- The closed interval $[j,j+1]$. -/
@[expose]
def band (j : ℤ) : Set ℝ :=
  Icc (j : ℝ) (j + 1)

lemma bands : LocallyFinite band := by
  apply locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
  apply Filter.tendsto_atBot_atBot.mpr; intro x; refine ⟨⌊x⌋ - 1, ?_⟩; intro n hn
  have h : (n : ℝ) ≤ ⌊x⌋ - 1 := by exact_mod_cast hn
  linarith [Int.floor_le x]

private def segmentData (v : Vertex) : Dyadic × ℤ :=
  ((vertex_repr v).choose, (vertex_repr v).choose_spec.choose)

private lemma data_v (v : Vertex) : v = vertex (segmentData v).1 (segmentData v).2 :=
  (vertex_repr v).choose_spec.choose_spec

/-- For a chosen label of `v` and its height $j$, the point with that label at height $j-1+t$. -/
def segment (v : Vertex) (t : unitInterval) :=
  along (segmentData v).1 ((segmentData v).2 - 1 + t.val)

lemma segment_at (q : Dyadic) (j : ℤ) (t : unitInterval) :
    segment (vertex q (j + 1)) t = along q ((j : ℝ) + t.val) := by
  let v := vertex q (j + 1); obtain ⟨hj, hq⟩ := (vertex_eq ..).mp (data_v v)
  unfold segment
  change along (segmentData v).1 ((↑(segmentData v).2 : ℝ) - 1 + t.val) = _
  rw [← hj, Int.cast_add, Int.cast_one]; apply (along_eq ..).mpr
  refine ⟨by ring, hq.symm.lower (Int.ceil_le.mpr ?_)⟩; push_cast; linarith [t.2.2]

private lemma segmentC (v : Vertex) : Continuous (segment v) :=
  (alongC _).comp (continuous_const.add continuous_subtype_val)

lemma ends (p : Dyadic) (j : ℤ) :
    segment (vertex p (j + 1)) 0 = (vertex p j).val ∧
      segment (vertex p (j + 1)) 1 = (vertex p (j + 1)).val := by
  rw [segment_at, segment_at]; constructor
  · exact congrArg (along p) (add_zero _)
  · exact congrArg (along p) (show (j : ℝ) + 1 = ↑(j + 1) by push_cast; rfl)

lemma segment_interior {p q : Dyadic} {j k : ℤ} {s t : unitInterval} (hs : 0 < s)
    (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) :
    segment (vertex p (j + 1)) s = segment (vertex q (k + 1)) t ↔
      vertex p (j + 1) = vertex q (k + 1) ∧ s = t := by
  rw [segment_at, segment_at, along_eq, vertex_eq]; change 0 < s.val at hs
  change 0 < t.val at ht; change s.val < 1 at hs'; change t.val < 1 at ht'
  have c (n : ℤ) (x : ℝ) (h : 0 < x) (h' : x < 1) : ⌈(n : ℝ) + x⌉ = n + 1 := by
    apply Int.ceil_eq_iff.mpr; push_cast; constructor <;> linarith
  rw [c _ _ hs hs']; constructor
  · rintro ⟨eq, near⟩; have j1 := congrArg Int.ceil eq
    rw [c _ _ hs hs', c _ _ ht ht'] at j1; have ej : j = k := by omega
    subst k; exact ⟨⟨rfl, near⟩, Subtype.ext (add_left_cancel eq)⟩
  · rintro ⟨⟨eq, near⟩, rfl⟩; have eq' : j = k := by omega
    subst k; exact ⟨rfl, near⟩

/-- All the maps `segment v`, as one map on the disjoint union of unit intervals. -/
def edgeAssembly (e : Σ _ : Vertex, unitInterval) :=
  segment e.1 e.2

private def tiles (p : Σ _ : ℤ, unitInterval) : ℝ :=
  (p.1 : ℝ) + p.2.val

private lemma tilesQ : IsQuotientMap tiles := by
  have cont : Continuous tiles :=
    continuous_sigma_iff.mpr
      (fun j ↦
        (show Continuous (fun t : unitInterval ↦ (j : ℝ) + t.val) from
          continuous_const.add continuous_subtype_val))
  have sur : Surjective tiles := fun x ↦
    ⟨⟨⌊x⌋,
        ⟨x - ⌊x⌋, by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩⟩,
      by change (⌊x⌋ : ℝ) + (x - ⌊x⌋) = x; ring⟩
  apply IsClosedMap.isQuotientMap _ cont sur; intro S closed
  let F (j : ℤ) : Set ℝ :=
    (fun t : unitInterval ↦ (j : ℝ) + t.val) ''
      ((Sigma.mk (β := fun _ : ℤ ↦ unitInterval) j) ⁻¹' S)
  have fin : LocallyFinite F :=
    bands.subset
      (by
        rintro j x ⟨t, _, rfl⟩
        exact
          ⟨le_add_of_nonneg_right t.property.1,
            show (j : ℝ) + t.val ≤ j + 1 by linarith [t.property.2]⟩)
  have eq : tiles '' S = ⋃ j, F j := by
    ext x; constructor
    · rintro ⟨⟨j, t⟩, m, rfl⟩; exact mem_iUnion.mpr ⟨j, t, m, rfl⟩
    · intro m; obtain ⟨j, t, h, rfl⟩ := mem_iUnion.mp m; exact ⟨⟨j, t⟩, h, rfl⟩
  rw [eq]; apply fin.isClosed_iUnion; intro j
  exact
    (((isClosed_sigma_iff.mp closed j).isCompact).image
        (continuous_const.add continuous_subtype_val)).isClosed

/-- **The dyadic line quotient has the interval topology of its coset tree.**

Identify points at the same real height $h$ on two lines labelled by dyadic rationals when the
labels differ by an integer multiple of $2^{\lceil h\rceil}$. This space has the quotient
topology from the closed edge intervals, indexed by their finer endpoint and running upward
from the coarser endpoint.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
lemma edge_quotient : IsQuotientMap edgeAssembly := by
  have ct : Continuous edgeAssembly := continuous_sigma_iff.mpr segmentC
  apply isQuotientMap_iff_isClosed.mpr; constructor
  · intro x; obtain ⟨q, h, rfl⟩ := along_surj x
    obtain ⟨⟨j, t⟩, rfl⟩ := tilesQ.surjective h
    exact ⟨⟨vertex q (j + 1), t⟩, segment_at ..⟩
  · intro S; constructor
    · exact fun closed ↦ closed.preimage ct
    · intro closed; apply linesQ.isClosed_preimage.mp; apply isClosed_sigma_iff.mpr
      intro q; apply tilesQ.isClosed_preimage.mp; apply isClosed_sigma_iff.mpr; intro j
      have eq :
        (fun t : unitInterval ↦ along q ((j : ℝ) + t.val)) =
          segment (vertex q (j + 1)) :=
        funext (fun t ↦ (segment_at ..).symm)
      change IsClosed ((fun t : unitInterval ↦ along q ((j : ℝ) + t.val)) ⁻¹' S)
      rw [eq]; exact isClosed_sigma_iff.mp closed _

end DoublingCircle
