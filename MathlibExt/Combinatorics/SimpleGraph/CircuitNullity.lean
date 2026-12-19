/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.LinearChordDiagram
public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binary circuit nullity of switched cyclic successors

Cut the cyclic backbone just before position zero. A chord label contributes on its
left-open, right-closed interval, so there is one jump at each of its ends. Traldi states
the Cohn–Lempel dimension formula in *Binary nullity, Euler circuits and interlace
polynomials*, Theorem 1. The chord differences of circuit indicators are core vectors
in the all-switched crossing matrix; the interval sum gives an explicit inverse at the cut.
-/
namespace MetaMathlibExt.PartialChordDiagram
namespace Interlace
open Finset Matrix Module
open MathlibExt.Combinatorics.RandomChordCrossings
variable {n : ℕ} (D : PartialChordDiagram n)
private abbrev F := ZMod 2

/-- **Chord indices in a partial diagram.** A left endpoint indexes each transposition
exactly once. Fixed positions remain on the cyclic backbone but are not matrix indices.

Source: Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), on disjoint transpositions of positions. -/
public abbrev Axis := ↥(univ.filter (fun i : Fin n => i < D.val i))
private lemma lt_end (c : Axis D) : c.val < D.val c.val := (mem_filter.mp c.prop).2
private lemma inv (i : Fin n) : D.val (D.val i) = i :=
  congrArg (fun p : Equiv.Perm (Fin n) => p i) D.prop
private lemma apart (c j : Axis D) (ne : j ≠ c) :
    j.val ≠ c.val ∧ D.val j.val ≠ D.val c.val ∧ j.val ≠ D.val c.val ∧ D.val j.val ≠ c.val := by
  have l := lt_end D c; have m := lt_end D j
  refine ⟨fun e => ne (Subtype.ext e), fun e => ne (Subtype.ext (D.val.injective e)), ?_, ?_⟩
  · intro e; rw [e, inv] at m; omega
  · intro e; have eq := congrArg D.val e; rw [inv] at eq; omega

/-- **Crossing graph of the switched pairs.** Use the ordinary chord crossing graph on
the pairs $(i,\sigma(i))$ with $i<\sigma(i)$. Its adjacency records strictly alternating
endpoints, not merely overlapping or nested intervals.

Source: Traldi, [§1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the interlacement matrix. -/
@[expose] public def graph : SimpleGraph (Axis D) :=
  crossingGraph (fun c : Axis D =>
     ⟨c.val, D.val c.val, (mem_filter.mp c.prop).2⟩ : Axis D → Chord (Fin n))
public instance instDecidableAdj : DecidableRel (graph D).Adj := fun a b =>
  inferInstanceAs (Decidable (Interleaved
    (⟨a.val, D.val a.val, (mem_filter.mp a.prop).2⟩ : Chord (Fin n))
    ⟨b.val, D.val b.val, (mem_filter.mp b.prop).2⟩))

/-- **Circuit-constant binary labels.** A label on a position is unchanged by the
permutation moving to the cyclic successor of its partner. Thus the label is constant on
each resulting circuit, including circuits of length one.

Source: Traldi, [§1, Theorem 1 and its circuit interpretation, pp. 1–2](https://arxiv.org/pdf/0903.4405v2#page=2). -/
public def colors : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {f | ∀ i, f (D.boundaryPerm i) = f i}
  zero_mem' := fun _ => rfl
  add_mem' hx hy i := congrArg₂ (·+·) (hx i) (hy i)
  smul_mem' a _ hx i := congrArg (a • ·) (hx i)

/-- **Chord differences of circuit labels.** Record the binary difference of the labels
at the two ends of each chord; over the binary field this is their sum. Adding the same
constant to every backbone label leaves all differences unchanged.

Sources:
- Traldi, [*Interlacement in 4-regular graphs: a new approach using nonsymmetric matrices*, §2, Definition 10 and Theorem 12, pp. 7–8](https://arxiv.org/pdf/1204.0482v3#page=7), identifies the kernel with the span of Jaeger’s circuit core vectors. At a paired vertex the difference of a circuit indicator is one exactly when the circuit visits once.
- Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the crossing matrix on disjoint pairs. -/
@[expose] public def difference (f : Fin n → ZMod 2) (c : Axis D) := f c.val + f (D.val c.val)
private abbrev active (j : Axis D) (i : Fin n) := j.val < i ∧ i ≤ D.val j.val

/-- **Integration along the cut backbone.** Start with zero at the cut, and at position
$i$ add the labels of chords whose left-open, right-closed intervals contain $i$. The value
changes at each chord end by that chord's label and nowhere else.

Source: Traldi, [§1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1); the interval sum implements the correspondence for switched successors. -/
@[expose] public def integral (z : Axis D → ZMod 2) (i : Fin n) :=
  ∑ j, if j.val < i ∧ i ≤ D.val j.val then z j else 0
private lemma pair_terms (c j : Axis D) (a : F) :
    (if active D j c.val then a else 0) + (if active D j (D.val c.val) then a else 0) =
      (if j = c then a else 0) + (if (graph D).Adj c j then a else 0) := by
  have first := lt_end D c; have second := lt_end D j
  change _ = _ + (if c.val < j.val ∧ j.val < D.val c.val ∧ D.val c.val < D.val j.val ∨
    j.val < c.val ∧ c.val < D.val j.val ∧ D.val j.val < D.val c.val then a else 0)
  by_cases eq : j = c
  · subst j; simp [active, first]
  · obtain ⟨ll, rr, lr, rl⟩ := apart D c j eq
    unfold active; split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
private lemma row (z : Axis D → F) (c : Axis D) :
    difference D (integral D z) c = z c + (((graph D).adjMatrix F) *ᵥ z) c := by
  unfold difference integral; rw [← sum_add_distrib]
  change (∑ j, ((if active D j c.val then z j else 0) +
    (if active D j (D.val c.val) then z j else 0))) = _
  simp_rw [pair_terms]; rw [sum_add_distrib]; simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  congr 1; unfold Matrix.mulVec dotProduct; apply sum_congr rfl; intro j _
  by_cases h : (graph D).Adj c j <;> simp [SimpleGraph.adjMatrix_apply, h]

private lemma step_term {m : ℕ} (D : PartialChordDiagram (m + 1)) (j : Axis D) (i : Fin (m + 1))
    (a : F) :
    (if active D j (finRotate _ i) then a else 0) + (if active D j i then a else 0) =
      if i = j.val ∨ i = D.val j.val then a else 0 := by
  have h := lt_end D j; unfold active
  simp only [Fin.lt_def, Fin.le_def] at h ⊢
  have bound := (D.val j.val).isLt; have bl := j.val.isLt
  simp only [Fin.ext_iff]
  rw [coe_finRotate]
  by_cases last : i = Fin.last m <;> simp only [last, ite_true, ite_false, Fin.val_last] <;>
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
private def jump (z : Axis D → F) (i : Fin n) :=
  ∑ c : Axis D, if i = c.val ∨ i = D.val c.val then z c else 0
private lemma step {m} (D : PartialChordDiagram (m + 1)) (z : Axis D → F) (i) :
    integral D z (finRotate _ i) + integral D z i = jump D z i := by
  unfold integral jump; rw [← sum_add_distrib]
  exact sum_congr rfl (fun j _ => step_term D j i (z j))
private lemma jump_left (z : Axis D → F) (c : Axis D) : jump D z c.val = z c := by
  unfold jump; rw [sum_eq_single c]; · simp
  · intro j _ ne; obtain ⟨ll, _, _, rl⟩ := apart D c j ne; simp [ll.symm, rl.symm]
  · simp
private lemma jump_right (z : Axis D → F) (c : Axis D) : jump D z (D.val c.val) = z c := by
  unfold jump; rw [sum_eq_single c]; · simp
  · intro j _ ne; obtain ⟨_, rr, lr, _⟩ := apart D c j ne; simp [rr.symm, lr.symm]
  · simp
private lemma jump_fixed (z : Axis D → F) {i} (fix : D.val i = i) : jump D z i = 0 := by
  apply sum_eq_zero; intro c _; have lt := lt_end D c
  have one : i ≠ c.val := by rintro rfl; omega
  have two : i ≠ D.val c.val := by intro e; have q := congrArg D.val e; rw [fix, inv] at q; omega
  simp [one, two]

private lemma jump_diff (f : Fin n → F) (i : Fin n) :
    jump D (difference D f) i = f (D.val i) + f i := by
  rcases lt_trichotomy i (D.val i) with lt | eq | gt
  · let c : Axis D := ⟨i, mem_filter.mpr ⟨mem_univ _, lt⟩⟩
    exact (jump_left D _ c).trans (add_comm ..)
  · rw [jump_fixed D _ eq.symm, eq.symm, CharTwo.add_self_eq_zero]
  · let c : Axis D := ⟨D.val i, mem_filter.mpr ⟨mem_univ _, by simpa only [inv] using gt⟩⟩
    have v := jump_right D (difference D f) c
    simpa only [c, inv, difference] using v
private lemma invariant (f : Fin n → F) : f ∈ colors D ↔ ∀ i, f (finRotate n i) = f (D.val i) := by
  constructor
  · intro h i; have v := h (D.val i); simpa only [boundaryPerm, Equiv.Perm.mul_apply, inv] using v
  · intro h i; exact (h (D.val i)).trans (congrArg f (inv D i))
private lemma integral_zero {m} (D : PartialChordDiagram (m + 1)) (z : Axis D → F) :
    integral D z 0 = 0 := by simp [integral]
private lemma diff_const (f : Fin n → F) (a : F) :
    difference D (fun i => a + f i) = difference D f := by
  funext c; simp [difference, add_add_add_comm a _ a _, CharTwo.add_self_eq_zero]
private lemma recover {m} (D : PartialChordDiagram (m + 1)) {f} (hf : f ∈ colors D) (i) :
    f 0 + integral D (difference D f) i = f i := by
  have rot := (invariant D f).mp hf
  induction i using Fin.induction with
  | zero => simp [integral_zero]
  | succ j ih =>
    have st := step D (difference D f) j.castSucc
    have next : finRotate _ j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [next, jump_diff, ← rot, next] at st
    have cancel (a b c d e : F) : a + b = c → d + b = e + c → a + d = e := by decide +revert
    exact cancel _ _ _ _ _ ih st
private lemma ker_diff {m} (D : PartialChordDiagram (m + 1)) {f} (hf : f ∈ colors D) :
    difference D f ∈ ((graph D).adjMatrix F).mulVecLin.ker := by
  change ((graph D).adjMatrix F) *ᵥ difference D f = 0; funext c
  have dif : difference D (integral D (difference D f)) = difference D f := by
    rw [← diff_const D _ (f 0)]; congr 1; funext i; exact recover D hf i
  have e := row D (difference D f) c; rw [dif] at e; exact (add_eq_left.mp e.symm)
private lemma ker_integral {m} (D : PartialChordDiagram (m + 1)) {z : Axis D → F}
    (hz : z ∈ ((graph D).adjMatrix F).mulVecLin.ker) (a : F) :
    (fun i => a + integral D z i) ∈ colors D := by
  have dif : difference D (integral D z) = z := by
    funext c; have zero : (((graph D).adjMatrix F) *ᵥ z) c = 0 := congrFun hz c
    rw [row, zero, add_zero]
  rw [invariant]; intro i; apply congrArg (a+·); apply add_right_cancel (b := integral D z i)
  rw [step, ← jump_diff D (integral D z), dif]

/-- **Circuit-label / interlacement-kernel isomorphism.** On a nonempty cyclic backbone,
a circuit-constant binary labeling corresponds linearly and bijectively to its value at
position zero and its chord differences in the kernel of the actual crossing adjacency
matrix. Integrating a kernel vector gives the unique corresponding labeling zero at the cut.

Sources:
- Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the Cohn–Lempel dimension formula.
- Traldi, [§2, Theorem 12 and Lemma 13, pp. 8–10](https://arxiv.org/pdf/1204.0482v3#page=8), for the core vectors spanning the kernel and their componentwise relations. Here the bit at the cut and the interval sum give explicit coordinates. -/
public noncomputable def split {m} (D : PartialChordDiagram (m + 1)) :
    colors D ≃ₗ[ZMod 2] (ZMod 2) × ((graph D).adjMatrix (ZMod 2)).mulVecLin.ker where
  toFun f := (f.val 0, ⟨difference D f.val, ker_diff D f.prop⟩)
  invFun p := ⟨fun i => p.1 + integral D p.2.val i, ker_integral D p.2.prop _⟩
  left_inv f := Subtype.ext (funext (recover D f.prop))
  right_inv p := by
    apply Prod.ext
    · simp [integral_zero]
    · apply Subtype.ext; change difference D (fun i => p.1 + integral D p.2.val i) = p.2.val
      rw [diff_const]; funext c
      rw [row, show (((graph D).adjMatrix F) *ᵥ p.2.val) c = 0 from congrFun p.2.prop c, add_zero]
  map_add' f g := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext; funext c; simp [difference, add_add_add_comm]
  map_smul' a f := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext; funext c; simp [difference, mul_add]

private noncomputable def orbitEquiv :
    colors D ≃ₗ[F] (Quotient (Equiv.Perm.SameCycle.setoid D.boundaryPerm) → F) where
  toFun f := Quotient.lift f.val (fun _ _ h =>
    (sameCycle_setoid_le_iff (s := Setoid.ker f.val)).mpr (fun i => (f.prop i).symm) h)
  invFun g := ⟨fun i => g ⟦i⟧, fun i => congrArg g (Quotient.sound
    ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl _ i)))⟩
  left_inv _ := rfl
  right_inv g := by funext q; induction q using Quotient.ind with | _ i => rfl
  map_add' f g := by funext q; induction q using Quotient.ind with | _ i => rfl
  map_smul' a f := by funext q; induction q using Quotient.ind with | _ i => rfl

/-- **Cohn–Lempel circuit-nullity theorem.** The number of cycles after the pair switches
is one plus the binary nullity of the crossing graph's adjacency matrix. The cyclic
permutation acts on at least one position. Unpaired positions and one-element orbits of
the switched permutation are included, without being counted as chords.

Source: M. Cohn and A. Lempel, *Cycle decomposition by disjoint transpositions*, as stated in Traldi, [§1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1). -/
public theorem circuit_nullity {m} (D : PartialChordDiagram (m + 1)) :
    D.boundaryCount = 1 + finrank (ZMod 2) ((graph D).adjMatrix (ZMod 2)).mulVecLin.ker := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid D.boundaryPerm); let _ := Fintype.ofFinite Q
  have left := (orbitEquiv D).finrank_eq; have right := (split D).finrank_eq
  rw [Module.finrank_pi] at left; rw [Module.finrank_prod, Module.finrank_self] at right
  rw [boundaryCount_eq_cycleQuotientCount, cycleQuotientCount, Nat.card_eq_fintype_card]
  exact left.symm.trans right

/-- **Rank from the successor circuit count.** For a nonempty backbone the binary rank
plus the number of switched circuits is the number of chords plus one. The circuit count
therefore provides a finite rank certificate without Gaussian elimination.

Source: Traldi, [§1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), by rank-nullity. -/
public theorem rank_count {m} (D : PartialChordDiagram (m + 1)) :
    ((graph D).adjMatrix (ZMod 2)).rank + D.boundaryCount = D.arcCount + 1 := by
  have k := ((graph D).adjMatrix F).mulVecLin.finrank_range_add_finrank_ker
  have eq : Fintype.card (Axis D) = D.arcCount := Fintype.card_coe _
  rw [Module.finrank_pi] at k
  change ((graph D).adjMatrix F).rank + finrank F ((graph D).adjMatrix F).mulVecLin.ker =
    Fintype.card (Axis D) at k
  rw [eq] at k; rw [circuit_nullity, ← k]; ac_rfl

private abbrev enabled (S : Finset (Axis D)) (i : Fin n) := ∃ c ∈ S, c.val = i ∨ D.val c.val = i
private def mate (S : Finset (Axis D)) (i : Fin n) := if enabled D S i then D.val i else i
private lemma enabled_partner (S : Finset (Axis D)) (i : Fin n) :
    enabled D S (D.val i) ↔ enabled D S i := by
  constructor
  · rintro ⟨c, hc, e | e⟩
    · exact ⟨c, hc, Or.inr ((congrArg D.val e).trans (inv D i))⟩
    · exact ⟨c, hc, Or.inl (D.val.injective e)⟩
  · rintro ⟨c, hc, e | e⟩
    · exact ⟨c, hc, Or.inr (congrArg D.val e)⟩
    · exact ⟨c, hc, Or.inl ((inv D c.val).symm.trans (congrArg D.val e))⟩
private lemma mate_invol (S : Finset (Axis D)) : Function.Involutive (mate D S) := by
  intro i; by_cases hit : enabled D S i
  · simp [mate, hit, (enabled_partner D S i).mpr hit, inv]
  · simp [mate, hit]

/-- **Switch a specified subset of the chords.** Retain the transposition on the two ends
of each selected chord and fix every other position. Composing this involution with the
original cyclic successor gives the switched successor permutation on the same positions.

Source: Traldi, [§1, Theorem 1 and Corollary 2, pp. 1–2](https://arxiv.org/pdf/0903.4405v2#page=2). -/
public def switches (S : Finset (Axis D)) : PartialChordDiagram n :=
  ⟨(mate_invol D S).toPerm _, Equiv.ext (mate_invol D S)⟩
private lemma switched (S : Finset (Axis D)) (i : Fin n) :
    i < (switches D S).val i ↔ ∃ c ∈ S, c.val = i := by
  change i < (if enabled D S i then D.val i else i) ↔ _
  constructor
  · intro lt; split_ifs at lt with hit
    · obtain ⟨j, hj, eq|eq⟩ := hit
      · exact ⟨j, hj, eq⟩
      · rw [← eq, inv] at lt; exact ((lt_end D j).not_gt lt).elim
    · exact (lt_irrefl _ lt).elim
  · rintro ⟨j, hj, rfl⟩
    rw [ite_eq_left (show enabled D S j.val from ⟨j, hj, Or.inl rfl⟩)]; exact lt_end D j
private def indexMap (S : Finset (Axis D)) (c : S) : Axis (switches D S) :=
  ⟨c.val.val, mem_filter.mpr ⟨mem_univ _, (switched D S _).mpr ⟨c.val, c.prop, rfl⟩⟩⟩
private noncomputable def indexEquiv (S : Finset (Axis D)) : ↥S ≃ Axis (switches D S) :=
  Equiv.ofBijective (indexMap D S) ⟨fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun j : Axis (switches D S) => j.val) h)), by
    intro i; obtain ⟨c, hc, eq⟩ := (switched D S i.val).mp (lt_end _ i)
    exact ⟨⟨c, hc⟩, Subtype.ext eq⟩⟩
private lemma at_chord (S : Finset (Axis D)) (c : S) :
    (switches D S).val c.val.val = D.val c.val.val :=
  ite_eq_left (show enabled D S c.val.val from ⟨c.val, c.prop, Or.inl rfl⟩)

/-- **Switched circuits from the principal interlacement block.** On a nonempty backbone,
the resulting count for every switch set is one plus the nullity of the *principal submatrix
of the original crossing graph*. Unselected endpoints are retained as ordinary positions;
an empty switch set leaves just the initial circuit.

Source: Traldi, [§1, Theorem 1 and Corollary 2, pp. 1–2](https://arxiv.org/pdf/0903.4405v2#page=2). -/
public theorem principal {m} (D : PartialChordDiagram (m + 1)) (S : Finset (Axis D)) :
    (switches D S).boundaryCount = 1 + finrank (ZMod 2)
      (((graph D).adjMatrix (ZMod 2)).submatrix (fun j : S => j.val)
        (fun j : S => j.val)).mulVecLin.ker := by
  let e := indexEquiv D S
  let B := ((graph D).adjMatrix F).submatrix (fun j : S => j.val) (fun j : S => j.val)
  let C := (graph (switches D S)).adjMatrix F
  have eq : C.submatrix e e = B := by
    ext a b
    change (if (graph (switches D S)).Adj (indexMap D S a) (indexMap D S b) then (1 : F) else 0) =
      if (graph D).Adj a.val b.val then 1 else 0
    congr 1; apply propext
    change (_ < _ ∧ _ < _ ∧ _ < _ ∨ _ < _ ∧ _ < _ ∧ _ < _) ↔ _
    simp only [graph, crossingGraph, Interleaved, indexMap, at_chord]
  have rank : B.rank = C.rank := eq ▸ rank_submatrix C e e
  have kb := B.mulVecLin.finrank_range_add_finrank_ker
  have kc := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at kb kc
  change B.rank + finrank F B.mulVecLin.ker = _ at kb
  change C.rank + finrank F C.mulVecLin.ker = _ at kc
  rw [Fintype.card_congr e, rank] at kb
  rw [circuit_nullity]; change 1 + finrank F C.mulVecLin.ker = 1 + finrank F B.mulVecLin.ker; omega

/-- **Circuit-partition generating sum.** On a nonempty backbone each switch set contributes
$x^{k-1}$, where $k$ is its number of resulting circuits. This sum gives the principal-nullity
evaluation on the original crossing graph. This sums oriented switches only: it does not
include a third, orientation-reversing transition at a chord.

Source: Traldi, [§1, Corollary 2, p. 2](https://arxiv.org/pdf/0903.4405v2#page=2), with the indeterminate written as $x=y-1$. -/
public theorem circuit_sum {R : Type*} [CommSemiring R] {m} (D : PartialChordDiagram (m + 1))
    (x : R) :
    (∑ S : Finset (Axis D), x ^ ((switches D S).boundaryCount - 1)) =
      ∑ S : Finset (Axis D), x ^ (finrank (ZMod 2)
      (((graph D).adjMatrix (ZMod 2)).submatrix (fun j : S => j.val)
        (fun j : S => j.val)).mulVecLin.ker) := by
  simp [principal]

/-- **Underlying linear chord diagram.** Store the increasing endpoint pairs of the same
involution as natural-number chords. Unpaired positions are not stored. This is the linear
chord representation, with no change to the order or interlacement of the paired positions.

Source: Traldi, [§1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the endpoint-pair convention. -/
@[expose] public def linear : LinearChordDiagram where
  chords := univ.image (fun c : Axis D => (c.val.val, (D.val c.val).val))
  fst_lt_snd := by rintro _ h; obtain ⟨c, _, rfl⟩ := mem_image.mp h; exact lt_end D c
  endpoints_ne := by
    rintro _ hc _ hj ne; obtain ⟨c, _, rfl⟩ := mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp hj
    have diff : c ≠ j :=
      fun eq => ne (congrArg (fun z : Axis D => (z.val.val, (D.val z.val).val)) eq)
    obtain ⟨ll, rr, lr, rl⟩ := apart D j c diff
    exact ⟨fun eq => ll (Fin.ext eq), fun eq => lr (Fin.ext eq),
      fun eq => rl (Fin.ext eq), fun eq => rr (Fin.ext eq)⟩
private noncomputable def linearIndex : Axis D ≃ (linear D).chords := Equiv.ofBijective
    (fun (c : Axis D) => (⟨(c.val.val, (D.val c.val).val), mem_image_of_mem _ (mem_univ c)⟩ :
      ↥(linear D).chords))
    ⟨fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun c : ↥(linear D).chords => c.val.1) eq)), by
      rintro ⟨k, hk⟩; obtain ⟨j, _, rfl⟩ := mem_image.mp hk; exact ⟨j, rfl⟩⟩

private lemma empty_case (D : PartialChordDiagram 0) :
    D.genus = 0 ∧ ((graph D).adjMatrix F).rank = 0 := by
  have : IsEmpty (Axis D) := ⟨fun c => c.val.elim0⟩
  exact ⟨by simp [PartialChordDiagram.genus, arcCount, boundaryCount],
    Nat.eq_zero_of_le_zero (by simpa using ((graph D).adjMatrix F).rank_le_card_width)⟩

/-- **Agreement of the two genus definitions.** The Euler-characteristic genus of the
partial diagram, from its boundary circuits, equals the half-rank genus of its corresponding
linear diagram. This includes the empty backbone, for which both genera are zero; its
boundary count is zero, not one.

Sources:
- Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the circuit count.
- Ibrahim and Moore, [*Methods for analyzing RNA pseudoknots via chord diagrams and intersection graphs*, §2.1, Definition 2.5, p. 5](https://arxiv.org/pdf/2512.19939v1#page=5), for the rank genus and its topological interpretation. -/
public theorem genus_agrees : D.genus = (linear D).genus := by
  let A := (crossingGraph (linear D).chord).adjMatrix F; let e := linearIndex D
  have eq : A.submatrix e e = (graph D).adjMatrix F := by ext i j; rfl
  have ranks := rank_submatrix A e e; rw [eq] at ranks; change _ = A.rank / 2; rw [← ranks]
  cases n with
  | zero => rw [(empty_case D).1, (empty_case D).2]
  | succ m => unfold PartialChordDiagram.genus; rw [← rank_count D, Nat.add_sub_cancel]

private lemma at_axis (S : Finset (Axis D)) (c : Axis D) :
    (switches D S).val c.val = if c ∈ S then D.val c.val else c.val := by
  change (if enabled D S c.val then _ else _) = _
  have iff : enabled D S c.val ↔ c ∈ S := by
    constructor
    · rintro ⟨j, hj, e | e⟩
      · exact (Subtype.ext e : j = c) ▸ hj
      · by_cases same : j = c
        · exact same ▸ hj
        · exact ((apart D c j same).2.2.2 e).elim
    · exact fun hc => ⟨c, hc, Or.inl rfl⟩
  simp [iff]
private def extract (p : Equiv.Perm (Fin n)) :=
  univ.filter (fun c : Axis D => p c.val ≠ finRotate n c.val)
private lemma read_switch (S : Finset (Axis D)) : extract D (switches D S).boundaryPerm = S := by
  ext c; simp only [extract, mem_filter, mem_univ, true_and, boundaryPerm,
    Equiv.Perm.mul_apply, at_axis]
  by_cases h : c ∈ S <;> simp [h, (lt_end D c).ne.symm]
private lemma allowed (S : Finset (Axis D)) (i : Fin n) :
    (switches D S).val i = i ∨ (switches D S).val i = D.val i := by
  change mate D S i = i ∨ mate D S i = D.val i; by_cases en : enabled D S i <;> simp [mate, en]
private lemma assemble (p : Equiv.Perm (Fin n))
    (ok : ∀ i, p i = finRotate n i ∨ p i = finRotate n (D.val i)) :
    (switches D (extract D p)).boundaryPerm = p := by
  let T := switches D (extract D p)
  have atLeft (c : Axis D) : T.boundaryPerm c.val = p c.val := by
    change finRotate n ((switches D _).val c.val) = _; rw [at_axis]
    rcases ok c.val with h | h <;> simp [extract, h, (lt_end D c).ne.symm]
  apply Equiv.ext; intro i; rcases lt_trichotomy i (D.val i) with lt | eq | gt
  · exact atLeft ⟨i, mem_filter.mpr ⟨mem_univ _, lt⟩⟩
  · have h := allowed D (extract D p) i; change T.val i = i ∨ T.val i = D.val i at h
    change finRotate n (T.val i) = _
    rcases ok i with k | k <;> rw [k] <;> rcases h with h | h <;> rw [h] <;> simp [eq.symm]
  · let j := D.val i; have ji : D.val j = i := inv D i
    have c : j < D.val j := ji ▸ gt
    have eqAt := atLeft ⟨j, mem_filter.mpr ⟨mem_univ _, c⟩⟩
    change T.boundaryPerm j = p j at eqAt
    have ne : i ≠ j := gt.ne.symm
    have labels := allowed D (extract D p) i
    change T.val i = i ∨ T.val i = j at labels
    have a : T.boundaryPerm i = finRotate n i ∨ T.boundaryPerm i = finRotate n j :=
      labels.imp (congrArg _) (congrArg _)
    have b := ok i; have c' := ok j; rw [ji] at c'
    have d1 := T.boundaryPerm.injective.ne ne; have d2 := p.injective.ne ne; grind

/-- **Directed circuit partitions indexed by switch sets.** Index the edges of a directed
multigraph by their order on a fixed Euler circuit. Assume its head labels agree exactly on
partners (including singletons), so there are at most two arrivals at each used vertex.
Every permutation of edge successors which preserves head-to-tail incidence comes from a
unique switch set, and its orbits are the directed circuits. Loops and parallel edge labels
are not identified. For two-in two-out graphs every arrival has a distinct partner.

Source: Traldi, [§1, directed circuit partitions and Corollary 2, p. 2](https://arxiv.org/pdf/0903.4405v2#page=2), here also allowing forced transitions at singly visited vertices. -/
public def directedPartitions {V L : Type*} (G : LabeledDigraph V (Fin n) L)
    (euler : ∀ i, G.tgt i = G.src (finRotate n i))
    (paired : ∀ i j, G.tgt i = G.tgt j ↔ i = j ∨ i = D.val j) :
    Finset (Axis D) ≃ {p : Equiv.Perm (Fin n) // ∀ i, G.tgt i = G.src (p i)} where
  toFun S := ⟨(switches D S).boundaryPerm, fun i => by
    change G.tgt i = G.src (finRotate n ((switches D S).val i)); rw [← euler, paired]
    rcases allowed D S i with h | h
    · exact Or.inl h.symm
    · rw [h, inv]; exact Or.inr rfl⟩
  invFun p := extract D p.val
  left_inv S := read_switch D S
  right_inv p := Subtype.ext (assemble D p.val (by
    intro i; let j := (finRotate n).symm (p.val i)
    have toP : finRotate n j = p.val i := (finRotate n).apply_symm_apply _
    have heads : G.tgt j = G.tgt i := (euler j).trans ((congrArg G.src toP).trans (p.prop i).symm)
    rcases (paired _ _).mp heads with k | k
    · exact Or.inl (toP.symm.trans (congrArg _ k))
    · exact Or.inr (toP.symm.trans (congrArg _ k))))

/-- **Nonsingular principal blocks and Euler circuits.** On a nonempty backbone, the switched
successor has a single orbit exactly when its principal binary block is invertible.
The empty block is invertible, as required for the unswitched initial circuit.

Source: Traldi, [§1, Theorem 1 and Corollary 2, pp. 1–2](https://arxiv.org/pdf/0903.4405v2#page=2), in the nullity-zero case. -/
public theorem single_circuit {m} (D : PartialChordDiagram (m + 1)) (S : Finset (Axis D)) :
    (switches D S).boundaryCount = 1 ↔
      IsUnit (((graph D).adjMatrix (ZMod 2)).submatrix (fun c : S => c.val)
        (fun c : S => c.val)) := by
  let A := ((graph D).adjMatrix F).submatrix (fun c : S => c.val) (fun c : S => c.val)
  rw [principal]; change 1 + finrank F A.mulVecLin.ker = 1 ↔ IsUnit A
  rw [Nat.add_eq_left, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot,
    ← Matrix.mulVec_injective_iff_isUnit]; rfl

/-- **Cyclic successor count as a nullity certificate.** Evaluate the boundary-cycle count
and compare it with a claimed principal nullity plus one. The test need not compute a rank
or a noncomputable dimension. Its correctness uses the nonempty-backbone hypothesis.

Source: Traldi, [§1, Corollary 2, p. 2](https://arxiv.org/pdf/0903.4405v2#page=2). -/
@[expose] public def check (S : Finset (Axis D)) (k : ℕ) : Bool :=
  decide ((switches D S).boundaryCount = k + 1)

/-- **Soundness and completeness of the nullity check.** On a nonempty backbone the check accepts
exactly the nullity of the crossing adjacency block over the binary field. On an empty
backbone even a claim of zero is rejected: there are no successor orbits.

Source: Traldi, [§1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1). -/
public theorem check_spec {m} (D : PartialChordDiagram (m + 1)) (S : Finset (Axis D)) (k : ℕ) :
    check D S k = true ↔ finrank (ZMod 2)
      (((graph D).adjMatrix (ZMod 2)).submatrix (fun c : S => c.val)
        (fun c : S => c.val)).mulVecLin.ker = k := by
  simp only [check, decide_eq_true_eq, principal]; omega

/-- **Constant circuit labels.** These labels assign the same bit to all positions, not just
to positions on the same successor orbit. They account for the extra one in the circuit
count on a nonempty backbone.

Source: Traldi, [§2, Theorem 12 and Lemma 13, pp. 8–10](https://arxiv.org/pdf/1204.0482v3#page=8), for the relation obtained by summing all core vectors in a connected component. -/
public def constants : Submodule (ZMod 2) (colors D) where
  carrier := {f | ∀ i j, f.val i = f.val j}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg i j := congrArg₂ (·+·) (hf i j) (hg i j)
  smul_mem' a _ hf i j := congrArg (a • ·) (hf i j)

/-- **Circuit labels modulo constants.** On a nonempty backbone, chord differences induce a linear
isomorphism from orbit-constant labels modulo global constants to the kernel of the binary
interlacement matrix. On a representative $f$ its coordinate at chord $c$ is the sum of
$f$ at that chord's two positions.

Sources:
- Traldi, [§2, Theorem 12 and Lemma 13, pp. 8–10](https://arxiv.org/pdf/1204.0482v3#page=8), for the core-space theorem and the one relation per connected component. Here the directed all-switched crossing matrix is symmetric; a circuit indicator maps to its core vector.
- Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the corresponding numerical identity. -/
public theorem quotient_kernel {m} (D : PartialChordDiagram (m + 1)) :
    ∃ e : (colors D ⧸ constants D) ≃ₗ[ZMod 2] ((graph D).adjMatrix (ZMod 2)).mulVecLin.ker,
      ∀ f : colors D, (e (Submodule.Quotient.mk f)).val = difference D f.val := by
  let K := ((graph D).adjMatrix F).mulVecLin.ker
  let g := (LinearMap.snd F F K).comp (split D).toLinearMap
  have onto : Function.Surjective g := (LinearMap.snd_surjective (R := F)).comp (split D).surjective
  have ker : constants D = g.ker := by
    ext f; change (∀ i j, f.val i = f.val j) ↔ g f = 0; constructor
    · intro eq; apply Subtype.ext; funext c; change f.val c.val + f.val (D.val c.val) = 0
      exact CharTwo.add_eq_zero.mpr (eq _ _)
    · intro zero i j; have same : difference D f.val = 0 := congrArg Subtype.val zero
      have atI := recover D f.prop i; have atJ := recover D f.prop j
      simp only [same, integral, Pi.zero_apply, ite_self, sum_const_zero, add_zero] at atI atJ
      exact atI.symm.trans atJ
  refine ⟨(Submodule.quotEquivOfEq _ _ ker).trans (g.quotKerEquivOfSurjective onto), ?_⟩
  intro f; rfl

private lemma univ_switch : switches D univ = D := by
  apply Subtype.ext; apply Equiv.ext; intro i; by_cases fix : D.val i = i
  · rcases allowed D univ i with h | h <;> exact h.trans (by simp [fix])
  · have any : enabled D univ i := by
      rcases lt_or_gt_of_ne fix with h | h
      · let c : Axis D := ⟨D.val i, mem_filter.mpr ⟨mem_univ _, by simpa only [inv] using h⟩⟩
        exact ⟨c, mem_univ _, Or.inr (inv D i)⟩
      · exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩, mem_univ _, Or.inl rfl⟩
    exact ite_eq_left any
private lemma insert_switch (S : Finset (Axis D)) {c : Axis D} (fresh : c ∉ S) :
    (switches D (insert c S)).boundaryPerm =
      (switches D S).boundaryPerm * Equiv.swap c.val (D.val c.val) := by
  have left := at_axis D S c; rw [ite_eq_right fresh] at left
  have right : (switches D S).val (D.val c.val) = D.val c.val := by
    rcases allowed D S (D.val c.val) with h | h
    · exact h
    · rw [inv] at h
      exact ((lt_end D c).ne ((switches D S).val.injective (h.trans left.symm)).symm).elim
  have on := at_axis D (insert c S) c; rw [ite_eq_left (mem_insert_self ..)] at on
  have on' : (switches D (insert c S)).val (D.val c.val) = c.val :=
    (congrArg (switches D (insert c S)).val on.symm).trans (inv _ _)
  apply Equiv.ext; intro i
  change finRotate _ ((switches D _).val i) = finRotate _ ((switches D S).val (Equiv.swap _ _ i))
  apply congrArg _; by_cases a : i = c.val
  · subst i; rw [Equiv.swap_apply_left, on, right]
  · by_cases b : i = D.val c.val
    · subst i; rw [Equiv.swap_apply_right, on', left]
    · rw [Equiv.swap_apply_of_ne_of_ne a b]; change mate D (insert c S) i = mate D S i
      have eq : enabled D (insert c S) i ↔ enabled D S i := by
        simp [enabled, Ne.symm a, Ne.symm b]
      simp [mate, eq]

/-- **Single-switch split or join.** Inserting a previously unused chord splits one circuit
into two when its positions are on the same circuit; otherwise the switch joins two circuits
into one. The circuit test is on the current partition, not on the original backbone.

Source: Traldi, [§1, pp. 1–2](https://arxiv.org/pdf/0903.4405v2#page=2), for changes by disjoint transpositions; the split/join step is the transposition cycle-count rule. -/
public theorem split_join (S : Finset (Axis D)) {c : Axis D} (fresh : c ∉ S) :
    let p := (switches D S).boundaryPerm
    (p.SameCycle c.val (D.val c.val) →
      (switches D (insert c S)).boundaryCount = (switches D S).boundaryCount + 1) ∧
    (¬p.SameCycle c.val (D.val c.val) →
      (switches D (insert c S)).boundaryCount + 1 = (switches D S).boundaryCount) := by
  dsimp only; simp only [boundaryCount_eq_cycleQuotientCount, insert_switch D S fresh]
  constructor
  · exact cycleQuotientCount_mul_swap_of_sameCycle (lt_end D c).ne
  · intro no; rw [← cycleQuotientCount_inv ((switches D S).boundaryPerm * _),
      _root_.mul_inv_rev, Equiv.swap_inv,
      cycleQuotientCount_swap_mul_of_not_sameCycle (Equiv.Perm.sameCycle_inv.not.mpr no),
      cycleQuotientCount_inv]

/-- **Twice genus is the interlacement rank.** The binary adjacency rank is even, so the
natural-number division by two in either genus convention is exact. The argument tracks
circuit count parity one switch at a time. It applies to the empty diagram as well.

Sources:
- Ibrahim and Moore, [§2.1, Definition 2.5, p. 5](https://arxiv.org/pdf/2512.19939v1#page=5), for the half-rank genus.
- Traldi, [*Binary nullity, Euler circuits and interlace polynomials*, §1, Theorem 1, p. 1](https://arxiv.org/pdf/0903.4405v2#page=1), for the circuit count. -/
public theorem twice_genus : 2 * D.genus = ((graph D).adjMatrix (ZMod 2)).rank := by
  classical
  cases n with
  | zero => rw [(empty_case D).1, (empty_case D).2, Nat.mul_zero]
  | succ m =>
    have parity (S : Finset (Axis D)) : (switches D S).boundaryCount % 2 = (S.card + 1) % 2 := by
      induction S using Finset.induction_on with
      | empty =>
        have single := (single_circuit D ∅).mpr (by
          exact ⟨1, Subsingleton.elim _ _⟩)
        simp [single]
      | @insert c S fresh ih =>
        rw [card_insert_of_notMem fresh]; have cases := split_join D S fresh
        by_cases same : (switches D S).boundaryPerm.SameCycle c.val (D.val c.val)
        · have more := cases.1 same; omega
        · have less := cases.2 same; omega
    have par := parity univ
    rw [univ_switch, card_univ,
      show Fintype.card (Axis D) = D.arcCount from Fintype.card_coe _] at par
    have rank := rank_count D; unfold PartialChordDiagram.genus; omega


/-- **Circuit-partition/interlace identity for directed successors.** Sum over the actual
incidence-preserving successor permutations of a nonempty labeled directed Euler tour. Weight a
partition with $k$ circuits by $x^{k-1}$. This equals the sum of $x$ to the principal
nullities of the interlace graph, with no choice of initial edge on a circuit and no ordering
of the circuits. The pairing exhausts each arrival fiber; singly visited vertices are allowed.

Source: Traldi, [§1, Corollary 2, p. 2](https://arxiv.org/pdf/0903.4405v2#page=2), at $x=y-1$. -/
public theorem directed_sum {V L R : Type*} [DecidableEq V] [CommSemiring R] {m}
    (D : PartialChordDiagram (m + 1)) (G : LabeledDigraph V (Fin (m + 1)) L)
    (euler : ∀ i, G.tgt i = G.src (finRotate _ i))
    (paired : ∀ i j, G.tgt i = G.tgt j ↔ i = j ∨ i = D.val j) (x : R) :
    (∑ p : {p : Equiv.Perm (Fin (m + 1)) // ∀ i, G.tgt i = G.src (p i)},
      x ^ (cycleQuotientCount p.val - 1)) = ∑ S : Finset (Axis D), x ^ finrank (ZMod 2)
        (((graph D).adjMatrix (ZMod 2)).submatrix (fun c : S => c.val)
          (fun c : S => c.val)).mulVecLin.ker := by
  rw [← circuit_sum]; symm; apply Fintype.sum_equiv (directedPartitions D G euler paired) _ _
  intro S; rw [boundaryCount_eq_cycleQuotientCount]; rfl

end Interlace
end MetaMathlibExt.PartialChordDiagram
