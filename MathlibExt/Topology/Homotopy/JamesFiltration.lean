/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions

/-!
# Finite stages of the James reduced product

We use finite Cartesian powers with their ordinary product topology. A word is recorded in
order, not up to permutation. The collapse of the preceding stage will therefore retain
all the coordinates of a tuple with no basepoint entries.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  construction before Proposition 3.22, p. 224; proof of Proposition 4I.2, p. 468.
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open Function Set Topology

namespace AlgebraicTopology.James

variable {X : Type*} (e : X)

/-- **Reduced word of a tuple in a based space.**
Delete every entry equal to the basepoint from the tuple and keep the remaining entries
in their original order. If all entries are the basepoint, the resulting word is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, construction before Proposition 3.22, p. 224. -/
def word {n : ℕ} (x : Fin n → X) : List X := by
  classical exact (List.ofFn x).filter (· ≠ e)

/-- **Finite stage of the James reduced product.**
For a based space $(X,e)$, the $n$th stage $J_n(X)$ is the quotient of $X^n$ identifying two
tuples exactly when deleting all occurrences of $e$ leaves the same ordered word. It carries
the quotient topology for the ordinary finite product. The empty word is allowed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, construction before Proposition 3.22, p. 224, for the description of
$J_n(X)$ by words and as a quotient of a power. -/
abbrev Stage (n : ℕ) := Quotient (Setoid.ker (word e (n := n)))

abbrev project {n : ℕ} (x : Fin n → X) : Stage e n := Quotient.mk _ x

theorem project_eq_iff {n : ℕ} {x y : Fin n → X} :
    project e x = project e y ↔ word e x = word e y :=
  Quotient.eq

private lemma word_cons (n : ℕ) (a : X) (x : Fin n → X) :
    word e (Fin.cons a x) = (by classical exact if a = e then word e x else a :: word e x) := by
  classical
  by_cases h : a = e <;> simp [word, h]

private lemma word_remove {n : ℕ} (t : Fin (n + 1) → X) (i : Fin (n + 1)) (hi : t i = e) :
    word e (i.removeNth t) = word e t := by
  induction n with
  | zero =>
    have h : i = 0 := Fin.eq_zero i
    subst i
    obtain ⟨a, x, rfl⟩ := Fin.exists_cons t
    simp only [Fin.cons_zero] at hi
    simp [word_cons, hi]
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ := Fin.exists_cons t
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero] at hi; simp [word_cons, hi]
    | succ i =>
      change word e (Fin.cons a x ∘ i.succ.succAbove) = _
      rw [Fin.cons_comp_succ_succAbove, word_cons, word_cons]
      rw [ih x i (by simpa using hi)]

private lemma length_word_le {n : ℕ} (t : Fin n → X) : (word e t).length ≤ n := by
  classical
  simpa [word] using List.length_filter_le (fun a : X => decide (a ≠ e)) (List.ofFn t)

private lemma full_word {n : ℕ} {t : Fin n → X} (h : ∀ i, t i ≠ e) : word e t = List.ofFn t := by
  classical
  apply List.filter_eq_self.mpr
  intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  simp [h i]

/-- **Inclusion of successive James stages.**
Adjoining one copy of the basepoint to the front of a tuple induces the inclusion
$J_n(X)\to J_{n+1}(X)$: its reduced word is unchanged.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, construction before Proposition 3.22, p. 224. -/
def inclusion (n : ℕ) : Stage e n → Stage e (n + 1) :=
  Quotient.map (sa := Setoid.ker (word e (n := n))) (sb := Setoid.ker (word e (n := n + 1)))
    (fun x : Fin n → X => Fin.cons e x) (fun {x y} (h : word e x = word e y) => by
    change word e (Fin.cons e _) = word e (Fin.cons e _)
    simpa only [word_cons, ite_true] using h)

@[simp] theorem inclusion_project {n : ℕ} (x : Fin n → X) :
    inclusion e n (project e x) = project e (Fin.cons e x) := rfl

theorem inclusion_injective (n : ℕ) : Injective (inclusion e n) := by
  rintro ⟨x⟩ ⟨y⟩ h
  apply (project_eq_iff e).mpr
  simpa [word_cons] using (project_eq_iff e).mp h

private lemma inclusion_remove {n : ℕ} (t : Fin (n + 1) → X) (i : Fin (n + 1)) (hi : t i = e) :
    inclusion e n (project e (i.removeNth t)) = project e t := by
  apply (project_eq_iff e).mpr; simp [word_cons, word_remove e t i hi]

theorem project_insertNth {n : ℕ} (i : Fin (n + 1)) (t : Fin n → X) :
    project e (i.insertNth e t) = inclusion e n (project e t) := by
  simpa only [Fin.removeNth_insertNth] using
    (inclusion_remove e (i.insertNth e t) i (Fin.insertNth_apply_same ..)).symm

/-- **The fat wedge in a finite power of a based space.**
In $X^n$ the fat wedge consists of the tuples with at least one coordinate equal to the
basepoint. It is the union of the coordinate subspaces obtained by fixing one entry there.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, before Proposition 3.22, p. 224, for the coordinate subspaces glued
in the James construction. -/
def fatWedge (n : ℕ) : Set (Fin n → X) := {t | ∃ i, t i = e}

/-- **The inverse image of the preceding James stage.**
Under the quotient $X^{n+1}\to J_{n+1}(X)$, the inverse image of $J_n(X)$ is exactly the
fat wedge: a tuple represents a point of the preceding stage if and only if at least one
coordinate is the basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, before Proposition 3.22, p. 224, for the description by reduced words.
The inverse-image criterion is derived here. -/
@[simp] theorem project_mem_range_iff {n : ℕ} (t : Fin (n + 1) → X) :
    project e t ∈ range (inclusion e n) ↔ t ∈ fatWedge e (n + 1) := by
  constructor
  · rintro ⟨⟨u⟩, hu⟩
    by_contra h
    have hfull := full_word e (t := t) (fun i hi => h ⟨i, hi⟩)
    have he := (project_eq_iff e).mp hu
    change word e (Fin.cons e u) = word e t at he
    simp only [word_cons, ite_true, hfull] at he
    have hl := congrArg List.length he
    rw [List.length_ofFn] at hl; have := length_word_le e u; omega
  · rintro ⟨i, hi⟩; exact ⟨project e (i.removeNth t), inclusion_remove e t i hi⟩

variable [TopologicalSpace X]

theorem quotient_project (n : ℕ) : IsQuotientMap (project e (n := n)) := isQuotientMap_quotient_mk'

theorem continuous_inclusion (n : ℕ) : Continuous (inclusion e n) := by
  apply (quotient_project e n).continuous_iff.mpr
  have h : Continuous (fun t : Fin n → X => (Fin.cons e t : Fin (n + 1) → X)) :=
    continuous_pi fun i => by
      cases i using Fin.cases with
      | zero => exact continuous_const
      | succ i => exact continuous_apply i
  exact (quotient_project e (n + 1)).continuous.comp h

private lemma closed_inclusion (he : IsClosed ({e} : Set X)) (n : ℕ) :
    IsClosedEmbedding (inclusion e n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_inclusion e n)
    (inclusion_injective e n)
  intro A hA
  apply (quotient_project e (n + 1)).isClosed_preimage.mp
  have h : project e ⁻¹' (inclusion e n '' A) = ⋃ i : Fin (n + 1),
      {t | t i = e} ∩ (fun t => project e (i.removeNth t)) ⁻¹' A := by
    ext t; simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hzt⟩
      obtain ⟨i, hi⟩ := (project_mem_range_iff e t).mp ⟨z, hzt⟩
      exact ⟨i, hi, (inclusion_injective e n (hzt.trans (inclusion_remove e t i hi).symm)) ▸ hz⟩
    · rintro ⟨i, hi, h⟩; exact ⟨_, h, inclusion_remove e t i hi⟩
  rw [h]; apply isClosed_iUnion_of_finite; intro i
  have hd : Continuous (fun t : Fin (n + 1) → X => i.removeNth t) :=
    continuous_pi fun j => continuous_apply (i.succAbove j)
  exact (he.preimage (continuous_apply i)).inter
    (hA.preimage ((quotient_project e n).continuous.comp hd))

/-- **Closed James stage inclusions characterize closed basepoints.**
For every $n\ge0$, the inclusion $J_n(X)\to J_{n+1}(X)$ is a closed embedding if and only
if the basepoint is closed in $X$. Here finite powers have the ordinary product topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, before Proposition 3.22, p. 224, for stage inclusions as subcomplexes
when the basepoint is a 0-cell. The closed-embedding criterion for ordinary powers is derived
here. -/
theorem isClosedEmbedding_inclusion_iff (n : ℕ) :
    IsClosedEmbedding (inclusion e n) ↔ IsClosed ({e} : Set X) := by
  refine ⟨fun h => ?_, fun he => closed_inclusion e he n⟩
  let diag (x : X) : Fin (n + 1) → X := fun _ => x
  have hc : Continuous diag := continuous_pi fun _ => continuous_id
  have heq : (project e ∘ diag) ⁻¹' range (inclusion e n) = {e} := by
    ext x; change project e (diag x) ∈ range (inclusion e n) ↔ x = e
    rw [project_mem_range_iff]; exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
  rw [← heq]; exact h.isClosed_range.preimage ((quotient_project e _).continuous.comp hc)

-- The quotient identifying just one subset, encoded as the kernel of a function to Option.
-- This avoids making any choice of a representative of the collapsed class.
def collapseRelation {Y : Type*} (A : Set Y) : Setoid Y := by
  classical exact Setoid.ker (fun y : Y => if y ∈ A then none else some y)

theorem collapseRelation_iff {Y : Type*} (A : Set Y) (x y : Y) :
    collapseRelation A x y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  classical
  change (if x ∈ A then none else some x) = (if y ∈ A then none else some y) ↔ _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy] <;> grind

/-- **Positive smash power as a quotient of a Cartesian power.**
The $(n+1)$-fold smash power of $(X,e)$ is the quotient of the ordinary Cartesian power
$X^{n+1}$ obtained by collapsing its fat wedge to a point and making no further identifications.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 10, for the binary smash product, and proof of Proposition 4I.2,
p. 468, for smash powers in the connected CW setting. Here ordinary product topologies are used. -/
abbrev SmashPowerSucc (n : ℕ) := Quotient (collapseRelation (fatWedge e (n + 1)))

/-- **Quotient of a finite James stage by its predecessor.**
The $(n+1)$st filtration quotient is $J_{n+1}(X)$ with the entire image of $J_n(X)$ collapsed
to a single point, with its quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 4I.2, p. 468, for the layers of the connected CW filtration.
The ordinary-product quotient is used here. -/
abbrev Layer (n : ℕ) := Quotient (collapseRelation (range (inclusion e n)))

private def toLayer (n : ℕ) : C(Fin (n + 1) → X, Layer e n) :=
  ⟨Quotient.mk _ ∘ project e, continuous_quotient_mk'.comp (quotient_project e _).continuous⟩

private lemma layer_kernel (n : ℕ) (x y : Fin (n + 1) → X) :
    toLayer e n x = toLayer e n y ↔ collapseRelation (fatWedge e (n + 1)) x y := by
  change Quotient.mk _ (project e x) = Quotient.mk _ (project e y) ↔ _
  rw [Quotient.eq, collapseRelation_iff, collapseRelation_iff, project_mem_range_iff,
    project_mem_range_iff]
  refine ⟨?_, fun h => h.imp (congrArg (project e)) id⟩
  rintro (h | h)
  · by_cases hx : x ∈ fatWedge e (n + 1)
    · exact Or.inr ⟨hx, (project_mem_range_iff e y).mp (h ▸ (project_mem_range_iff e x).mpr hx)⟩
    · have hy : y ∉ fatWedge e (n + 1) := fun hy => hx ((project_mem_range_iff e x).mp
        (h.symm ▸ (project_mem_range_iff e y).mpr hy))
      have heq := (project_eq_iff e).mp h
      rw [full_word e (fun i hi => hx ⟨i, hi⟩), full_word e (fun i hi => hy ⟨i, hi⟩)] at heq
      exact Or.inl (List.ofFn_injective heq)
  · exact Or.inr h

/-- **Each positive James filtration quotient is the corresponding smash power.**
For a based space $(X,e)$ and $n\ge0$, there is a homeomorphism from $X^{\wedge(n+1)}$ to
$J_{n+1}(X)/J_n(X)$. It takes the class of a tuple to the class of the word represented by
that same tuple. Both sides use the quotient topologies from ordinary finite products;
no separation hypothesis on the basepoint is needed for this identification.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 4I.2, p. 468, for the quotient calculation in the
connected CW setting. The ordinary-product statement for arbitrary based spaces is derived here. -/
@[no_expose] def smashHomeomorphLayer (n : ℕ) : SmashPowerSucc e n ≃ₜ Layer e n :=
  let q := toLayer e n
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'.comp (quotient_project e _)
  (Homeomorph.Quotient.congrRight (fun x y => (layer_kernel e n x y).symm)).trans
    (Topology.IsQuotientMap.homeomorph (f := q) hq)

@[simp] theorem smashHomeomorphLayer_project {n : ℕ} (t : Fin (n + 1) → X) :
    smashHomeomorphLayer e n (Quotient.mk _ t) = Quotient.mk _ (project e t) := by
  unfold smashHomeomorphLayer; rfl

section Maps

variable {Y : Type*} [TopologicalSpace Y] {d : Y} (f : C(X, Y)) (hf : f e = d)

include hf in
private lemma word_image {n : ℕ} (t : Fin n → X) :
    word d (f ∘ t) = (by classical exact ((word e t).map f).filter (· ≠ d)) := by
  classical
  induction n with
  | zero => simp [word]
  | succ n ih =>
    obtain ⟨a, t, rfl⟩ := Fin.exists_cons t
    rw [Fin.comp_cons, word_cons, word_cons, ih]
    by_cases ha : a = e
    · subst a; simp [hf]
    · by_cases hfa : f a = d <;> simp [ha, hfa]

/-- **Based maps on finite James stages.**
A basepoint-preserving continuous map induces a continuous map on each James stage: apply it
to the letters in order and delete any occurrences of the target basepoint. A nonbasepoint
letter is allowed to become the basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, before Proposition 3.22, p. 224, for the reduced-word construction.
The induced maps for arbitrary based spaces with ordinary finite products are derived here. -/
@[no_expose] def mapStage (n : ℕ) : C(Stage e n, Stage d n) where
  toFun := Quotient.map (sa := Setoid.ker (word e (n := n))) (sb := Setoid.ker (word d (n := n)))
    (fun t => f ∘ t) (fun {x y} (h : word e x = word e y) => by
      change word d (f ∘ x) = word d (f ∘ y); rw [word_image e f hf, word_image e f hf, h])
  continuous_toFun := (quotient_project e n).continuous_iff.mpr
    ((quotient_project d n).continuous.comp (continuous_pi fun i => f.continuous.comp
      (continuous_apply i) : Continuous (fun t : Fin n → X => f ∘ t)))

@[simp] theorem mapStage_project {n : ℕ} (t : Fin n → X) :
    mapStage e f hf n (project e t) = project d (f ∘ t) := by unfold mapStage; rfl

@[simp] theorem mapStage_inclusion {n : ℕ} (z : Stage e n) :
    mapStage e f hf (n + 1) (inclusion e n z) = inclusion d n (mapStage e f hf n z) := by
  induction z using Quotient.inductionOn with | _ t =>
    change mapStage e f hf _ (project e (Fin.cons e t)) = inclusion d _ (mapStage e f hf _ _)
    rw [mapStage_project, mapStage_project, inclusion_project, Fin.comp_cons, hf]

private def collapseMap {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {A : Set U} {B : Set V} (g : C(U, V)) (hg : MapsTo g A B) :
    C(Quotient (collapseRelation A), Quotient (collapseRelation B)) := by
  let h {x y : U} (hxy : collapseRelation A x y) : collapseRelation B (g x) (g y) :=
    (collapseRelation_iff B _ _).mpr (((collapseRelation_iff A _ _).mp hxy).imp
      (congrArg g) (fun h => ⟨hg h.1, hg h.2⟩))
  exact ⟨Quotient.map g (fun _ _ hxy => h hxy), continuous_quot_map _ g.continuous⟩

/-- **Induced map on James filtration quotients.**
A based continuous map induces a continuous map on $J_{n+1}/J_n$: apply the map to each
letter of a representative. Words already in the preceding stage still represent the
collapsed point in the target.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 4I.2, p. 468, for the filtration quotients in the connected
CW setting. The maps between ordinary-product filtration quotients are derived here. -/
@[no_expose] def mapLayer (n : ℕ) : C(Layer e n, Layer d n) :=
  collapseMap (mapStage e f hf (n + 1)) (by
    rintro _ ⟨z, rfl⟩; exact ⟨_, (mapStage_inclusion e f hf z).symm⟩)

@[simp] theorem mapLayer_project (n : ℕ) (z : Stage e (n + 1)) :
    mapLayer e f hf n (Quotient.mk _ z) = Quotient.mk _ (mapStage e f hf (n + 1) z) := by
  unfold mapLayer; rfl

/-- **Coordinatewise maps of positive smash powers.**
Applying a based continuous map to all $n+1$ coordinates induces a continuous map of
positive smash powers. A tuple maps to the basepoint whenever at least one of its entries
maps to the target basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 4I.2, p. 468, for the smash-power model in the connected CW
setting. The induced maps for ordinary finite powers are derived here. -/
@[no_expose] def mapSmash (n : ℕ) : C(SmashPowerSucc e n, SmashPowerSucc d n) :=
  collapseMap (⟨fun t : Fin (n + 1) → X => f ∘ t,
    continuous_pi fun i => f.continuous.comp (continuous_apply i)⟩ : C(_, Fin (n + 1) → Y)) (by
      rintro t ⟨i, hi⟩; exact ⟨i, (congrArg f hi).trans hf⟩)

@[simp] theorem mapSmash_project (n : ℕ) (t : Fin (n + 1) → X) :
    mapSmash e f hf n (Quotient.mk _ t) = Quotient.mk _ (f ∘ t) := by unfold mapSmash; rfl

/-- **Naturality of the James filtration quotient.**
For a basepoint-preserving continuous map, the homeomorphism from the positive smash power
to the corresponding James filtration quotient commutes with the maps induced on both
quotients by applying the given map to the coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 4I.2, p. 468, for the identification in the connected
CW setting. Its naturality for arbitrary based continuous maps is derived here. -/
theorem smashHomeomorphLayer_natural (n : ℕ) (s : SmashPowerSucc e n) :
    mapLayer e f hf n (smashHomeomorphLayer e n s) =
      smashHomeomorphLayer d n (mapSmash e f hf n s) := by
  induction s using Quotient.inductionOn with | _ t =>
    simp only [smashHomeomorphLayer_project, mapLayer_project, mapSmash_project, mapStage_project]

end Maps

end AlgebraicTopology.James
