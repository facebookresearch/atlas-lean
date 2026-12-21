/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Relative
import Mathlib.Tactic

/-!
# Product charts over the relative interiors of simplex faces
-/

public noncomputable section
open Set Function Convexity Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*}

/-- **Open face of the simplex.** The points $t$ of the standard simplex with $t_i>0$ exactly
for $i\in S$. -/
@[expose]
def stratum (S : Set ι) : Set (StdSimplex ℝ ι) := {t | ∀ i, 0 < t.weights i ↔ i ∈ S}

/-- **Phases extended by one.** The family of unit complex numbers equal to $g_i$ for $i\in
S\setminus\{a\}$ and to $1$ elsewhere. -/
@[expose]
def fill (S : Set ι) (a : ι) (g : (S \ {a} : Set ι) → Circle) (i : ι) : Circle := by
  classical
  exact if h : i ∈ S \ {a} then g ⟨i,h⟩ else 1

lemma fill_kept (S : Set ι) (a : ι) (g : (S \ {a} : Set ι) → Circle) (j : (S \ {a} : Set ι)) :
    fill S a g j = g j := by simp [fill,j.property]

lemma fill_anchor (S : Set ι) (a : ι) (g : (S \ {a} : Set ι) → Circle) : fill S a g a = 1 := by
  simp [fill]

lemma continuous_fill (S : Set ι) (a : ι) : Continuous (fill S a) := by
  apply continuous_pi; intro j
  by_cases h : j ∈ S \ {a}
  · simpa only [fill,dite_eq_left h] using
      continuous_apply (⟨j,h⟩ : ↥(S \ {a})) (A := fun _ => Circle)
  · simp only [fill,dite_eq_right h]; exact continuous_const

variable [Fintype ι]

lemma marked_rebuild (S : Set ι) {a : ι} (ha : a ∈ S) (p : ℙ ℂ (ι → ℂ))
    (hs : weights p ∈ stratum S) :
    assemble (weights p) (fill S a (fun j => relative a j.val p)) = p := by
  obtain ⟨g,e⟩ := representation p
  refine ((same_assembly (weights p) _ g).mpr ⟨(g a)⁻¹,?_⟩).trans e
  intro i pos; by_cases eq : i = a
  · subst i; simp [fill_anchor]
  · have h : i ∈ S \ {a} := ⟨(hs i).mp pos,eq⟩
    rw [show fill S a (fun j => relative a j.val p) i = relative a i p from fill_kept _ _ _ ⟨i,h⟩]
    rw [← e,relative_read _ g ((hs a).mpr ha) pos]; exact div_eq_inv_mul ..

/-- **Over the relative interior of a simplex face the projective torus map is a product.**
Fix a nonempty support $S$ in a finite coordinate set and mark $a\in S$. The projective points
with this exact support are homeomorphic to the simplex weights positive precisely on $S$
times one circle for each member of $S$ other than $a$. The first component records the
weights; the second records the phases of the homogeneous ratios $z_j/z_a$.

Source: Derived here for the orbit and isotropy classifications posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
def face_chart (S : Set ι) (a : ι) (ha : a ∈ S) :
    (weights ⁻¹' stratum S) ≃ₜ (stratum S × ((S \ {a} : Set ι) → Circle)) where
  toFun p := (⟨weights p.val,p.property⟩,fun j => relative a j.val p.val)
  invFun u := ⟨assemble u.1.val (fill S a u.2),by
    change weights _ ∈ stratum S; rw [section_read.2]; exact u.1.property⟩
  left_inv p := Subtype.ext (marked_rebuild S ha p.val p.property)
  right_inv u := by
    apply Prod.ext
    · exact Subtype.ext (section_read.2 ..)
    · funext j; change relative a j.val (assemble u.1.val (fill S a u.2)) = u.2 j
      rw [relative_read _ _ ((u.1.property a).mpr ha) ((u.1.property j).mpr j.property.1),
        fill_kept,fill_anchor,div_one]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_weights.comp continuous_subtype_val).subtype_mk _
    · apply continuous_pi; intro j; apply continuous_iff_continuousAt.mpr; intro p
      exact (relative_continuousAt a j.val p.val ((p.property a).mpr ha)
        ((p.property j.val).mpr j.property.1)).comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk; exact continuous_assemble.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_fill S a).comp continuous_snd))

lemma face_read (S : Set ι) (a : ι) (ha : a ∈ S) (p : weights ⁻¹' stratum S) :
    ((face_chart S a ha p).1.val = weights p.val) ∧
    ∀ j, (face_chart S a ha p).2 j = relative a j.val p.val := ⟨rfl,fun _ => rfl⟩

end Topology.ProjectiveTorus
