/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Trace
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Simultaneous polygonal paths on prescribed complex joining lines
-/

public noncomputable section
open Set
namespace Topology.ComplexAlgebraicDetours

variable {σ ι κ : Type*} [Countable ι] (I : ι → Ideal (MvPolynomial σ ℂ))

omit [Countable ι] in
lemma clear_iff (x y : σ → ℂ) (t : ℝ) : t ∉ blocked I x y ↔
    range (detour x y t) ⊆ (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ := by
  change ¬ (range (detour x y t) ∩ ⋃ i, MvPolynomial.zeroLocus ℂ (I i)).Nonempty ↔ _
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, subset_compl_iff_disjoint_right]

/-- **One height avoids countably many algebraic obstacles for countably many endpoint pairs.**
In a complex coordinate space, prescribe countably many pairs outside a countable union of
polynomial zero loci. All but countably many real heights $t$ work simultaneously: for each
pair $x,y$ the two segments through $x+(1/2+it)(y-x)$ stay in the complement. The shared value
is the height parameter, not necessarily a shared point of the coordinate space.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem common_heights [Countable κ] (x y : κ → σ → ℂ)
    (hx : ∀ j i, x j ∉ MvPolynomial.zeroLocus ℂ (I i))
    (hy : ∀ j i, y j ∉ MvPolynomial.zeroLocus ℂ (I i)) :
    {t : ℝ | ¬ ∀ j, range (detour (x j) (y j) t) ⊆
      (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ}.Countable := by
  apply (countable_iUnion (fun j => countable_blocked I (hx j) (hy j))).mono
  intro t ht; by_contra h
  apply ht; intro j; apply (clear_iff I _ _ _).mp
  exact fun h' => h (mem_iUnion.mpr ⟨j, h'⟩)

lemma choose_height [Countable κ] (x y : κ → σ → ℂ)
    (hx : ∀ j i, x j ∉ MvPolynomial.zeroLocus ℂ (I i))
    (hy : ∀ j i, y j ∉ MvPolynomial.zeroLocus ℂ (I i)) {U : Set ℝ} (op : IsOpen U)
    (ne : U.Nonempty) : ∃ t ∈ U, ∀ j,
      range (detour (x j) (y j) t) ⊆ (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ := by
  obtain ⟨t, good, ht⟩ := ((common_heights I x y hx hy).dense_compl ℝ).exists_mem_open op ne
  exact ⟨t, ht, not_not.mp good⟩

/-- **The complement of countably many complex algebraic sets is polygonally connected.**
For any two surviving points in complex $n$-space after deleting countably many algebraic
sets, there is a polygonal path in the complement, with two real straight segments contained
in the complex line through the points. For equal endpoints the path may be constant. Each
obstacle may be specified by an arbitrary ideal of polynomials, not just a single equation.

Source: Polygonal connectivity is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
The two-segment form on the joining line is derived here. -/
theorem algebraic_complement {n : ℕ} (J : ι → Ideal (MvPolynomial (Fin n) ℂ))
    {x y : Fin n → ℂ} (hx : x ∉ ⋃ i, MvPolynomial.zeroLocus ℂ (J i))
    (hy : y ∉ ⋃ i, MvPolynomial.zeroLocus ℂ (J i)) :
    ∃ t : ℝ, range ((Path.segment x (bend x y t)).trans (Path.segment (bend x y t) y)) ⊆
      (⋃ i, MvPolynomial.zeroLocus ℂ (J i))ᶜ := by
  obtain ⟨t, _, h⟩ := choose_height J (fun _ : Unit => x) (fun _ => y)
    (fun _ i hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) (fun _ i hi => hy (mem_iUnion.mpr ⟨i, hi⟩))
    isOpen_univ univ_nonempty
  exact ⟨t, h ()⟩

end Topology.ComplexAlgebraicDetours
