/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.Finsupp.Basic
public import MathlibExt.Algebra.Homology.TwoTermComplex
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Compactly supported simplicial cohomology of the triangulated real line

Vertices are the integers. Edge $i$ is oriented from $i$ to $i+1$; there are no cells in
higher dimensions. The complex below uses finitely supported functions on these cells.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Example 3.32, p. 242. Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex MathlibExt.Algebra.Homology

namespace AlgebraicTopology.IntegerLine

universe u

variable (G : Type u) [AddCommGroup G]

/-- **Compact support on the unit edges of the real line.** For an abelian group $G$, an
assignment $b:\mathbb Z\to G$ to the edges $[i,i+1]$ is nonzero on finitely many edges if and
only if all edges on which it is nonzero are contained in one compact subset of $\mathbb R$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242, for the integer triangulation and the finite-support
convention; the geometric characterization using the closed edges is derived here. -/
theorem finite_edgeSupport_iff (b : ℤ → G) :
    (Function.support b).Finite ↔ ∃ K : Set ℝ, IsCompact K ∧
      ∀ i : ℤ, b i ≠ 0 → Set.Icc (i : ℝ) (i + 1) ⊆ K := by
  constructor
  · intro h
    refine ⟨⋃ i ∈ Function.support b, Set.Icc (i : ℝ) (i + 1),
      h.isCompact_biUnion (fun _ _ => isCompact_Icc), ?_⟩
    exact fun i hi x hx => Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩
  · rintro ⟨K, hK, h⟩
    obtain ⟨l, hl⟩ := hK.bddBelow
    obtain ⟨u, hu⟩ := hK.bddAbove
    obtain ⟨m, hm⟩ := exists_int_le l
    obtain ⟨n, hn⟩ := exists_int_ge u
    apply (Set.finite_Icc m n).subset
    intro i hi
    have hmem : (i : ℝ) ∈ K := h i hi ⟨le_rfl, by linarith⟩
    exact ⟨by exact_mod_cast hm.trans (hl hmem), by exact_mod_cast (hu hmem).trans hn⟩

/-- **Coboundary on the oriented integer edges of the real line.** For an abelian group $G$,
a finitely supported vertex cochain $a$ has coboundary $a(i+1)-a(i)$ on the edge from $i$
to $i+1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242, using increasing orientation on the edges. -/
def coboundary : (ℤ →₀ G) →+ ℤ →₀ G :=
  Finsupp.comapDomain.addMonoidHom (add_left_injective (1 : ℤ)) - AddMonoidHom.id _

@[simp]
lemma coboundary_apply (a : ℤ →₀ G) (i : ℤ) : coboundary G a i = a (i + 1) - a i := rfl

private lemma coboundary_single (i : ℤ) (v : G) :
    coboundary G (Finsupp.single i v) = Finsupp.single (i - 1) v - Finsupp.single i v := by
  ext j
  simp only [coboundary_apply, Finsupp.sub_apply, Finsupp.single_apply,
    show i = j + 1 ↔ i - 1 = j by omega]

private lemma coboundary_injective : Function.Injective (coboundary G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra h
  have hs := Finsupp.support_nonempty_iff.mpr h
  let m := a.support.max' hs
  have hmem : m ∈ a.support := Finset.max'_mem ..
  have hout : m + 1 ∉ a.support := by
    intro hm
    have := Finset.le_max' a.support _ hm
    change m + 1 ≤ m at this
    omega
  have he : a (m + 1) - a m = 0 := DFunLike.congr_fun ha m
  exact (Finsupp.mem_support_iff.mp hmem) ((sub_eq_zero.mp he).symm.trans
    (Finsupp.notMem_support_iff.mp hout))

/-- **Sum over the oriented edges.** A compactly supported simplicial one-cochain on the
integer triangulation of $\mathbb R$ with values in an abelian group $G$ has a total in $G$,
the sum of its finitely many nonzero edge values.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242. -/
def edgeSum : (ℤ →₀ G) →+ G := Finsupp.liftAddHom fun _ => AddMonoidHom.id G

@[simp]
lemma edgeSum_single (i : ℤ) (v : G) : edgeSum G (Finsupp.single i v) = v :=
  Finsupp.liftAddHom_apply_single ..

private lemma coboundary_comp_edgeSum :
    AddCommGrpCat.ofHom (coboundary G) ≫ AddCommGrpCat.ofHom (edgeSum G) = 0 := by
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext
  intro i v
  change edgeSum G (coboundary G (Finsupp.single i v)) = 0
  simp [coboundary_single]

-- A homomorphism killing coboundaries takes the same value on a point mass on every edge.
private lemma single_eq_at_zero {T : AddCommGrpCat.{u}}
    (f : AddCommGrpCat.of (ℤ →₀ G) ⟶ T) (hf : AddCommGrpCat.ofHom (coboundary G) ≫ f = 0)
    (v : G) (i : ℤ) : f (Finsupp.single i v) = f (Finsupp.single 0 v) := by
  have step (j : ℤ) : f (Finsupp.single (j - 1) v) = f (Finsupp.single j v) := by
    have he := ConcreteCategory.congr_hom hf (Finsupp.single j v)
    change f.hom (coboundary G (Finsupp.single j v)) = 0 at he
    rw [coboundary_single, map_sub] at he
    exact sub_eq_zero.mp he
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (by simpa using (step ((n : ℤ) + 1)).symm :
      f (Finsupp.single ((n : ℤ) + 1) v) = f (Finsupp.single (n : ℤ) v)).trans ih
  | pred n ih => exact (step (-(n : ℤ))).trans ih

private def sumIsCokernel : IsColimit (CokernelCofork.ofπ
    (AddCommGrpCat.ofHom (edgeSum G)) (coboundary_comp_edgeSum G)) := by
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun f _ => AddCommGrpCat.ofHom (f.hom.comp (Finsupp.singleAddHom (0 : ℤ)))) ?_ ?_
  · intro T f hf
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i v
    change f (Finsupp.single 0 (edgeSum G (Finsupp.single i v))) = f (Finsupp.single i v)
    rw [edgeSum_single]
    exact (single_eq_at_zero G f hf v i).symm
  · intro T f hf m hm
    ext v
    have he := ConcreteCategory.congr_hom hm (Finsupp.single 0 v)
    change m (edgeSum G (Finsupp.single 0 v)) = f (Finsupp.single 0 v) at he
    rw [edgeSum_single] at he
    exact he

/-- **Compactly supported simplicial cochains of the integer triangulation.** For an abelian
group $G$, the vertices of $\mathbb R$ at the integers and its oriented unit edges each carry
finitely supported $G$-valued functions in degrees zero and one respectively. The coboundary
on the edge $[i,i+1]$ is the value at its terminal vertex minus the value at its initial
vertex. There are no higher cochains.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242. -/
def cochains : CochainComplex AddCommGrpCat.{u} ℕ :=
  twoTermComplex (AddCommGrpCat.ofHom (coboundary G))

/-- **Vanishing in degree zero on the triangulated real line.** The compactly supported
simplicial cohomology $H_c^0$ of the integer triangulation of $\mathbb R$ is zero for every
abelian coefficient group $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242. -/
theorem isZero_cohomology_zero : IsZero ((cochains G).homology 0) := by
  let C := cochains G
  let S := C.sc' 0 0 1
  have hf : S.f = 0 := C.shape 0 0 (by simp [ComplexShape.up])
  have hg : Mono S.g := by
    change Mono ((twoTermComplex (AddCommGrpCat.ofHom (coboundary G))).d 0 1)
    rw [twoTermComplex_d_zero]
    exact (AddCommGrpCat.mono_iff_injective _).mpr (coboundary_injective G)
  exact (S.exact_iff_isZero_homology.mp ((S.exact_iff_mono hf).mpr hg)).of_iso
    (C.homologyIsoSc' 0 0 1 (by simp) (by simp))

private def oneData : ((cochains G).sc' 0 1 2).LeftHomologyData := by
  let S := (cochains G).sc' 0 1 2
  have hg : S.g = 0 := (Limits.isZero_zero _).eq_of_tgt _ _
  have hf : S.f = AddCommGrpCat.ofHom (coboundary G) := twoTermComplex_d_zero _
  let g := AddCommGrpCat.ofHom (edgeSum G)
  have w : S.f ≫ g = 0 := hf ▸ coboundary_comp_edgeSum G
  refine ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork S hg (CokernelCofork.ofπ g w) ?_
  exact sumIsCokernel G

/-- **Degree-one compactly supported simplicial cohomology of the real line.** For every
abelian group $G$, summing a one-cochain along the unit edges oriented from left to right
induces an isomorphism from $H_c^1$ of the integer triangulation of $\mathbb R$ onto $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Example 3.32, p. 242. -/
@[no_expose] def cohomologyOneIso : (cochains G).homology 1 ≅ AddCommGrpCat.of G :=
  (cochains G).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ (oneData G).homologyIso

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma cohomologyOneIso_on_cycles :
    (cochains G).homologyπ 1 ≫ (cohomologyOneIso G).hom =
      (cochains G).iCycles 1 ≫ AddCommGrpCat.ofHom (edgeSum G) := by
  let K := cochains G
  let S := K.sc' 0 1 2
  let h := oneData G
  have hi : h.cyclesIso.hom = S.iCycles := by
    have e := h.cyclesIso_hom_comp_i
    change h.cyclesIso.hom ≫ 𝟙 _ = S.iCycles at e
    simpa only [Category.comp_id] using e
  unfold cohomologyOneIso
  rw [Iso.trans_hom, π_homologyIsoSc'_hom_assoc, h.homologyπ_comp_homologyIso_hom,
    hi, cyclesIsoSc'_hom_iCycles_assoc]
  rfl

end AlgebraicTopology.IntegerLine
