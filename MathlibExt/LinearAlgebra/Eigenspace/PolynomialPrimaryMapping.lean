/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Polynomial spectral mapping for generalized eigenspaces -/

open Module Polynomial Submodule
open scoped DirectSum

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- Divisibility before evaluation puts the vanishing factor on the right of the composition.
private theorem primary_le_aeval (T : End K V) (p : K[X]) (a : K) :
    T.maxGenEigenspace a ≤ (aeval T p).maxGenEigenspace (p.eval a) := by
  intro x hx
  obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace a x).mp hx
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  refine ((aeval T p).mem_maxGenEigenspace _ x).mpr ⟨n, ?_⟩
  have heq : (aeval T p - p.eval a • 1) ^ n = aeval T (q ^ n) * (T - a • 1) ^ n := calc
    _ = aeval T ((p - C (p.eval a)) ^ n) := by simp [Algebra.algebraMap_eq_smul_one]
    _ = _ := by rw [hq, mul_comm (X - C a) q, mul_pow]; simp [Algebra.algebraMap_eq_smul_one]
  rw [heq, mul_apply_eq_comp, hn, map_zero]

variable [FiniteDimensional K V] [IsAlgClosed K]

/-- **Polynomial evaluation groups generalized eigenspaces by their image eigenvalue.**
For an endomorphism $T$ of a finite-dimensional vector space over an algebraically closed field,
let $G_λ(T)$ denote its generalized eigenspace at $λ$. For every polynomial $p$ and scalar $μ$,
$G_μ(p(T))$ is the internal direct sum of the $G_λ(T)$ for eigenvalues $λ$ with $p(λ)=μ$.
The summands are indexed by distinct eigenvalues, even when several have the same image.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§5B, Exercise 4, p. 151](https://linear.axler.net/LADR4e.pdf#page=165), for set-level spectral
mapping of nonconstant polynomials over the complex numbers. Axler’s
[Theorem 8.22(c), p. 309](https://linear.axler.net/LADR4e.pdf#page=323) gives the complex
generalized eigenspace decomposition. The fiberwise direct sum for all polynomials over
algebraically closed fields, including the zero-dimensional case, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §2.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §3. -/
public theorem maxGenEigenspace_aeval_directSum (T : End K V) (p : K[X]) (μ : K) :
    let D := fun l : {l : T.Eigenvalues // p.eval (l : K) = μ} => T.maxGenEigenspace (l.val : K)
    iSupIndep D ∧ (aeval T p).maxGenEigenspace μ = ⨆ l, D l := by
  classical
  intro D
  refine ⟨T.independent_maxGenEigenspace.comp
    (Subtype.val_injective.comp Subtype.val_injective), ?_⟩
  -- The target primary space is disjoint from the sum of all the other target primary spaces.
  let U := aeval T p
  let A := ⨆ l, D l
  let B := ⨆ ν : K, ⨆ (_ : ν ≠ μ), U.maxGenEigenspace ν
  have ha : A ≤ U.maxGenEigenspace μ := iSup_le fun l => l.property ▸ primary_le_aeval T p l.val
  have hd : Disjoint (U.maxGenEigenspace μ) B := U.independent_maxGenEigenspace μ
  have htop : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← T.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun l => ?_
    by_cases hl : T.HasEigenvalue l
    · by_cases he : p.eval l = μ
      · exact (le_iSup D (⟨⟨l, hl⟩, he⟩ : {l : T.Eigenvalues // p.eval (l : K) = μ})).trans
          le_sup_left
      · have hB : U.maxGenEigenspace (p.eval l) ≤ B :=
          le_iSup₂ (f := fun ν (_ : ν ≠ μ) => U.maxGenEigenspace ν) (p.eval l) he
        exact (primary_le_aeval T p l).trans (hB.trans le_sup_right)
    · have hbot : T.maxGenEigenspace l = ⊥ := by
        by_contra h; exact hl (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one
          (k := ⊤) (by simp) |>.mp h)
      simp [hbot]
  apply le_antisymm _ ha
  intro x hx
  obtain ⟨a, ha', b, hb', hab⟩ := Submodule.mem_sup.mp (htop ▸ mem_top : x ∈ A ⊔ B)
  have hb : b ∈ U.maxGenEigenspace μ := by
    simpa [← hab] using (U.maxGenEigenspace μ).sub_mem hx (ha ha')
  have hz := Submodule.disjoint_def.mp hd b hb hb'
  simpa [← hab, hz] using ha'

open Classical in
/-- **Algebraic multiplicities add when a polynomial sends eigenvalues to the same scalar.**
Let $T$ be an endomorphism of a finite-dimensional vector space over an algebraically closed
field, $p$ a polynomial and $μ$ a scalar. The multiplicity of $μ$ in the characteristic
polynomial of $p(T)$ is the sum of the original algebraic multiplicities of the distinct
eigenvalues of $T$ that map to $μ$. The sum is zero when no eigenvalue maps to $μ$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8B, Definition 8.23, p. 310](https://linear.axler.net/LADR4e.pdf#page=324), defines the
multiplicity of a complex eigenvalue by the dimension of its generalized eigenspace. The sum of
characteristic-root multiplicities over each polynomial fiber, including empty fibers, is derived
here for arbitrary algebraically closed fields.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §2.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §3. -/
public theorem rootMultiplicity_charpoly_aeval (T : End K V) (p : K[X]) (μ : K) :
    (aeval T p).charpoly.rootMultiplicity μ =
      ∑ l : {l : T.Eigenvalues // p.eval (l : K) = μ},
        T.charpoly.rootMultiplicity (l.val : K) := by
  let F := {l : T.Eigenvalues // p.eval (l : K) = μ}
  let A (l : F) := T.maxGenEigenspace (l.val : K)
  obtain ⟨hA, hG⟩ := maxGenEigenspace_aeval_directSum T p μ
  calc
    _ = finrank K (iSup A : Submodule K V) := by rw [← LinearMap.finrank_maxGenEigenspace_eq, hG]
    _ = finrank K (⨁ l, A l) := by
      rw [← DirectSum.range_coeLinearMap]
      exact LinearMap.finrank_range_of_inj hA.dfinsupp_lsum_injective
    _ = ∑ l : {l : T.Eigenvalues // p.eval (l : K) = μ}, finrank K (A l) :=
      Module.finrank_directSum ..
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ LinearMap.finrank_maxGenEigenspace_eq ..

/-- **The characteristic roots of a polynomial in an operator, counted with multiplicity.**
Let $T$ be an endomorphism of a finite-dimensional vector space over an algebraically closed
field and $p$ a polynomial. Applying $p$ to the multiset of characteristic roots of $T$ gives
exactly the multiset of characteristic roots of $p(T)$, even for nondiagonalizable $T$ or a
constant polynomial.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§5B, Exercise 4, p. 151](https://linear.axler.net/LADR4e.pdf#page=165), for set-level spectral
mapping of nonconstant polynomials over the complex numbers. The characteristic-root multiset
formula over algebraically closed fields, including constant polynomials, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §2. -/
public theorem roots_charpoly_aeval (T : End K V) (p : K[X]) :
    (aeval T p).charpoly.roots = T.charpoly.roots.map p.eval := by
  classical
  apply Multiset.ext.mpr
  intro μ
  rw [Polynomial.count_roots, rootMultiplicity_charpoly_aeval T p μ,
    Multiset.count_map, ← Multiset.toFinset_sum_count_eq]
  have hroot (x : K) : x ∈ T.charpoly.roots ↔ T.HasEigenvalue x :=
    (Polynomial.mem_roots T.charpoly_monic.ne_zero).trans
      (T.hasEigenvalue_iff_isRoot_charpoly x).symm
  refine Finset.sum_bij (fun l _ ↦ (l.val : K)) ?_
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ ?_
  · intro l _
    exact Multiset.mem_toFinset.mpr <| Multiset.mem_filter.mpr
      ⟨(hroot _).mpr l.val.property, l.property.symm⟩
  · intro x hx
    obtain ⟨hx, hμ⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
    exact ⟨⟨⟨x, (hroot x).mp hx⟩, hμ.symm⟩, Finset.mem_univ _, rfl⟩
  · intro l _
    rw [Multiset.count_filter_of_pos (p := fun x ↦ μ = p.eval x) l.property.symm,
      Polynomial.count_roots]

end Module.End
