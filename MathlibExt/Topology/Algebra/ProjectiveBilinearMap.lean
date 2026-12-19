/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projective multiplication from a bilinear map without zero divisors

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.21 and the paragraph following it, p. 223.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Function Module
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Algebra

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

private def imageLine (b : E →ₗ[K] F →ₗ[K] G) (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0)
    (p : ℙ K E × ℙ K F) : ℙ K G :=
  mk K (b p.1.rep p.2.rep) (hb _ p.1.rep_ne_zero _ p.2.rep_ne_zero)

private lemma imageLine_mk (b : E →ₗ[K] F →ₗ[K] G) (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0)
    (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0) :
    imageLine b hb (mk K x hx, mk K y hy) = mk K (b x y) (hb x hx y hy) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K y hy
  apply (mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨(a : K) * (c : K), ?_⟩
  change _ = b (mk K x hx).rep (mk K y hy).rep
  rw [← ha, ← hc]
  simp only [Units.smul_def, map_smul, LinearMap.smul_apply, mul_smul]
  exact smul_comm _ _ _

private lemma injective_slice (b : E →ₗ[K] F →ₗ[K] G) (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0)
    {x : E} (hx : x ≠ 0) : Injective (b x) :=
  (injective_iff_map_eq_zero _).2 fun y hy => by_contra fun h => hb x hx y h hy

end Algebra

section Topology

variable {K E F G : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup G] [NormedSpace K G]

/-- **Projectivization of a bilinear map without zero divisors.**
Let $E,F,G$ be normed spaces over a nontrivially normed field $K$. A bounded bilinear map
$b:E\times F\to G$ nonzero on every pair of nonzero vectors induces a continuous map
of projective spaces
$([x],[y])\mapsto[b(x,y)]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for multiplication on a real division algebra,
and the paragraph following it, which applies the same argument with $\mathbb C$ in place of
$\mathbb R$. The version over other nontrivially normed fields and with three normed spaces,
also in infinite dimensions, is derived here. -/
def bilinearMap (b : E →L[K] F →L[K] G) (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0) :
    C(ℙ K E × ℙ K F, ℙ K G) where
  toFun := imageLine b.toLinearMap₁₂ hb
  continuous_toFun := by
    apply (isOpenQuotientMap_mk'.prodMap isOpenQuotientMap_mk').continuous_comp_iff.mp
    let r (p : {x : E // x ≠ 0} × {y : F // y ≠ 0}) := (p.1.val, p.2.val)
    have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have h := continuous_mk (K := K) (b.continuous₂.comp hr)
      (fun p => hb _ p.1.property _ p.2.property)
    exact h.congr fun p => (imageLine_mk b.toLinearMap₁₂ hb _ p.1.property _ p.2.property).symm

@[simp] theorem bilinearMap_mk (b : E →L[K] F →L[K] G)
    (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0) (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0) :
    bilinearMap b hb (mk K x hx, mk K y hy) = mk K (b x y) (hb x hx y hy) :=
  imageLine_mk b.toLinearMap₁₂ hb x hx y hy

variable [CompleteSpace K] [FiniteDimensional K E] [FiniteDimensional K F]

private lemma isHomeomorph_map_equiv (e : E ≃ₗ[K] F) :
    IsHomeomorph (map e.toLinearMap e.injective) :=
  let h : ℙ K E ≃ₜ ℙ K F :=
    { toFun := map e.toLinearMap e.injective
      invFun := map e.symm.toLinearMap e.symm.injective
      left_inv := fun p => by induction p using ind with | h x hx => simp [map_mk]
      right_inv := fun p => by induction p using ind with | h y hy => simp [map_mk]
      continuous_toFun := continuous_map _ e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := continuous_map _ e.symm.toLinearMap.continuous_of_finiteDimensional }
  h.isHomeomorph

/-- **The two slices of projective division multiplication are homeomorphisms.**
For a finite-dimensional normed space $V$ over a complete nontrivially normed field $K$, let
$b:V\times V\to V$ be bilinear and nonzero on pairs of nonzero vectors. Holding either line
fixed in $([x],[y])\mapsto[b(x,y)]$ gives a homeomorphism of the projective space of $V$.
No unit, symmetry or associativity of $b$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for a real division algebra, and the paragraph
following it, which applies the same argument with $\mathbb C$ in place of $\mathbb R$. The
extension to other complete nontrivially normed fields is derived here. -/
theorem isHomeomorph_bilinearMap_slices (b : E →ₗ[K] E →ₗ[K] E)
    (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0) (p : ℙ K E) :
    IsHomeomorph (fun q => bilinearMap b.toContinuousBilinearMap hb (p, q)) ∧
      IsHomeomorph (fun q => bilinearMap b.toContinuousBilinearMap hb (q, p)) := by
  induction p using ind with | h x hx =>
  have hl := injective_slice b hb hx
  have hr := injective_slice b.flip (fun u hu v hv => hb v hv u hu) hx
  constructor
  · convert isHomeomorph_map_equiv ((b x).linearEquivOfInjective hl rfl) using 1
    ext q; induction q using ind with | h y hy =>
      exact bilinearMap_mk b.toContinuousBilinearMap hb x hx y hy
  · convert isHomeomorph_map_equiv ((b.flip x).linearEquivOfInjective hr rfl) using 1
    ext q; induction q using ind with | h y hy =>
      exact bilinearMap_mk b.toContinuousBilinearMap hb y hy x hx

end Topology

variable {K E F : Type*}

/-- **Nonsingular bilinear multiplication over an algebraically closed field.**
Let $K$ be algebraically closed, $E$ a nonzero $K$-vector space, and $F$ a nonzero
finite-dimensional $K$-vector space. If there is a bilinear map $b:E\times F\to F$ such
that $b(x,y)\ne0$ whenever $x,y\ne0$, then $E$ has dimension one. In particular a nonzero
finite-dimensional complex division algebra has dimension one, without assuming associativity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, paragraph following Theorem 3.21, p. 223, for finite-dimensional complex
division algebras. The two-space statement over an algebraically closed field is derived here. -/
theorem _root_.LinearMap.finrank_eq_one_of_nonsingular [Field K] [IsAlgClosed K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [Nontrivial E] [Nontrivial F]
    (b : E →ₗ[K] F →ₗ[K] F) (hb : ∀ x ≠ 0, ∀ y ≠ 0, b x y ≠ 0) : finrank K E = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  apply (finrank_eq_one_iff_of_ne_zero' x hx).mpr
  intro z
  let e := (b x).linearEquivOfInjective (injective_slice b hb hx) rfl
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp (b z))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, injective_slice b.flip (fun u hu t ht => hb t ht u hu) hv.2 ?_⟩
  have h := congrArg e hv.apply_eq_smul
  change e (e.symm (b z v)) = e (μ • v) at h
  simpa [e, map_smul] using h.symm

end Projectivization
