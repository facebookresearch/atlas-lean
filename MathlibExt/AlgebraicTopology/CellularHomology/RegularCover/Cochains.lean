/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GroupRing.LiftedCellTables
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cochain comparison for a complex of lifted free cell modules

The group-ring side is the native linear Yoneda cochain complex of the chain complex. A
chosen lift of each base cell gives a basis in that degree; these bases need not make the
boundary diagonal or triangular. On the other side each differential is the transpose on
finitely supported tables, characterized by evaluation on the actual boundary of a lift.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u
namespace CoverCochains

variable {G : Type u} [Group G]
abbrev Coeff (G : Type u) [Group G] := ModuleCat.of (A G) (A G)
abbrev DeckComplex (G : Type u) [Group G] := ChainComplex (ModuleCat.{u} (A G)) ℕ

variable (K : DeckComplex G) {I : ℕ → Type u} [∀ n, Finite (I n)]
variable (b : ∀ n, K.X n ≃ₗ[A G] Chains G (I n))

abbrev equivariant := K.linearYonedaObj ℤ (Coeff G)

@[expose] def coordD (n : ℕ) : Chains G (I (n+1)) →ₗ[A G] Chains G (I n) :=
  ((b n).toLinearMap.comp (K.d (n+1) n).hom).comp (b (n+1)).symm.toLinearMap

private def atCell (n : ℕ) : (equivariant K).X n ≃ₗ[ℤ] FiniteCochains G (I n) :=
  (ModuleCat.homAddEquiv.trans ((LinearEquiv.congrLeft (A G) ℤ (b n)).toAddEquiv.trans
    finiteTable)).toIntLinearEquiv

private lemma cell_read (n : ℕ) (F : (equivariant K).X n) : atCell K b n F =
    finiteTable (F.hom.comp (b n).symm.toLinearMap) := rfl

private lemma comm (n : ℕ) (F : (equivariant K).X n) :
    transpose (coordD K b n) (atCell K b n F) = atCell K b (n+1) ((equivariant K).d n (n+1) F) := by
  rw [cell_read, transpose_table, cell_read]; congr 1
  apply LinearMap.ext; intro z; change F.hom ((b n).symm ((b n) _)) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- **Finite cellular cochains of the lifted basis.** In degree $n$ take finitely supported
integer functions on all pairs consisting of a chosen base cell and a deck translate. For
a chain complex free over $\mathbb Z[G]$ on finitely many labels in each degree, transposing
its boundary on these tables defines a cochain complex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for the lifted cellular
complex of a finite CW base. The degreewise finite free version is derived here. -/
abbrev finiteComplex := CochainComplex.of (fun n => ModuleCat.of ℤ (FiniteCochains G (I n)))
  (fun n => ModuleCat.ofHom (transpose (coordD K b n))) (fun n => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    obtain ⟨F,rfl⟩ := (atCell K b n).surjective x
    change transpose _ (transpose _ (atCell K b n F)) = 0
    rw [comm, comm, ← ModuleCat.comp_apply, d_comp_d]; exact map_zero _)

lemma finite_d (n : ℕ) : (finiteComplex K b).d n (n+1) =
    ModuleCat.ofHom (transpose (coordD K b n)) :=
  CochainComplex.of_d (fun j => ModuleCat.of ℤ (FiniteCochains G (I j)))
    (fun j => ModuleCat.ofHom (transpose (coordD K b j))) n

/-- **Regular coefficient cochains are isomorphic to finite cochains on the lift.** For a
chain complex of left $\mathbb Z[G]$-modules free on finitely many chosen cell lifts in each
degree, the cochain complex obtained by applying $\mathrm{Hom}_{\mathbb Z[G]}(-,\mathbb Z[G])$
is isomorphic over the integers to the finite integral cochains on all translated cells.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for the cellular
cochain comparison on the universal cover. The version for any complex of degreewise finite
free group-ring modules is derived here. -/
def comparison : equivariant K ≅ finiteComplex K b := Hom.isoOfComponents
  (fun n => (atCell K b n).toModuleIso) (by
    intro i j h; obtain rfl : j = i + 1 := h.symm
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rw [finite_d]; exact comm K b i x)

lemma comparison_table (n : ℕ) (F : (equivariant K).X n) : (comparison K b).hom.f n F =
    finiteTable (F.hom.comp (b n).symm.toLinearMap) := by rfl

lemma comparison_read (n : ℕ) (F : (equivariant K).X n) (i : I n) (g : G) :
    (comparison K b).hom.f n F (i,g) = (F.hom ((b n).symm (lifted i g))).coeff 1 := by
  change finiteTable (F.hom.comp (b n).symm.toLinearMap) (i,g) = _
  rw [← extract_lifted, extract_apply]; rfl

lemma coboundary_read (n : ℕ) (w : FiniteCochains G (I n)) (i : I (n + 1)) (g : G) :
    (finiteComplex K b).d n (n+1) w (i,g) = evaluate w (b n
      (K.d (n+1) n ((b (n+1)).symm (lifted i g)))) := by
  rw [finite_d]; exact transpose_lifted ..

/-- **Cohomology of the group-ring dual and finite lifted cochains.** For a chain complex
of left $\mathbb Z[G]$-modules with degreewise finite free cell bases, the preceding
identity-coefficient map induces an isomorphism of integral cohomology groups in every degree
between regular-coefficient cochains and the finite lifted-cell complex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5, printed pp. 334–335, for group-ring and
compactly supported cohomology computed cellularly. The version for any complex of degreewise
finite free group-ring modules is derived here. -/
def cohomologyIso (n : ℕ) : (equivariant K).homology n ≅ (finiteComplex K b).homology n :=
  homologyMapIso (comparison K b) n

lemma cohomologyIso_class (n : ℕ) (z : (equivariant K).cycles n) :
    (cohomologyIso K b n).hom ((equivariant K).homologyπ n z) =
      (finiteComplex K b).homologyπ n (cyclesMap (comparison K b).hom n z) := by
  change (homologyMap (comparison K b).hom n).hom ((equivariant K).homologyπ n z) = _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, homologyπ_naturality]

end CoverCochains
