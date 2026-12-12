/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.Perm.Sign

public section

open scoped TensorProduct

namespace WantedExt.Probability.SignedSpin

abbrev Unitary (q : ℕ) := Matrix.unitaryGroup (Fin q) ℂ

abbrev Diagram (q : ℕ) := {D : YoungDiagram // D.colLen 0 ≤ q}

abbrev SpinType (q : ℕ) := Diagram q × Diagram q

abbrev PolynomialTensor (q : ℕ) (D : Diagram q) :=
  ⨂[ℂ] (_ : ↥D.val.cells), (Fin q → ℂ)

abbrev SignedTensor (q : ℕ) (I : Type) :=
  ⨂[ℂ] (_ : I), ((Fin q → ℂ) × (Fin q → ℂ))

noncomputable def columnAlternatingTensor (q : ℕ) (D : Diagram q) : PolynomialTensor q D :=
  ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm ↥D.val.cells => ∀ c, (σ c).val.2 = c.val.2),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ (fun c => fun a : Fin q =>
        if a.val = (σ.symm c).val.1 then 1 else 0)

abbrev TypeTensor (q : ℕ)
    (ρ : ∀ D : Diagram q, Representation ℂ (Unitary q) (PolynomialTensor q D))
    (V : ∀ D : Diagram q, Subrepresentation (ρ D)) (D : SpinType q) :=
  (V D.1).toSubmodule ⊗[ℂ] (V D.2).toSubmodule

noncomputable def typeRepresentation (q : ℕ)
    (ρ : ∀ D : Diagram q, Representation ℂ (Unitary q) (PolynomialTensor q D))
    (V : ∀ D : Diagram q, Subrepresentation (ρ D)) (D : SpinType q) :
    Representation ℂ (Unitary q × Unitary q) (TypeTensor q ρ V D) :=
  Representation.tprod
    ((V D.1).toRepresentation.comp (MonoidHom.fst (Unitary q) (Unitary q)))
    ((V D.2).toRepresentation.comp (MonoidHom.snd (Unitary q) (Unitary q)))

def typeSize (q : ℕ) (D : SpinType q) : ℕ :=
  D.1.val.cells.card + D.2.val.cells.card

noncomputable def typeDimension (q : ℕ)
    (ρ : ∀ D : Diagram q, Representation ℂ (Unitary q) (PolynomialTensor q D))
    (V : ∀ D : Diagram q, Subrepresentation (ρ D)) (D : SpinType q) : ℕ :=
  Module.finrank ℂ (TypeTensor q ρ V D)

noncomputable def typeEntropy (q : ℕ) (D : SpinType q) : ℝ :=
  (typeSize q D : ℝ) * Real.log (typeSize q D : ℝ) -
    ((D.1.val.rowLens ++ D.2.val.rowLens).map
      (fun a => (a : ℝ) * Real.log (a : ℝ))).sum

abbrev Column (R C : Type) (W : Finset (R × C)) (j : C) :=
  {w : ↥W // w.val.2 = j}

abbrev Row (R C : Type) (W : Finset (R × C)) (i : R) :=
  {w : ↥W // w.val.1 = i}

noncomputable def isotypicSpan (q : ℕ)
    (ρ : ∀ D : Diagram q, Representation ℂ (Unitary q) (PolynomialTensor q D))
    (V : ∀ D : Diagram q, Subrepresentation (ρ D))
    (I : Type) (σ : Representation ℂ (Unitary q × Unitary q) (SignedTensor q I))
    (D : SpinType q) : Submodule ℂ (SignedTensor q I) :=
  ⨆ f : Representation.IntertwiningMap (typeRepresentation q ρ V D) σ,
    LinearMap.range f.toLinearMap

structure SignedSpinData (q : ℕ) (R C : Type) [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (W : Finset (R × C)) where
  polynomialAction : ∀ D : Diagram q,
    Representation ℂ (Unitary q) (PolynomialTensor q D)
  polynomialCarrier : ∀ D : Diagram q, Subrepresentation (polynomialAction D)
  signedAction : ∀ (I : Type) [Fintype I],
    Representation ℂ (Unitary q × Unitary q) (SignedTensor q I)
  tensorInner : ∀ (I : Type) [Fintype I], InnerProductSpace.Core ℂ (SignedTensor q I)
  typeProjection : ∀ (I : Type) [Fintype I], SpinType q →
    SignedTensor q I →ₗ[ℂ] SignedTensor q I
  columnRegrouping : SignedTensor q ↥W ≃ₗ[ℂ]
    ⨂[ℂ] (j : C), SignedTensor q (Column R C W j)
  rowRegrouping : SignedTensor q ↥W ≃ₗ[ℂ]
    ⨂[ℂ] (i : R), SignedTensor q (Row R C W i)
  columnProjection : SignedTensor q ↥W →ₗ[ℂ] SignedTensor q ↥W
  rowProjection : SignedTensor q ↥W →ₗ[ℂ] SignedTensor q ↥W
  columnEntropy : ℝ
  rowEntropy : ℝ
  columnDimension : ℕ
  rowDimension : ℕ

/-- Signed spin types and fiber projections for an integer `q ≥ 1`, finite row and column
sets `R` and `C`, and an occupied board `W ⊆ R × C`. A signed type `D = (D_e, D_o)` is a
pair of Young diagrams, each satisfying `colLen 0 ≤ q`. For either diagram, color each cell
`c` by the standard basis vector `e_{row(c)}` of `ℂ^q`, using its zero-based row index.
The column-alternating tensor is
`∑ σ, sign(σ) • ⊗ c, e_{row(σ⁻¹ c)}`, summed over permutations preserving each column.
A single `U ∈ U(q)` acts on polynomial tensors by `⊗ c, x_c ↦ ⊗ c, U x_c`, with the same
unitary in every cell. The polynomial carrier is the span of the orbit of the
column-alternating tensor under this action. The type representation is the external tensor
product of the even and odd polynomial carriers: the first unitary factor acts on the even
carrier and the second on the odd carrier.

On every finite index set `I`, including `W` and each column or row fiber, the signed action
of `U(q) × U(q)` on `(ℂ^q ⊕ ℂ^q)^{⊗ I}` sends
`⊗ w, (x_{w,e}, x_{w,o}) ↦ ⊗ w, (U₁ x_{w,e}, U₂ x_{w,o})` for `(U₁, U₂) ∈ U(q) × U(q)`;
the same block action is used in every cell. The binary direct sum is modeled by the product
of the two complex vector spaces. Its tensor Hermitian inner product on pure tensors is
`⟨⊗ w, x_w, ⊗ w, y_w⟩ = ∏ w, (∑ a, conj(x_{w,e,a}) * y_{w,e,a} +
∑ a, conj(x_{w,o,a}) * y_{w,o,a})`, where `a ∈ Fin q` and the empty product equals `1`.

The type size `s_D` is the total number of cells of the two diagrams, its dimension `dim_D`
is the complex dimension of their external tensor product carrier, and its entropy is
`E_D = s_D log s_D - ∑ a log a` over the row lengths of both diagrams, with `0 log 0 = 0`.
For every finite `I`, `P_D` is the orthogonal projection onto the span of the images of
intertwiners from the type representation into the signed action on `I`: its range is this
span, and `x - P_D x` is orthogonal to every vector in the span.

For column labels `H : C → SpinType q` and row labels `K : R → SpinType q`, the column
regrouping sends `⊗ w ∈ W, x_w` to `⊗ j ∈ C, (⊗ w ∈ W, w.column = j, x_w)`, and the row
regrouping sends it to `⊗ i ∈ R, (⊗ w ∈ W, w.row = i, x_w)`; thus each fiber receives the
restriction of the original pure tensor. If these linear equivalences are `G_C` and `G_R`,
then `P_H = G_C⁻¹ ∘ (⊗ j, P_{H_j}) ∘ G_C` and
`P_K = G_R⁻¹ ∘ (⊗ i, P_{K_i}) ∘ G_R`. The fiber entropies and dimensions are
`E_H = ∑ j, E_{H_j}`, `E_K = ∑ i, E_{K_i}`, `dim_H = ∏ j, dim_{H_j}`, and
`dim_K = ∏ i, dim_{K_i}`. These formulas include empty index sets.

Sources: [polynomial carriers](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L216-L266),
[signed types and projections](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L280-L400),
[fiber projections](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L422-L497),
and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md). -/
def_wanted signedSpinTypesAndFiberProjections (q : ℕ) (hq : 1 ≤ q)
    (R C : Type) [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (W : Finset (R × C)) (H : C → SpinType q) (K : R → SpinType q) :
    {d : SignedSpinData q R C W //
      (∀ (D : Diagram q) (U : Unitary q) (x : ↥D.val.cells → (Fin q → ℂ)),
        d.polynomialAction D U (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun c => Matrix.UnitaryGroup.toLin' U (x c))) ∧
      (∀ D : Diagram q, (d.polynomialCarrier D).toSubmodule =
        Submodule.span ℂ (Set.range (fun U : Unitary q =>
          d.polynomialAction D U (columnAlternatingTensor q D)))) ∧
      (∀ (I : Type) [Fintype I] (U : Unitary q × Unitary q)
          (x : I → ((Fin q → ℂ) × (Fin q → ℂ))),
        d.signedAction I U (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun w =>
            (Matrix.UnitaryGroup.toLin' U.1 (x w).1,
              Matrix.UnitaryGroup.toLin' U.2 (x w).2))) ∧
      (∀ (I : Type) [Fintype I] (x y : I → ((Fin q → ℂ) × (Fin q → ℂ))),
        (d.tensorInner I).inner (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) =
          ∏ w, ((∑ a : Fin q, star ((x w).1 a) * (y w).1 a) +
            ∑ a : Fin q, star ((x w).2 a) * (y w).2 a)) ∧
      (∀ (I : Type) [Fintype I] (D : SpinType q),
        LinearMap.range (d.typeProjection I D) =
          isotypicSpan q d.polynomialAction d.polynomialCarrier I (d.signedAction I) D ∧
        ∀ (x : SignedTensor q I)
          (y : isotypicSpan q d.polynomialAction d.polynomialCarrier I (d.signedAction I) D),
          (d.tensorInner I).inner (x - d.typeProjection I D x) y.val = 0) ∧
      (∀ x : ↥W → ((Fin q → ℂ) × (Fin q → ℂ)),
        d.columnRegrouping (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun j =>
            PiTensorProduct.tprod ℂ (fun w : Column R C W j => x w.val))) ∧
      (∀ x : ↥W → ((Fin q → ℂ) × (Fin q → ℂ)),
        d.rowRegrouping (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun i =>
            PiTensorProduct.tprod ℂ (fun w : Row R C W i => x w.val))) ∧
      d.columnProjection = d.columnRegrouping.symm.toLinearMap ∘ₗ
        PiTensorProduct.map (fun j => d.typeProjection (Column R C W j) (H j)) ∘ₗ
          d.columnRegrouping.toLinearMap ∧
      d.rowProjection = d.rowRegrouping.symm.toLinearMap ∘ₗ
        PiTensorProduct.map (fun i => d.typeProjection (Row R C W i) (K i)) ∘ₗ
          d.rowRegrouping.toLinearMap ∧
      d.columnEntropy = ∑ j, typeEntropy q (H j) ∧
      d.rowEntropy = ∑ i, typeEntropy q (K i) ∧
      d.columnDimension = ∏ j, typeDimension q d.polynomialAction d.polynomialCarrier (H j) ∧
      d.rowDimension = ∏ i, typeDimension q d.polynomialAction d.polynomialCarrier (K i)}

end WantedExt.Probability.SignedSpin
