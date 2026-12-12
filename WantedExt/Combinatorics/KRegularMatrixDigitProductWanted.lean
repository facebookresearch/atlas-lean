/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Vector.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import MathlibExt.Combinatorics.Words.RegularSequenceRepresentation

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open Matrix

theorem matrixPredPrimrec {S : Type*} [Primcodable S] (k : ℕ) :
    PrimrecPred (fun p : ℕ × List S => p.2.length = k * p.1 * p.1) :=
  (@Primrec.eq ℕ _).comp
    (Primrec.list_length.comp Primrec.snd)
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const k) Primrec.fst)
      Primrec.fst)

instance matrixSubtypePrimcodable {S : Type*} [Primcodable S] {k : ℕ} :
    Primcodable { p : ℕ × List S // p.2.length = k * p.1 * p.1 } :=
  Primcodable.subtype (matrixPredPrimrec (S := S) k)

def matrixFiberEquiv {S : Type*} {k : ℕ} (d : ℕ) :
    (Fin k → Matrix (Fin d) (Fin d) S) ≃ (Fin (k * d * d) → S) :=
  ((Equiv.curry (Fin k) (Fin d) (Fin d → S)).symm.trans
    (((Equiv.curry (Fin k × Fin d) (Fin d) S).symm.trans
      ((Equiv.arrowCongr
        (Equiv.prodCongr (finProdFinEquiv (m := k) (n := d)) (Equiv.refl (Fin d)))
        (Equiv.refl S)).trans
        (Equiv.arrowCongr (finProdFinEquiv (m := k * d) (n := d)) (Equiv.refl S))))))

def matrixSigmaEquiv1 {S : Type*} {k : ℕ} :
    (Σ d : ℕ, Fin k → Matrix (Fin d) (Fin d) S) ≃ Σ d : ℕ, (Fin (k * d * d) → S) :=
  Equiv.sigmaCongrRight (fun d => matrixFiberEquiv (d := d))

def matrixSigmaEquiv2 {S : Type*} {k : ℕ} :
    (Σ d : ℕ, (Fin (k * d * d) → S)) ≃ Σ d : ℕ, List.Vector S (k * d * d) :=
  Equiv.sigmaCongrRight (fun d => (Equiv.vectorEquivFin S (k * d * d)).symm)

def matrixToFun {S : Type*} (k : ℕ) :
    (Σ d : ℕ, List.Vector S (k * d * d)) → { p : ℕ × List S // p.2.length = k * p.1 * p.1 } :=
  fun ⟨d, ⟨L, h⟩⟩ => ⟨⟨d, L⟩, h⟩

def matrixInvFun {S : Type*} (k : ℕ) :
    { p : ℕ × List S // p.2.length = k * p.1 * p.1 } → (Σ d : ℕ, List.Vector S (k * d * d)) :=
  fun ⟨⟨d, L⟩, h⟩ => ⟨d, ⟨L, h⟩⟩

theorem matrixLeft {S : Type*} (k : ℕ) :
    Function.LeftInverse (matrixInvFun (S := S) k) (matrixToFun (S := S) k) :=
  fun _ => rfl

theorem matrixRight {S : Type*} (k : ℕ) :
    Function.RightInverse (matrixInvFun (S := S) k) (matrixToFun (S := S) k) :=
  fun _ => rfl

def matrixSigmaSubtypeEquiv {S : Type*} (k : ℕ) :
    (Σ d : ℕ, List.Vector S (k * d * d)) ≃ { p : ℕ × List S // p.2.length = k * p.1 * p.1 } where
  toFun := matrixToFun k
  invFun := matrixInvFun k
  left_inv := matrixLeft k
  right_inv := matrixRight k

def matrixFinalEquiv {S : Type*} {k : ℕ} :
    (Σ d : ℕ, Fin k → Matrix (Fin d) (Fin d) S) ≃ { p : ℕ × List S // p.2.length = k * p.1 *
      p.1 } :=
  (matrixSigmaEquiv1.trans (matrixSigmaEquiv2.trans (matrixSigmaSubtypeEquiv k)))

instance matrixSigmaPrimcodable {S : Type*} [Primcodable S] {k : ℕ} :
    Primcodable (Σ d : ℕ, Fin k → Matrix (Fin d) (Fin d) S) :=
  Primcodable.ofEquiv _ (matrixFinalEquiv (S := S) (k := k))

def scalarFiberEquiv {S : Type*} {k : ℕ} (r : ℕ) :
    ((Fin r → S) × (Fin r → S) × (Fin k → Matrix (Fin r) (Fin r) S)) ≃
      (Fin ((r + r) + k * r * r) → S) :=
  ((Equiv.prodAssoc (Fin r → S) (Fin r → S) (Fin k → Matrix (Fin r) (Fin r) S)).symm.trans
    ((Equiv.prodCongr (Fin.appendEquiv r r) (matrixFiberEquiv (d := r))).trans
      (Fin.appendEquiv (r + r) (k * r * r))))

theorem scalarPredPrimrec {S : Type*} [Primcodable S] (k : ℕ) :
    PrimrecPred (fun p : ℕ × List S => p.2.length = (p.1 + p.1) + k * p.1 * p.1) :=
  (@Primrec.eq ℕ _).comp
    (Primrec.list_length.comp Primrec.snd)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp Primrec.fst Primrec.fst)
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const k) Primrec.fst)
        Primrec.fst))

instance scalarSubtypePrimcodable {S : Type*} [Primcodable S] {k : ℕ} :
    Primcodable { p : ℕ × List S // p.2.length = (p.1 + p.1) + k * p.1 * p.1 } :=
  Primcodable.subtype (scalarPredPrimrec (S := S) k)

def scalarSigmaEquiv1 {S : Type*} {k : ℕ} :
    (Σ r : ℕ, (Fin r → S) × (Fin r → S) × (Fin k → Matrix (Fin r) (Fin r) S)) ≃
      Σ r : ℕ, (Fin ((r + r) + k * r * r) → S) :=
  Equiv.sigmaCongrRight (fun r => scalarFiberEquiv (r := r))

def scalarSigmaEquiv2 {S : Type*} {k : ℕ} :
    (Σ r : ℕ, (Fin ((r + r) + k * r * r) → S)) ≃ Σ r : ℕ, List.Vector S ((r + r) + k * r * r) :=
  Equiv.sigmaCongrRight (fun r => (Equiv.vectorEquivFin S ((r + r) + k * r * r)).symm)

def scalarToFun {S : Type*} (k : ℕ) :
    (Σ r : ℕ, List.Vector S ((r + r) + k * r * r)) →
      { p : ℕ × List S // p.2.length = (p.1 + p.1) + k * p.1 * p.1 } :=
  fun ⟨r, ⟨L, h⟩⟩ => ⟨⟨r, L⟩, h⟩

def scalarInvFun {S : Type*} (k : ℕ) :
    { p : ℕ × List S // p.2.length = (p.1 + p.1) + k * p.1 * p.1 } →
      (Σ r : ℕ, List.Vector S ((r + r) + k * r * r)) :=
  fun ⟨⟨r, L⟩, h⟩ => ⟨r, ⟨L, h⟩⟩

theorem scalarLeft {S : Type*} (k : ℕ) :
    Function.LeftInverse (scalarInvFun (S := S) k) (scalarToFun (S := S) k) :=
  fun _ => rfl

theorem scalarRight {S : Type*} (k : ℕ) :
    Function.RightInverse (scalarInvFun (S := S) k) (scalarToFun (S := S) k) :=
  fun _ => rfl

def scalarSigmaSubtypeEquiv {S : Type*} (k : ℕ) :
    (Σ r : ℕ, List.Vector S ((r + r) + k * r * r)) ≃
      { p : ℕ × List S // p.2.length = (p.1 + p.1) + k * p.1 * p.1 } where
  toFun := scalarToFun k
  invFun := scalarInvFun k
  left_inv := scalarLeft k
  right_inv := scalarRight k

def scalarFinalEquiv {S : Type*} {k : ℕ} :
    (Σ r : ℕ, (Fin r → S) × (Fin r → S) × (Fin k → Matrix (Fin r) (Fin r) S)) ≃
      { p : ℕ × List S // p.2.length = (p.1 + p.1) + k * p.1 * p.1 } :=
  (scalarSigmaEquiv1.trans (scalarSigmaEquiv2.trans (scalarSigmaSubtypeEquiv k)))

instance scalarSigmaPrimcodable {S : Type*} [Primcodable S] {k : ℕ} :
    Primcodable (Σ r : ℕ, (Fin r → S) × (Fin r → S) × (Fin k → Matrix (Fin r) (Fin r) S)) :=
  Primcodable.ofEquiv _ (scalarFinalEquiv (S := S) (k := k))

/-- **Testing matrix digit products entry by entry.** Let $S$ be a ring with finitely encodable
elements (`Primcodable S`), let $P$ be a property of scalar sequences over $S$, and fix
$k \ge 2$. For digit matrices $F_0, \dots, F_{k-1}$ over $S$, all square of the same size,
write $F(n)$ for their digit-matrix product `kDigitMatrixProd` along the standard base-$k$
expansion of $n$, so $F(0)$ is the identity matrix. If one multi-stack machine decides $P$ of
the sequence represented by every finite linear representation -- on a rank $r$, a row $v$,
digit matrices $M_0, \dots, M_{k-1}$ and a column $w$ it halts with $P$ of
$n \mapsto v M(n) w$ -- then one multi-stack machine decides whether $P$ holds for all
fixed-entry sequences $n \mapsto F(n)_{ij}$ over every dimension $d$, and one multi-stack
machine decides whether $P$ holds for at least one of them. The scalar inputs range over linear
representations, so no finite generation of any kernel span is assumed.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*,
*Theoretical Computer Science* 907 (2022), 34-44,
<https://doi.org/10.1016/j.tcs.2022.01.018>, Lemma 3.4 with its proof; §1 ($k$-kernel
containment) and §1.4 (linear representations). -/
theorem_wanted tm2Decidable_kDigitMatrixProd_entries {S : Type*} [Ring S] [Primcodable S]
    (P : (ℕ → S) → Prop) (k : ℕ) (hk : 2 ≤ k)
    (hscalar : Cslib.Decidability.TM2Decidable
      (fun R : Σ r : ℕ, (Fin r → S) × (Fin r → S) × (Fin k → Matrix (Fin r) (Fin r) S) =>
        P (fun n => R.2.1 ⬝ᵥ (kDigitMatrixProd k R.2.2.2 n *ᵥ R.2.2.1)))) :
    Cslib.Decidability.TM2Decidable
      (fun F : Σ d : ℕ, (Fin k → Matrix (Fin d) (Fin d) S) =>
        ∀ i j, P (fun n => kDigitMatrixProd k F.2 n i j)) ∧
      Cslib.Decidability.TM2Decidable
        (fun F : Σ d : ℕ, (Fin k → Matrix (Fin d) (Fin d) S) =>
          ∃ i j, P (fun n => kDigitMatrixProd k F.2 n i j))

end MetaMathlibExt
