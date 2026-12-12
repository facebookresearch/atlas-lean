/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.Ranks
public import MathlibExt.GroupTheory.FreeBasisCayleyTree
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# The oriented edge coboundary on the Cayley tree
-/

@[expose] public noncomputable section
open scoped MonoidAlgebra
open groupCohomology
namespace FreeRegularCohomology.Cayley
variable {S : Type}
abbrev tree (S : Type) := SimpleGraph.mulCayley (Set.range (FreeGroup.of : S → FreeGroup S))
abbrev Edge (S : Type) := Σ _ : S, FreeGroup S
abbrev tail (e : Edge S) := e.2
abbrev head (e : Edge S) := e.2 * FreeGroup.of e.1
lemma isTree : (tree S).IsTree := (FreeGroupBasis.ofFreeGroup S).isTree_mulCayley
lemma underlying (x y : FreeGroup S) : (tree S).Adj x y ↔ ∃ e : Edge S,
    (x = tail e ∧ y = head e) ∨ (y = tail e ∧ x = head e) := by
  rw [SimpleGraph.mulCayley_adj']; constructor
  · rintro ⟨_, _, ⟨s, rfl⟩, h | h⟩
    · exact ⟨⟨s, x⟩, Or.inl ⟨rfl, h.symm⟩⟩
    · exact ⟨⟨s, y⟩, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨⟨s, g⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨fun h => FreeGroup.of_ne_one s ?_, _, ⟨s, rfl⟩, Or.inl rfl⟩
      exact (mul_left_cancel ((mul_one _).trans h)).symm
    · refine ⟨fun h => FreeGroup.of_ne_one s ?_, _, ⟨s, rfl⟩, Or.inr rfl⟩
      exact (mul_left_cancel ((mul_one _).trans h.symm)).symm

variable [Finite S]
private def pack : (∀ _ : S, FreeGroup S →₀ ℤ) ≃+ (Edge S →₀ ℤ) := by
  letI := Fintype.ofFinite S; exact Finsupp.sigmaFinsuppAddEquivPiFinsupp.symm
private lemma pack_read (v : S → FreeGroup S →₀ ℤ) (e : Edge S) : pack v e = v e.1 e.2 := by
  let _ := Fintype.ofFinite S
  exact congrFun (congrArg DFunLike.coe (congrFun
    (Finsupp.sigmaFinsuppAddEquivPiFinsupp.apply_symm_apply v) e.1)) e.2

private def vertices : ℤ[FreeGroup S] ≃+ (FreeGroup S →₀ ℤ) :=
  MonoidAlgebra.coeffAddEquiv.trans (Finsupp.domCongr (Equiv.inv _))
omit [Finite S] in
private lemma vertex_read (v : ℤ[FreeGroup S]) (g : FreeGroup S) : vertices v g = v.coeff g⁻¹ := rfl
private def edges : (S → ℤ[FreeGroup S]) ≃+ (Edge S →₀ ℤ) :=
  (AddEquiv.piCongrRight fun _ => vertices).trans pack
private lemma edge_read (v : S → ℤ[FreeGroup S]) (e : Edge S) : edges v e = (v e.1).coeff e.2⁻¹ :=
  pack_read _ e

/-- **Compactly supported Cayley coboundaries are terminal minus initial values.**
Orient the edges of the free Cayley tree from $g$ to $gs$ for each generator $s$. When the
alphabet is finite the terminal-minus-initial difference of a finitely supported vertex
function is again finitely supported on all oriented edges together.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for compact supports on the universal covering tree. The
formula uses the right Cayley graph and the stated orientation. -/
@[no_expose] def gradient : (FreeGroup S →₀ ℤ) →+ (Edge S →₀ ℤ) := pack.toAddMonoidHom.comp
  (AddMonoidHom.pi fun s =>
    (Finsupp.domCongr (Equiv.mulRight (FreeGroup.of s)).symm).toAddMonoidHom - AddMonoidHom.id _)
lemma gradient_read (v : FreeGroup S →₀ ℤ) (e : Edge S) :
    gradient v e = v (head e) - v (tail e) := by
  unfold gradient; rw [AddMonoidHom.comp_apply]; exact pack_read _ e

private lemma square (v : ℤ[FreeGroup S]) : edges (principal (Rep.leftRegular ℤ (FreeGroup S)) v)
    = gradient (vertices v) := by
  ext e; rw [edge_read, gradient_read, vertex_read, vertex_read]
  change (((Representation.leftRegular ℤ (FreeGroup S) (FreeGroup.of e.1)) v).coeff e.2⁻¹
    - v.coeff e.2⁻¹) = _
  rw [Representation.coeff_ofMulAction]; simp [head, tail]

abbrev compactH1 (S : Type) [Finite S] := (Edge S →₀ ℤ) ⧸ (gradient (S := S)).range
private lemma boundaries :
    (principal (Rep.leftRegular ℤ (FreeGroup S))).range.map edges.toAddMonoidHom =
      gradient.range := by
  ext v; constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨vertices x, (square x).symm⟩
  · rintro ⟨x, rfl⟩; obtain ⟨x, rfl⟩ := vertices.surjective x; exact ⟨_, ⟨x, rfl⟩, square x⟩

/-- **Finite edge cohomology on the free Cayley tree computes regular first cohomology.**
The quotient of finite integral edge functions by coboundaries of finite vertex functions
is the first cohomology of the free group with left regular coefficients. This is not the
quotient by gradients of unrestricted vertex functions, which would kill all edge classes.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, using the compact-support comparison of Proposition 3H.5,
printed pp. 334–335, as context. Here the identification is proved directly on the rose. -/
@[no_expose] def compactIso : H1 (Rep.leftRegular ℤ (FreeGroup S)) ≃+ compactH1 S :=
  (classIso (Rep.leftRegular ℤ (FreeGroup S))).symm.trans
  (QuotientAddGroup.congr _ _ edges boundaries)

lemma compact_read (z : cocycles₁ (Rep.leftRegular ℤ (FreeGroup S))) (v : Edge S →₀ ℤ)
    (h : ∀ e, v e = (z (FreeGroup.of e.1)).coeff e.2⁻¹) :
    compactIso (H1π _ z) = QuotientAddGroup.mk v := by
  have e : edges (values _ z) = v := Finsupp.ext fun w =>
    (edge_read _ w).trans (by rw [values_apply]; exact (h w).symm)
  rw [← e, ← class_read]; unfold compactIso
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]; rfl

end FreeRegularCohomology.Cayley
