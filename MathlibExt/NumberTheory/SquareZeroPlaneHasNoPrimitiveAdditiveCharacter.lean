/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-! # A finite local ring without a primitive additive character -/

namespace MetaMathlibExt
open TrivSqZeroExt

/-- **The square-zero plane has no primitive additive character.**
Write $R=\mathbb F_p[u,v]/(u,v)^2$ in coordinates as the square-zero extension by
$\mathbb F_p^2$. For every circle-valued additive character there is a nonzero radical
vector whose products with the entire ring are in the kernel.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Remark 4.6, pp. 12–13. -/
public theorem square_zero_plane_has_no_primitive_additive_character (p : ℕ) [hp : Fact p.Prime]
    (ψ : AddChar (TrivSqZeroExt (ZMod p) (ZMod p × ZMod p)) Circle) :
    ∃ w : ZMod p × ZMod p, w ≠ 0 ∧ ψ.mulShift (inr w) = 1 := by
  classical
  let K := ZMod p; let V := K × K
  let i (v : V) : TrivSqZeroExt K V := inr v
  have scale (n : ℕ) (v : V) : ψ (i (n • v))=(ψ (i v))^n := by
    rw [← ψ.map_nsmul_eq_pow]; congr 1; exact inr_smul _ _ _
  have image (v : V) : ((ψ (i v) : Circle) : ℂ)^p=1 := by
    rw [← Circle.coe_pow,← scale]; have H : p • v=0 := by
      ext <;> simp [V,K,nsmul_eq_mul]
    simp [H,i]
  let f (v : V) : ↥(Polynomial.nthRootsFinset p (1:ℂ)) :=
    ⟨ψ (i v),(Polynomial.mem_nthRootsFinset hp.out.pos _).mpr (image v)⟩
  have nf : ¬Function.Injective f := by
    intro h; have A := Fintype.card_le_of_injective f h
    have B := (Multiset.toFinset_card_le (Polynomial.nthRoots p (1:ℂ))).trans
      (Polynomial.card_nthRoots p 1)
    simp only [V,K,Fintype.card_prod,ZMod.card,Fintype.card_coe] at A
    change (Polynomial.nthRootsFinset p (1:ℂ)).card ≤ p at B
    nlinarith [hp.out.two_le]
  obtain ⟨a,b,H,ne⟩ := Function.not_injective_iff.mp nf
  have E : ψ (i a)=ψ (i b) :=
    Circle.coe_injective (congrArg (fun z : ↥(Polynomial.nthRootsFinset p (1:ℂ)) ↦ z.val) H)
  have W : ψ (i (a-b))=1 := by
    rw [show i (a-b)=i a-i b from inr_sub _ _ _,ψ.map_sub_eq_div,E,div_self']
  refine ⟨a-b,sub_ne_zero.mpr ne,?_⟩; apply DFunLike.ext; intro x
  have prod : i (a-b)*x=i (x.fst.val • (a-b)) := by
    apply TrivSqZeroExt.ext
    · simp [i]
    · obtain ⟨c,d⟩ := a-b
      change 0 • x.snd + MulOpposite.op x.fst • (c,d) = x.fst.val • (c,d)
      rw [zero_smul,zero_add]; apply Prod.ext
      · change c * x.fst = x.fst.val • c
        rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
      · change d * x.fst = x.fst.val • d
        rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  change ψ (i (a-b)*x)=1; rw [prod,scale,W,one_pow]

end MetaMathlibExt
