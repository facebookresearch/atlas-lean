/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EisensteinNormRepresentations
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace MetaMathlibExt

/-- Ordered integral representations by the diagonal conductor-two form. -/
public abbrev bilkentDiagonalFiber (n : ℕ) := {z : ℤ × ℤ // z.1^2 + 3*z.2^2 = n}
/-- Ordered integral representations by the full Eisenstein norm. -/
public abbrev bilkentHexFiber (n : ℕ) := {z : ℤ × ℤ // z.1^2 + z.1*z.2 + z.2^2 = n}
private abbrev Slice (n : ℕ) := {z : bilkentHexFiber n // z.val.2 % 2 = 0}

private def diagonalSlice (n : ℕ) : bilkentDiagonalFiber n ≃ Slice n where
  toFun z := ⟨⟨(z.1.1-z.1.2,2*z.1.2),by dsimp; linear_combination z.2⟩,by dsimp; omega⟩
  invFun z := ⟨(z.1.1.1 + z.1.1.2/2,z.1.1.2/2),by
    have h := z.2; have e : 2*(z.1.1.2/2) = z.1.1.2 := by omega
    have q := z.1.2; dsimp; nlinarith only [q,congrArg (fun t : ℤ ↦ t^2) e,
      congrArg (fun t : ℤ ↦ z.1.1.1*t) e]⟩
  left_inv z := by ext <;> dsimp <;> omega
  right_inv z := by have h := z.2; ext <;> dsimp <;> omega

private def rot {n : ℕ} (z : bilkentHexFiber n) : bilkentHexFiber n :=
  ⟨(-z.1.1-z.1.2,z.1.1),by dsimp; linear_combination z.2⟩
private lemma rot3 {n : ℕ} (z : bilkentHexFiber n) : rot (rot (rot z)) = z := by
  ext <;> dsimp [rot] <;> ring
private lemma parity {n : ℕ} (z : bilkentHexFiber n) :
    n%2 = 0 ↔ z.1.1%2 = 0 ∧ z.1.2%2 = 0 := by
  have check : ∀ a b : ZMod 2, a^2+a*b+b^2=0 ↔ a=0 ∧ b=0 := by decide
  have e := congrArg (Int.cast : ℤ → ZMod 2) z.2
  push_cast at e
  have t := check (z.1.1:ZMod 2) (z.1.2:ZMod 2)
  rw [e,ZMod.natCast_eq_zero_iff] at t
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.dvd_iff_mod_eq_zero,
    Int.dvd_iff_emod_eq_zero] at t
  norm_num1 at t; exact t

private noncomputable def evenFiber (n : ℕ) (hn : n % 2 = 0) :
    bilkentHexFiber n ≃ bilkentDiagonalFiber n :=
  (Equiv.ofBijective (fun z : Slice n ↦ z.1) ⟨Subtype.val_injective,
    fun z ↦ ⟨⟨z,((parity z).mp hn).2⟩,rfl⟩⟩).symm.trans (diagonalSlice n).symm

private def orbit {n : ℕ} (j : Fin 3) (z : Slice n) : bilkentHexFiber n :=
  ![z.1,rot z.1,rot (rot z.1)] j
private def label {n : ℕ} (z : bilkentHexFiber n) : Fin 3 :=
  if z.1.2%2=0 then 0 else if z.1.1%2=0 then 2 else 1
private lemma label_orbit {n : ℕ} (hn : n % 2 ≠ 0) (j : Fin 3) (z : Slice n) :
    label (orbit j z)=j := by
  have h := z.2; have hz := (parity z.1).not.mp hn
  fin_cases j <;> simp [label,orbit,rot] <;> split_ifs <;> omega
private lemma orbit_inj {n : ℕ} (j : Fin 3) : Function.Injective (orbit (n := n) j) := by
  intro u v eq; apply Subtype.ext
  fin_cases j
  · exact eq
  · exact (rot3 _).symm.trans ((congrArg (fun x ↦ rot (rot x)) eq).trans (rot3 _))
  · exact (rot3 _).symm.trans ((congrArg rot eq).trans (rot3 _))
private noncomputable def oddFiber (n : ℕ) (hn : n % 2 ≠ 0) :
    bilkentHexFiber n ≃ Fin 3 × bilkentDiagonalFiber n := by
  refine (Equiv.ofBijective (fun t : Fin 3 × Slice n ↦ orbit t.1 t.2) ⟨?_,?_⟩).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (diagonalSlice n).symm)
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have h := congrArg label eq; change label (orbit i u) = label (orbit j v) at h
    rw [label_orbit hn,label_orbit hn] at h; subst j; exact Prod.ext rfl (orbit_inj i eq)
  · intro z; by_cases hy : z.1.2%2 = 0
    · exact ⟨(0,⟨z,hy⟩),rfl⟩
    by_cases hx : z.1.1%2 = 0
    · exact ⟨(2,⟨rot z,hx⟩),rot3 _⟩
    · refine ⟨(1,⟨rot (rot z),?_⟩),rot3 _⟩; change (-z.1.1-z.1.2)%2=0; omega

/-- **The conductor-two Eisenstein norm has one or three full-form representations per pair.**
For $n\ge1$, the number of $(x,y)\in\mathbb Z^2$ with $x^2+xy+y^2=n$ is three times the number with
$x^2+3y^2=n$ when $n$ is odd, and equal to it when $n$ is even; for odd $n$ the three copies
correspond to the three nonzero parity patterns. The equality of the represented value sets is taken
as known.

Source: The value-set comparison is posed as an exercise in Franz Lemmermeyer, Bilkent
*Algebraic Number Theory*, Fall 2006, Exercise 5.5, p. 81,
<http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf#page=81>. The fiber bijections and
multiplicities are derived here. -/
public theorem eisenstein_conductor_two_representation_fibers (n : ℕ) :
    (Even n → Nonempty (bilkentHexFiber n ≃ bilkentDiagonalFiber n)) ∧
    (Odd n → Nonempty (bilkentHexFiber n ≃ Fin 3 × bilkentDiagonalFiber n)) ∧
    Nat.card (bilkentHexFiber n) = (if Odd n then 3 else 1)*Nat.card (bilkentDiagonalFiber n) := by
  refine ⟨fun h ↦ ⟨evenFiber n (Nat.even_iff.mp h)⟩,
    fun h ↦ ⟨oddFiber n (by have := Nat.odd_iff.mp h; omega)⟩,?_⟩
  split_ifs with h
  · rw [Nat.card_congr (oddFiber n (by have := Nat.odd_iff.mp h; omega)),Nat.card_prod,Nat.card_fin]
  · simpa using Nat.card_congr (evenFiber n (Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)))

end MetaMathlibExt
