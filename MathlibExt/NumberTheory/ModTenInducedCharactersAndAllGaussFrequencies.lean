/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Change of Gauss-sum frequencies from modulus five to ten -/

namespace MetaMathlibExt
open DirichletCharacter Complex Finset
local instance mticaagfInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable abbrev liftχ := changeLevel (R:=ℂ) (by decide : 5∣10)
private lemma shifted (χ : DirichletCharacter ℂ 5) (k : ℕ) :
    gaussSum (liftχ χ) (ZMod.stdAddChar.mulShift (k:ZMod 10)) =
      (-1:ℂ)^k * χ 2 * gaussSum χ (ZMod.stdAddChar.mulShift (k:ZMod 5)) := by
  let e (m : ℕ) [NeZero m] := (ZMod.stdAddChar : AddChar (ZMod m) ℂ)
  have freq (m : ℕ) [NeZero m] (a : ZMod m) : e m ((k:ZMod m)*a)=(e m a)^k :=
    by simpa [nsmul_eq_mul] using (e m).map_nsmul_eq_pow k a
  have two : e 10 2=e 5 1 := by
    change (ZMod.toCircle (2:ZMod 10):ℂ)=(ZMod.toCircle (1:ZMod 5):ℂ)
    rw [ZMod.toCircle_apply,ZMod.toCircle_apply,show (2:ZMod 10).val=2 by decide,
      show (1:ZMod 5).val=1 by decide]; push_cast; congr 1; ring
  have five : e 10 5= -1 := by
    change (ZMod.toCircle (5:ZMod 10):ℂ)=_
    rw [ZMod.toCircle_apply,show (5:ZMod 10).val=5 by decide,← exp_pi_mul_I]; push_cast
    congr 1; ring
  let s (b : ZMod 5) : ZMod 10 := 5+2*b.val
  have phases (b : ZMod 5) : e 10 (s b)= -e 5 b := by
    dsimp only [s]; rw [(e 10).map_add_eq_mul,five,neg_one_mul]
    congr 1; rw [mul_comm,← nsmul_eq_mul,(e 10).map_nsmul_eq_pow,two]
    simpa [nsmul_eq_mul] using ((e 5).map_nsmul_eq_pow b.val 1).symm
  have coeff (b : ZMod 5) : liftχ χ (s b)=χ 2*χ b := by
    rw [← map_mul]; fin_cases b
    · change liftχ χ 5=χ 0
      rw [MulChar.map_zero,MulChar.map_nonunit _ (by decide : ¬IsUnit (5:ZMod 10))]
    · exact changeLevel_eq_cast_of_dvd χ (by decide : 5∣10)
        (ZMod.unitOfCoprime 7 (by decide))
    · exact changeLevel_eq_cast_of_dvd χ (by decide : 5∣10)
        (ZMod.unitOfCoprime 9 (by decide))
    · exact changeLevel_eq_cast_of_dvd χ (by decide : 5∣10)
        (ZMod.unitOfCoprime 1 (by decide))
    · exact changeLevel_eq_cast_of_dvd χ (by decide : 5∣10)
        (ZMod.unitOfCoprime 3 (by decide))
  let F (a : ZMod 10) := liftχ χ a*(e 10 a)^k
  have even (a : ZMod 10) (h : ¬IsUnit a) : F a=0 := by simp [F,MulChar.map_nonunit _ h]
  have oddSum : (∑ a : ZMod 10, F a)=∑ b : ZMod 5, F (s b) := by
    change (∑ a : Fin 10, F a)=∑ b : Fin 5, F (s b)
    change (∑ a : Fin 10, (fun x : Fin 10 ↦ F x) a)=_
    rw [Fin.sum_univ_succ (fun x : Fin 10 ↦ F x)]
    simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
    change F 0+(F 1+(F 2+(F 3+(F 4+(F 5+(F 6+(F 7+(F 8+F 9))))))))=_
    rw [even 0 (by decide),even 2 (by decide),even 4 (by decide),even 6 (by decide),
      even 8 (by decide)]; change _=F 5+(F 7+(F 9+(F 1+F 3))); abel
  unfold gaussSum; simp only [AddChar.mulShift_apply]
  change (∑ a, liftχ χ a * e 10 (_*a))= _ * ∑ b, χ b * e 5 (_*b)
  simp_rw [freq]; rw [oddSum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
  change liftχ χ (s b)*(e 10 (s b))^k=_; rw [coeff,phases,← neg_one_mul,mul_pow]; ring

/-- **Every modulo-ten character descends to five, with an exact Gauss sum at every frequency.**
Every Dirichlet character modulo $10$ is induced from a unique character $\chi$ modulo $5$, and none
is primitive. For every natural number $k$,
$G_k(\chi')=(-1)^k\chi(2)\,G_k(\chi)$, where $\chi'$ is the
induced character; for nonprincipal $\chi$, $|G(\chi')|=\sqrt5$. The frequency convention is
positive.

Source: K. Conrad, [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Example 3.7 and Definition 3.9, p. 6; Remark 3.13, p. 7. The frequency formula and exact
nonprincipal magnitudes are derived here. -/
public theorem mod_ten_induced_characters_and_all_gauss_frequencies :
    let L := changeLevel (R:=ℂ) (by decide : 5∣10)
    Function.Bijective L ∧ ∀ χ : DirichletCharacter ℂ 5, ¬(L χ).IsPrimitive ∧
      (∀ k : ℕ, gaussSum (L χ) (ZMod.stdAddChar.mulShift (k:ZMod 10))=
        (-1:ℂ)^k*χ 2*gaussSum χ (ZMod.stdAddChar.mulShift (k:ZMod 5))) ∧
      (χ≠1 → ‖gaussSum (L χ) ZMod.stdAddChar‖=Real.sqrt 5) := by
  have inj := changeLevel_injective (R:=ℂ) (by decide : 5∣10)
  have eq : Nat.card (DirichletCharacter ℂ 5)=Nat.card (DirichletCharacter ℂ 10) := by
    rw [card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity]; decide
  refine ⟨⟨inj,(Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp eq).some).mp inj⟩,?_⟩
  intro χ; have C := conductor_dvd_level χ
  refine ⟨?_,shifted χ,?_⟩
  · change (liftχ χ).conductor≠10; rw [conductor_changeLevel]; exact Nat.ne_of_lt
      ((Nat.le_of_dvd (by decide) C).trans_lt (by decide))
  · intro h; have p : χ.IsPrimitive := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp C with H|H
      · exact (h ((eq_one_iff_conductor_eq_one (χ:=χ)).mpr H)).elim
      · exact H
    have n : gaussSum (liftχ χ) ZMod.stdAddChar= -(χ 2 * gaussSum χ ZMod.stdAddChar) := by
      simpa using shifted χ 1
    rw [n,norm_neg,norm_mul]
    have N : ‖χ 2‖=1 := norm_eq_one_of_mem_rootsOfUnity
      (χ.apply_mem_rootsOfUnity (ZMod.unitOfCoprime 2 (by decide)))
    rw [N,one_mul,norm_gaussSum_stdAddChar p]; norm_num

end MetaMathlibExt
