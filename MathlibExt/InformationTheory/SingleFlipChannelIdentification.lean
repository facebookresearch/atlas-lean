/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

/-!
# Identifiability after one unlocated bit flip

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160; §5.1.1, Definition 5.2, p. 133. Vadhan asks about decoding under a
different bit-flip model. The diagonalization by characters is the remark of §8.2, p. 306, that
over an abelian group the eigenvalues of a Cayley graph are the Fourier coefficients of the
uniform distribution on its generators, with the characters as eigenvectors (p. 305 sets this up
on $\mathbb{Z}_2^n$); here the generators are the $n$ unit vectors. The exactly-one-flip operator
and the identification result are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleFlipChannelIdentification
open BooleanCube Finset

/-- **Unnormalized one-flip observation.** At a received cube vertex sum the input
masses at its $n$ single-coordinate neighbors. For positive dimension the uniform
exactly-one-flip channel divides this sum by $n$, which does not affect identifiability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160; §5.1.1, Definition 5.2, p. 133. Vadhan asks about independent
random bit errors. The exactly-one error mechanism here is distinct; computing on real input
tables also describes signed differences between laws. -/
noncomputable def readout {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :=
  ∑ i,f (flipCoord x i)

/-- **Only the middle Fourier level is erased by one unlocated flip.** For a real
input table on an $n$-dimensional Boolean cube the unnormalized output multiplies the
coefficient of a coordinate set $S$ by $n-2|S|$. Hence two tables have equal outputs
exactly if their coefficients agree away from $2|S|=n$. In odd dimension the original
table is identified; a character at a middle set is a nonzero witness killed by the
operator. At dimension zero the unnormalized sum is defined but is not a probability channel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160; §5.1.1, Definition 5.2, p. 133. Vadhan's independent bit-flip
decoding exercise supplies the coding context. The fixed-weight-one channel and this
identification criterion are proved here. -/
theorem observable {n : ℕ} (f g : BoolCube n → ℝ) :
    let F := boolFourierCoeff n
    (∀ S,F (readout f) S=((n:ℝ)-2*S.card)*F f S) ∧
      (readout f=readout g ↔ ∀ S : Finset (Fin n),2*S.card ≠ n → F f S=F g S) ∧
      (Odd n → readout f=readout g → f=g) ∧
      ∀ S : Finset (Fin n),2*S.card=n → readout (cubeChi n S)=(fun _ ↦ 0) ∧
        cubeChi n S (fun _ ↦ false) ≠ 0 := by
  classical
  intro F
  have signs (S : Finset (Fin n)) (v : ℝ) :
      (∑ i,if i ∈ S then -v else v)=((n:ℝ)-2*S.card)*v := by
    rw [sum_ite]; simp only [filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,
      card_sdiff_of_subset (subset_univ _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have le : S.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    push_cast [Nat.cast_sub le]; ring
  have diagonal (h : BoolCube n → ℝ) (S : Finset (Fin n)) :
      F (readout h) S=((n:ℝ)-2*S.card)*F h S := by
    change boolFourierCoeff n (readout h) S=_
    rw [boolFourierCoeff_eq_sum_div_two_pow]; simp only [readout,sum_mul]; rw [sum_comm,sum_div]
    have step i : (∑ x,h (flipCoord x i)*cubeChi n S x)/(2:ℝ)^n=
        if i ∈ S then -F h S else F h S := by
      exact (boolFourierCoeff_eq_sum_div_two_pow (fun x ↦ h (flipCoord x i)) S).symm.trans
        (boolFourierCoeff_comp_flipCoord h i S)
    simp_rw [step]; exact signs S _
  have ext (u v : BoolCube n → ℝ) (eq : ∀ S,F u S=F v S) : u=v := by
    funext x; rw [← sum_boolFourierCoeff_mul_cubeChi u x,← sum_boolFourierCoeff_mul_cubeChi v x]
    apply sum_congr rfl; intro S _; exact congrArg (·*cubeChi n S x) (eq S)
  have iff : readout f=readout g ↔ ∀ S : Finset (Fin n),2*S.card ≠ n → F f S=F g S := by
    constructor
    · intro eq S ne; have z : ((n:ℝ)-2*S.card) ≠ 0 := by
        exact_mod_cast (by omega : (n:ℤ)-2*S.card ≠ 0)
      apply mul_left_cancel₀ z; rw [← diagonal,← diagonal,eq]
    · intro agrees; apply ext; intro S; rw [diagonal,diagonal]; by_cases h : 2*S.card=n
      · have z : (n:ℝ)-2*S.card=0 := by exact_mod_cast (by omega : (n:ℤ)-2*S.card=0)
        simp [z]
      · rw [agrees _ h]
  refine ⟨diagonal f,iff,?_,?_⟩
  · rintro ⟨k,hk⟩ eq; exact ext f g (fun S ↦ iff.mp eq S (by omega))
  · intro S eq; constructor
    · funext x; simp only [readout,cubeChi_flipCoord,signs]; have z : (n:ℝ)-2*S.card=0 := by
        exact_mod_cast (by omega : (n:ℤ)-2*S.card=0)
      rw [z,zero_mul]
    · simp [cubeChi,cubeVal]

end MathlibExt.InformationTheory.SingleFlipChannelIdentification
