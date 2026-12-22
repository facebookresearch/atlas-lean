/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Run entrances and exits on a ring of independent bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §5.1, indexed words, pp. 132–134. Vadhan uses independent
sampling and binary words. The inverse from oriented local boundaries and its parity obstruction
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OrientedRunBoundaryAliases

/-- **Entrance and exit rates across one edge of a binary word.** For independent
endpoint bits with head probabilities $u,v$, an entrance is zero followed by one and an exit
is one followed by zero. Neither agreement outcome is distinguished.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §5.1, indexed words, pp. 132–134. Vadhan samples
independent trials and describes indexed binary words. These named local transition rates are
defined here. -/
def edge (u v : ℝ) := ((1-u)*v,u*(1-v))

/-- **Only alternating biases have a second explanation of all oriented boundaries.**
On a ring of at least three independent binary sites let each assignment of biases close
at the starting site. All oriented entrance and exit rates agree precisely for identical
biases or when the original alternates between two levels and the second assignment
interchanges and complements those levels. On odd rings the alternating levels must coincide.
The even-ring example uses four distinct edges, with different heterogeneous bias vectors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §5.1, indexed words, pp. 132–134. Vadhan discusses
independent bits. The cyclic identifiability criterion and its even-versus-odd ambiguity are
proved here. -/
theorem classify (n : ℕ) (size : 3 ≤ n) (p q : ℕ → ℝ) (pc : p n = p 0) :
    let alt := fun (a b : ℝ) (i : ℕ) ↦ if i%2=0 then a else b
    ((∀ i,i<n → edge (p i) (p (i+1))=edge (q i) (q (i+1))) ↔
      (∀ i,i ≤ n → p i=q i) ∨ (∀ i,i ≤ n → p i=alt (p 0) (p 1) i ∧
        q i=alt (1-p 1) (1-p 0) i) ∧ (n%2=1 → p 0=p 1)) ∧
      ((∀ i,i<4 → edge (alt (1/4) (1/2) i) (alt (1/4) (1/2) (i+1))=
        edge (alt (1/2) (3/4) i) (alt (1/2) (3/4) (i+1))) ∧
        alt (1/4) (1/2) 0 ≠ alt (1/2) (3/4) 0) := by
  intro alt
  have next (a b : ℝ) i : alt a b (i+1)=alt b a i := by
    by_cases e : i%2=0
    · have f : (i+1)%2≠0 := by omega
      simp [alt,e,f]
    · have f : (i+1)%2=0 := by omega
      simp [alt,e,f]
  constructor
  · constructor
    · intro same; let d := q 0-p 0
      have delta i (lt : i<n) : q (i+1)-p (i+1)=q i-p i := by
        have z := same i lt; obtain ⟨a,b⟩ := Prod.mk.inj (show (_,_) = (_,_) from z)
        change (1-p i)*p (i+1)=(1-q i)*q (i+1) at a
        change p i*(1-p (i+1))=q i*(1-q (i+1)) at b; linear_combination b-a
      have shift i (lt : i ≤ n) : q i=p i+d := by
        induction i with
        | zero => dsimp [d]; ring
        | succ i ih => linarith only [delta i (by omega),ih (by omega)]
      by_cases dz : d=0
      · left; intro i hi; rw [shift i hi,dz,add_zero]
      · right; have pair i (lt : i<n) : p i+p (i+1)=1-d := by
          have z := congrArg Prod.fst (same i lt); change (1-p i)*p (i+1)=(1-q i)*q (i+1) at z
          rw [shift i lt.le,shift (i+1) (by omega)] at z; apply mul_left_cancel₀ dz
          linear_combination z
        have base := pair 0 (by omega)
        have pattern i (lt : i ≤ n) : p i=alt (p 0) (p 1) i := by
          induction i with
          | zero => simp [alt]
          | succ i ih =>
            have e := pair i (by omega); rw [ih (by omega)] at e; rw [next]
            dsimp only [alt] at e ⊢; split_ifs at e ⊢ <;> linarith only [e,base]
        refine ⟨fun i lt ↦ ⟨pattern i lt,?_⟩,?_⟩
        · rw [shift i lt,pattern i lt]; dsimp only [alt]; split_ifs <;> linarith only [base]
        · intro odd; have z := pattern n le_rfl; rw [pc] at z; simpa [alt,odd] using z
    · rintro (same|⟨ab,_⟩) i lt
      · rw [same i lt.le,same (i+1) (by omega)]
      · obtain ⟨x,y⟩ := ab i lt.le; obtain ⟨u,v⟩ := ab (i+1) (by omega)
        rw [x,y,u,v,next,next]; dsimp only [alt]; split_ifs <;> dsimp [edge] <;> congr 1 <;> ring
  · constructor
    · intro i _; rw [next,next]; dsimp [alt]; split_ifs <;> norm_num [edge]
    · norm_num [alt]

end MathlibExt.Probability.OrientedRunBoundaryAliases
