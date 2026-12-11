/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.Squarefree

/-!
# Split and inert primes in the quadratic field of radicand −6

Its field discriminant is −24. The associated quadratic character is periodic modulo 24,
so its values on the eight invertible residue classes suffice. We leave out the ramified
primes 2 and 3.

## References

* M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23, 2022, Chapter 2 §5,
  Exercise 8, p. 56, <https://sites.google.com/view/mattbakermath/publications>.
-/

namespace NumberField

open Module MetaMathlibExt

private lemma sf_six : Squarefree (-6 : ℤ) := by
  rw [← Int.squarefree_natAbs]; change Squarefree (2*3 : ℕ)
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma value (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    kroneckerSym (-24) p = if p % 24 ∈ ({1,5,7,11} : Finset ℕ) then 1 else -1 := by
  have hf : IsFundamentalDiscriminant (-24) := Or.inr ⟨-6, rfl, sf_six, Or.inl rfl⟩
  obtain ⟨χ,hχ,_⟩ := quadraticDirichletCharacter (-24) hf
  have hper : kroneckerSym (-24) p = kroneckerSym (-24) (p%24) := by
    rw [← hχ p, ← hχ (p%24)]; congr 1; exact (ZMod.natCast_mod p 24).symm
  rw [hper]
  have hh : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have hnd : ¬3 ∣ p := fun h ↦ h3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hres : p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11 ∨
      p%24=13 ∨ p%24=17 ∨ p%24=19 ∨ p%24=23 := by omega
  rcases hres with h | h | h | h | h | h | h | h
  all_goals rw [h]; norm_num [kroneckerSym_one]
  all_goals rw [kroneckerSym_prime (-24) _ (by decide)]
  all_goals simp (disch := decide) only [kroneckerAtPrime, ite_eq_right, dite_eq_left,
    jacobiSym.legendreSym.to_jacobiSym]; norm_num

/-- **Prime splitting law for $\mathbb Q(\sqrt{-6})$ away from 2 and 3.** A prime in the
classes $1,5,7,11$ modulo $24$ splits into two distinct primes of norm $p$. In the remaining
possible classes $13,17,19,23$, the rational prime generates a prime ideal of norm $p^2$.

Source: posed as an exercise in M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23,
2022, Chapter 2
§5, Exercise 8, p. 56, <https://sites.google.com/view/mattbakermath/publications>.
The explicit residue classes are derived here. -/
public theorem minus_six_prime_splitting {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -6) {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    let I := Ideal.span {(p : 𝓞 K)}
    (p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ) → ∃ P Q : Ideal (𝓞 K), P ≠ Q ∧ P.IsPrime ∧
      Q.IsPrime ∧ I = P * Q ∧ P.absNorm = p ∧ Q.absNorm = p) ∧
    (p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ) → I.IsPrime ∧ I.absNorm = p ^ 2) := by
  have hd : discr K = -24 := by
    simpa using discr_eq_of_sq_eq hK (m := -6) (by simpa using hθ) sf_six (by decide)
  have h := primeDecomposition_kroneckerSym_discr hK hp
  rw [hd, value p hp h2 h3] at h
  constructor
  · intro hs; obtain ⟨P,Q,hpq,hp',hq',he,hn,hm,_⟩ := h.2.1 (by simp [hs])
    exact ⟨P,Q,hpq,hp',hq',he,hn,hm⟩
  · intro hi; apply h.2.2
    have hn : p % 24 ∉ ({1,5,7,11} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      omega
    simp [hn]

end NumberField
