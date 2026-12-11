/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The first prime of transposition type for a sextic

## References

* Keith Conrad, *Recognizing Galois groups Sₙ and Aₙ*, Example 2.3.
-/

namespace Polynomial

private def hits (p : ℕ) := ((List.range p).filter fun x => (x^6+x^4+x+3)%p = 0).length

private lemma earlier : ∀ p : Fin 311, p.val.Prime → hits p.val < 4 := by decide +kernel

/-- **The first transposition-type prime of the sextic with quartic and linear terms.**
For $X^6+X^4+X+3$, fewer than four distinct residue classes are roots at every prime
below $311$. At $311$ the four distinct linear factors leave an irreducible quadratic.
The root count uses the unique representatives from zero through $p-1$.

Source: Keith Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf), Examples 1.1 and 2.3, pp. 1, 3. The exhaustive count at smaller primes is verified here. -/
public theorem sextic_first_transposition_factorization_prime :
    let f : (ZMod 311)[X] := X^6+X^4+X+3
    let q : (ZMod 311)[X] := X^2+C 50*X+142
    f=(X+7)*(X+118)*(X+203)*(X+244)*q ∧ Irreducible q ∧
      ((List.range 311).filter fun x => (x^6+x^4+x+3)%311=0)=[67,108,193,304] ∧
      ∀ p : ℕ, p.Prime → p < 311 →
        ((List.range p).filter fun x => (x^6+x^4+x+3)%p=0).length < 4 := by
  let : Fact (Nat.Prime 311) := ⟨by norm_num⟩
  intro f q
  have nd : q.natDegree=2 := by dsimp [q]; compute_degree!
  refine ⟨?_,irreducible_of_degree_le_three_of_not_isRoot (by rw [nd]; decide) ?_,
    by decide +kernel,?_⟩
  · let x : (ZMod 311)[X] := X
    have hc : (311 : (ZMod 311)[X])=0 := CharP.cast_eq_zero _ 311
    have h : (x+7)*(x+118)*(x+203)*(x+244)*(x^2+50*x+142)=
        (x^6+x^4+x+3)+311*(18680731+9573293*x^1+1234838*x^2+38436*x^3+434*x^4+2*x^5) := by ring
    rw [hc,zero_mul,add_zero] at h
    simpa [x,f,q,C_ofNat] using h.symm
  · intro t ht
    exact (by decide +kernel : ∀ x : ZMod 311, x^2+50*x+142≠0) t (by simpa [q,IsRoot.def] using ht)
  · intro p hp h; exact earlier ⟨p,h⟩ hp

end Polynomial
