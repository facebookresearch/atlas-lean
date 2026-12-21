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

/-- A residue class mod `p` that is a root of $X^6+X^4+X+3$ has its representative in the count. -/
private lemma val_mem_hits {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ^ 6 + x ^ 4 + x + 3 = 0) :
    x.val ∈ (List.range p).filter fun y => (y^6+y^4+y+3)%p = 0 := by
  have h : ((x.val^6+x.val^4+x.val+3 : ℕ) : ZMod p) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h
  simpa [List.mem_filter, List.mem_range, ZMod.val_lt, Nat.dvd_iff_mod_eq_zero] using h

/-- **The first transposition-type prime of the sextic with quartic and linear terms.**
The prime $311$ is the least prime $p$ such that, over $\mathbb{Z}/p\mathbb{Z}$, the polynomial
$X^6+X^4+X+3$ equals $(X-a)(X-b)(X-c)(X-d)\,q$ for four pairwise distinct residues $a, b, c, d$
and an irreducible polynomial $q$ of degree two.

Source: Keith Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf), Examples 1.1 and 2.3, pp. 1, 3. The exhaustive count at smaller primes is verified here. -/
public theorem sextic_first_transposition_factorization_prime :
    IsLeast {p : ℕ | p.Prime ∧ ∃ a b c d : ZMod p, [a, b, c, d].Nodup ∧ ∃ q : (ZMod p)[X],
      Irreducible q ∧ q.natDegree = 2 ∧
      (X^6+X^4+X+3 : (ZMod p)[X]) = (X - C a)*(X - C b)*(X - C c)*(X - C d)*q} 311 := by
  refine ⟨⟨by norm_num, -7, -118, -203, -244, by decide, X^2+C 50*X+142, ?_, ?_, ?_⟩, ?_⟩
  · let : Fact (Nat.Prime 311) := ⟨by norm_num⟩
    have nd : (X^2+C 50*X+142 : (ZMod 311)[X]).natDegree=2 := by compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [nd]; decide) ?_
    intro t ht
    exact (by decide +kernel : ∀ x : ZMod 311, x^2+50*x+142≠0) t (by simpa [IsRoot.def] using ht)
  · compute_degree!
  · let x : (ZMod 311)[X] := X
    have hc : (311 : (ZMod 311)[X])=0 := CharP.cast_eq_zero _ 311
    have h : (x+7)*(x+118)*(x+203)*(x+244)*(x^2+50*x+142)=
        (x^6+x^4+x+3)+311*(18680731+9573293*x^1+1234838*x^2+38436*x^3+434*x^4+2*x^5) := by ring
    rw [hc,zero_mul,add_zero] at h
    simpa [x,C_ofNat,sub_eq_add_neg] using h.symm
  · rintro p ⟨hp, a, b, c, d, hnd, q, -, -, hf⟩
    by_contra hlt
    have : NeZero p := ⟨hp.ne_zero⟩
    have root : ∀ y ∈ [a, b, c, d], y^6+y^4+y+3 = 0 := by
      intro y hy
      have := congrArg (eval y) hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simpa using this
    have sub : ([a, b, c, d].map ZMod.val).toFinset ⊆
        ((List.range p).filter fun y => (y^6+y^4+y+3)%p = 0).toFinset := by
      intro n hn
      simp only [List.mem_toFinset, List.mem_map] at hn ⊢
      obtain ⟨y, hy, rfl⟩ := hn
      exact val_mem_hits (root y hy)
    have h4 : ([a, b, c, d].map ZMod.val).toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup (hnd.map (ZMod.val_injective p))]; rfl
    have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    have h3 : hits p < 4 := earlier ⟨p, by omega⟩ hp
    unfold hits at h3
    omega

end Polynomial
