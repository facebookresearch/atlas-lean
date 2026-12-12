/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A nonprincipal right ideal of the Lipschitz order

The integral Hamilton quaternions with all four coordinates congruent modulo two form a
right ideal. It needs two generators: any single generator would be right associated to
the scalar two, which cannot generate an element with four odd coordinates.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Example 11.3.8, p. 164,
  <https://jvoight.github.io/quat-book.pdf>.
-/

namespace Quaternion

private abbrev corner : Quaternion ℤ := ⟨1, 1, 1, 1⟩

private def sameParity (q : Quaternion ℤ) : Prop :=
  q.imI % 2 = q.re % 2 ∧ q.imJ % 2 = q.re % 2 ∧ q.imK % 2 = q.re % 2

private lemma parity_iff (q : Quaternion ℤ) : sameParity q ↔
    ∃ u v : Quaternion ℤ, q = 2 * u + corner * v := by
  constructor
  · rintro ⟨hi,hj,hk⟩
    refine ⟨⟨0,(q.imI-q.re)/2,(q.imJ-q.re)/2,(q.imK-q.re)/2⟩,⟨q.re,0,0,0⟩,?_⟩
    ext <;> simp [two_mul,corner] <;> omega
  · rintro ⟨u,v,rfl⟩
    simp [sameParity,corner,two_mul]; omega

private lemma four_dvd (q : Quaternion ℤ) (hq : sameParity q) : 4 ∣ normSq q := by
  obtain ⟨hi,hj,hk⟩ := hq
  let i := (q.imI-q.re)/2; let j := (q.imJ-q.re)/2; let k := (q.imK-q.re)/2
  have hi' : q.imI = q.re + 2*i := by dsimp [i]; omega
  have hj' : q.imJ = q.re + 2*j := by dsimp [j]; omega
  have hk' : q.imK = q.re + 2*k := by dsimp [k]; omega
  refine ⟨q.re^2 + q.re*(i+j+k) + i^2+j^2+k^2,?_⟩
  rw [normSq_def',hi',hj',hk']; ring

/-- **A two-generated nonprincipal right ideal of the Lipschitz order.**
In the ring $L$ of Hamilton quaternions with integer coordinates in the basis $1,i,j,k$,
let $I$ be the set whose four coordinates are congruent modulo two. Then
$I=2L+(1+i+j+k)L$, but $I$ is not of the form $gL$ for any $g$ in $L$.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Example 11.3.8, p. 164,
<https://jvoight.github.io/quat-book.pdf>. -/
public theorem lipschitz_same_parity_nonprincipal :
    let I := {q : Quaternion ℤ | q.imI % 2 = q.re % 2 ∧ q.imJ % 2 = q.re % 2 ∧
      q.imK % 2 = q.re % 2}
    let h : Quaternion ℤ := ⟨1, 1, 1, 1⟩
    (∀ q, q ∈ I ↔ ∃ u v, q = 2*u + h*v) ∧
      ¬ ∃ g : Quaternion ℤ, ∀ q, q ∈ I ↔ ∃ t, q = g*t := by
  refine ⟨parity_iff,?_⟩
  rintro ⟨g,hg⟩
  have hg' : sameParity g := (hg g).2 ⟨1,(mul_one _).symm⟩
  have h2 : sameParity (2 : Quaternion ℤ) := by unfold sameParity; decide
  obtain ⟨t,ht⟩ := (hg _).1 h2
  have hprod := congrArg normSq ht
  rw [map_mul] at hprod
  change 4 = normSq g * normSq t at hprod
  have hpos : 0 < normSq t := by
    have := normSq_nonneg (a := t); by_contra! hn; have hz : normSq t = 0 := by omega
    rw [hz,mul_zero] at hprod; contradiction
  obtain ⟨m,hm⟩ := four_dvd g hg'
  have hmp : 0 < m := by
    have := normSq_nonneg (a := g); by_contra! hn; have hz : normSq g = 0 := by omega
    rw [hz,zero_mul] at hprod; contradiction
  have ht1 : normSq t = 1 := by
    rw [hm] at hprod; nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ normSq t by omega)]
  have hg2 : g = 2 * star t := by rw [ht,mul_assoc,self_mul_star,ht1]; simp
  obtain ⟨s,hs⟩ := (hg corner).1 (show sameParity corner by unfold sameParity; decide)
  rw [hg2,mul_assoc] at hs
  have hn := congrArg (fun x : Quaternion ℤ ↦ x.re) hs
  simp [two_mul] at hn; omega

end Quaternion
