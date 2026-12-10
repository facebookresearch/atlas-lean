/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse

/-!
# Overlap-free digit parity

An overlap of even period would give a smaller one on taking alternate positions. At odd
period the two aligned copies start at opposite parities, so every adjacent pair in the
first period would have to alternate. An odd alternating path cannot return to its first bit.

## References

* T. W. Cusick and P. Stănică, *Nonoverlap Property of the Thue-Morse Sequence*, 20 April 2010,
  §1, p. 1, and Theorem 3, §2, pp. 3–4, <https://faculty.nps.edu/pstanica/research/TMOverlap2.pdf>.
-/

namespace MetaMathlibExt

private lemma alternating_even (i : ℕ) (hi : i % 2 = 0) :
    thueMorse (i + 1) = !thueMorse i := by
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  rw [thueMorse_double, thueMorse_double_add_one]

/-- **Thue–Morse is overlap-free.** No factor starting at $s$ in the binary digit-parity
sequence has the form $BBb$, where $B$ has positive length $p$ and $b$ is its first bit.
Equivalently, some offset $0\le i\le p$ disagrees with its translate by $p$.

Source: T. W. Cusick and P. Stănică, *Nonoverlap Property of the Thue-Morse Sequence*,
20 April 2010, §1, p. 1, and Theorem 3, §2, pp. 3–4,
<https://faculty.nps.edu/pstanica/research/TMOverlap2.pdf>. -/
public theorem thueMorse_overlap_free (s p : ℕ) (hp : 0 < p) :
    ¬ ∀ i ≤ p, thueMorse (s+i) = thueMorse (s+p+i) := by
  induction p using Nat.strong_induction_on generalizing s with
  | ind p ih =>
    intro h
    let q := p / 2
    by_cases hpar : p % 2 = 0
    · have hq : p = 2*q := by dsimp [q]; omega
      apply ih q (by omega) (s/2) (by omega)
      intro i hi; have H := h (2*i) (by omega)
      rcases Nat.mod_two_eq_zero_or_one s with hs | hs
      · rw [show s+2*i = 2*(s/2+i) by omega,
          show s+p+2*i = 2*(s/2+q+i) by omega, thueMorse_double, thueMorse_double] at H
        exact H
      · rw [show s+2*i = 2*(s/2+i)+1 by omega, show s+p+2*i = 2*(s/2+q+i)+1 by omega,
          thueMorse_double_add_one, thueMorse_double_add_one] at H
        simpa using H
    · have hpq : p = 2*q+1 := by dsimp [q]; omega
      have alt (i : ℕ) (hi : i < p) : thueMorse (s+(i+1)) = !thueMorse (s+i) := by
        by_cases even : (s+i) % 2 = 0
        · exact alternating_even _ even
        · rw [h (i+1) (by omega), h i hi.le]
          apply alternating_even (s+p+i)
          rw [show s+p+i = s+i+p by omega, Nat.add_mod]
          have h₁ : (s+i)%2 = 1 := by omega
          have h₂ : p%2 = 1 := by omega
          rw [h₁, h₂]
      have evenPath (k : ℕ) (hk : 2*k ≤ p) : thueMorse (s+2*k) = thueMorse s := by
        induction k with
        | zero => simp
        | succ k ih' =>
          rw [show 2*(k+1) = 2*k+1+1 by omega, alt (2*k+1) (by omega), alt (2*k) (by omega)]
          simpa using ih' (by omega)
      have endBit := alt (2*q) (by omega)
      rw [← hpq, evenPath q (by omega)] at endBit
      have start := h 0 (by omega)
      simp only [Nat.add_zero] at start
      rw [← start] at endBit
      cases H : thueMorse s <;> simp [H] at endBit

/-- **Thue–Morse is cube-free.** No three consecutive copies of the same nonempty finite word
occur in the Thue–Morse sequence.

Source: T. W. Cusick and P. Stănică, *Nonoverlap Property of the Thue-Morse Sequence*,
Theorem 3, pp. 3–4, <https://faculty.nps.edu/pstanica/research/TMOverlap2.pdf>;
cube-freeness is derived here, since a cube contains an overlap. -/
public theorem thueMorse_cube_free (s p : ℕ) (hp : 0 < p) :
    ¬ ∀ i < p, thueMorse (s+i) = thueMorse (s+p+i) ∧
      thueMorse (s+p+i) = thueMorse (s+p+p+i) := by
  intro h; apply thueMorse_overlap_free s p hp
  intro i hi; rcases hi.lt_or_eq with hi | rfl
  · exact (h i hi).1
  · simpa only [Nat.add_zero] using (h 0 hp).2

end MetaMathlibExt
