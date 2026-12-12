/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The fifteen theorem: shared definitions and the quaternary escalators

Shared vocabulary for the proof of the Conway–Schneeberger fifteen theorem by Bhargava's
escalation method.

## Main definitions

* `qf G x = ∑ i, ∑ j, G i j * x i * x j`: the quadratic form of an integer matrix. It is
  definitionally the form `evalQ` of the statement of the theorem, and it equals Mathlib's
  `G.toQuadraticForm' x` (`qf_eq_toQuadraticForm'`).
* `Reps G m`: the form of `G` takes the value `m`.
* `InExc p k bad n`: `n` has the shape of the integers a ternary form of the proof misses.
* `ofList k L`: the `k × k` integer matrix with rows `L`.
* `escalators4`: the Gram matrices of the 207 four-dimensional escalators, with the six
  exceptions `exceptional4` and the eight escalators `hard4` that need a separate argument.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- The quadratic form `x ↦ ∑ i, ∑ j, G i j * x i * x j` of an integer matrix `G`. -/
def qf {k : ℕ} (G : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → ℤ) : ℤ :=
  ∑ i, ∑ j, G i j * x i * x j

/-- The form of `G` represents `m`: some integer vector `x` has `qf G x = m`. -/
def Reps {k : ℕ} (G : Matrix (Fin k) (Fin k) ℤ) (m : ℤ) : Prop :=
  ∃ x : Fin k → ℤ, qf G x = m

/-- `n = p ^ (2 a) * c` with `p ^ 2 ∤ c` and `c % p ^ k ∈ bad`: the shape of the numbers a
ternary form misses, such as `4 ^ a * (8 b + 7)` for `p = 2`, `k = 4`, `bad = [7, 15]`. -/
def InExc (p k : ℕ) (bad : List ℕ) (n : ℕ) : Prop :=
  ∃ a c : ℕ, n = p ^ (2 * a) * c ∧ ¬ p ^ 2 ∣ c ∧ c % p ^ k ∈ bad

/-- The `k × k` integer matrix whose rows are the lists in `L` (missing entries are `0`). -/
def ofList (k : ℕ) (L : List (List ℤ)) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- Gram matrix of the four-dimensional escalator number 0. -/
def escalator4_000 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

/-- Gram matrix of the four-dimensional escalator number 1. -/
def escalator4_001 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 2]]

/-- Gram matrix of the four-dimensional escalator number 2. -/
def escalator4_002 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 3. -/
def escalator4_003 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 4. -/
def escalator4_004 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 5. -/
def escalator4_005 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 6. -/
def escalator4_006 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 7. -/
def escalator4_007 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]

/-- Gram matrix of the four-dimensional escalator number 8. -/
def escalator4_008 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 9. -/
def escalator4_009 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 10. -/
def escalator4_010 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 11. -/
def escalator4_011 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 12. -/
def escalator4_012 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 13. -/
def escalator4_013 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]

/-- Gram matrix of the four-dimensional escalator number 14. -/
def escalator4_014 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 15. -/
def escalator4_015 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 16. -/
def escalator4_016 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 17. -/
def escalator4_017 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 18. -/
def escalator4_018 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 19. -/
def escalator4_019 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 8]]

/-- Gram matrix of the four-dimensional escalator number 20. -/
def escalator4_020 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 21. -/
def escalator4_021 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 22. -/
def escalator4_022 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 23. -/
def escalator4_023 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 12]]

/-- Gram matrix of the four-dimensional escalator number 24. -/
def escalator4_024 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 12]]

/-- Gram matrix of the four-dimensional escalator number 25. -/
def escalator4_025 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 11]]

/-- Gram matrix of the four-dimensional escalator number 26. -/
def escalator4_026 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 13]]

/-- Gram matrix of the four-dimensional escalator number 27. -/
def escalator4_027 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 13]]

/-- Gram matrix of the four-dimensional escalator number 28. -/
def escalator4_028 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 14]]

/-- Gram matrix of the four-dimensional escalator number 29. -/
def escalator4_029 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 14]]

/-- Gram matrix of the four-dimensional escalator number 30. -/
def escalator4_030 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, -1], [0, 0, -1, 3]]

/-- Gram matrix of the four-dimensional escalator number 31. -/
def escalator4_031 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, -1], [0, 0, -1, 3]]

/-- Gram matrix of the four-dimensional escalator number 32. -/
def escalator4_032 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 33. -/
def escalator4_033 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 34. -/
def escalator4_034 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 35. -/
def escalator4_035 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 36. -/
def escalator4_036 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 37. -/
def escalator4_037 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 38. -/
def escalator4_038 : List (List ℤ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 39. -/
def escalator4_039 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, -1], [0, -1, -1, 3]]

/-- Gram matrix of the four-dimensional escalator number 40. -/
def escalator4_040 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, 0], [0, -1, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 41. -/
def escalator4_041 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 42. -/
def escalator4_042 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]

/-- Gram matrix of the four-dimensional escalator number 43. -/
def escalator4_043 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 2, 0], [0, 0, 0, 2]]

/-- Gram matrix of the four-dimensional escalator number 44. -/
def escalator4_044 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]

/-- Gram matrix of the four-dimensional escalator number 45. -/
def escalator4_045 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, 0], [0, -1, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 46. -/
def escalator4_046 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 47. -/
def escalator4_047 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 48. -/
def escalator4_048 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 49. -/
def escalator4_049 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 50. -/
def escalator4_050 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 51. -/
def escalator4_051 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 52. -/
def escalator4_052 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, -1], [0, -1, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 53. -/
def escalator4_053 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, 0], [0, -1, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 54. -/
def escalator4_054 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 55. -/
def escalator4_055 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 3, -1], [0, 0, -1, 3]]

/-- Gram matrix of the four-dimensional escalator number 56. -/
def escalator4_056 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 3, 0], [0, -1, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 57. -/
def escalator4_057 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 58. -/
def escalator4_058 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 59. -/
def escalator4_059 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 60. -/
def escalator4_060 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, -1], [0, -1, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 61. -/
def escalator4_061 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 62. -/
def escalator4_062 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 63. -/
def escalator4_063 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 64. -/
def escalator4_064 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 65. -/
def escalator4_065 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 66. -/
def escalator4_066 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 67. -/
def escalator4_067 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 68. -/
def escalator4_068 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, -1], [0, -1, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 69. -/
def escalator4_069 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 70. -/
def escalator4_070 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 71. -/
def escalator4_071 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, -1], [0, -1, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 72. -/
def escalator4_072 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 73. -/
def escalator4_073 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 4, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 74. -/
def escalator4_074 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, -1], [0, 0, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 75. -/
def escalator4_075 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 4, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 76. -/
def escalator4_076 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 3]]

/-- Gram matrix of the four-dimensional escalator number 77. -/
def escalator4_077 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 78. -/
def escalator4_078 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 79. -/
def escalator4_079 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 3, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 80. -/
def escalator4_080 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 5]]

/-- Gram matrix of the four-dimensional escalator number 81. -/
def escalator4_081 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 82. -/
def escalator4_082 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 83. -/
def escalator4_083 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 5]]

/-- Gram matrix of the four-dimensional escalator number 84. -/
def escalator4_084 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 85. -/
def escalator4_085 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 86. -/
def escalator4_086 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 2, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 87. -/
def escalator4_087 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 6]]

/-- Gram matrix of the four-dimensional escalator number 88. -/
def escalator4_088 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 89. -/
def escalator4_089 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 90. -/
def escalator4_090 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]]

/-- Gram matrix of the four-dimensional escalator number 91. -/
def escalator4_091 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 92. -/
def escalator4_092 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 8]]

/-- Gram matrix of the four-dimensional escalator number 93. -/
def escalator4_093 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 94. -/
def escalator4_094 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 8]]

/-- Gram matrix of the four-dimensional escalator number 95. -/
def escalator4_095 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 96. -/
def escalator4_096 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 10]]

/-- Gram matrix of the four-dimensional escalator number 97. -/
def escalator4_097 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 98. -/
def escalator4_098 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 99. -/
def escalator4_099 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 4]]

/-- Gram matrix of the four-dimensional escalator number 100. -/
def escalator4_100 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 101. -/
def escalator4_101 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 10]]

/-- Gram matrix of the four-dimensional escalator number 102. -/
def escalator4_102 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 103. -/
def escalator4_103 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 104. -/
def escalator4_104 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 105. -/
def escalator4_105 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 9]]

/-- Gram matrix of the four-dimensional escalator number 106. -/
def escalator4_106 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 107. -/
def escalator4_107 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 108. -/
def escalator4_108 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 109. -/
def escalator4_109 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 110. -/
def escalator4_110 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 11]]

/-- Gram matrix of the four-dimensional escalator number 111. -/
def escalator4_111 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 11]]

/-- Gram matrix of the four-dimensional escalator number 112. -/
def escalator4_112 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 11]]

/-- Gram matrix of the four-dimensional escalator number 113. -/
def escalator4_113 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 11]]

/-- Gram matrix of the four-dimensional escalator number 114. -/
def escalator4_114 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 13]]

/-- Gram matrix of the four-dimensional escalator number 115. -/
def escalator4_115 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 13]]

/-- Gram matrix of the four-dimensional escalator number 116. -/
def escalator4_116 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 13]]

/-- Gram matrix of the four-dimensional escalator number 117. -/
def escalator4_117 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 118. -/
def escalator4_118 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 119. -/
def escalator4_119 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 13]]

/-- Gram matrix of the four-dimensional escalator number 120. -/
def escalator4_120 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 13]]

/-- Gram matrix of the four-dimensional escalator number 121. -/
def escalator4_121 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 13]]

/-- Gram matrix of the four-dimensional escalator number 122. -/
def escalator4_122 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 6]]

/-- Gram matrix of the four-dimensional escalator number 123. -/
def escalator4_123 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 4]]

/-- Gram matrix of the four-dimensional escalator number 124. -/
def escalator4_124 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 12]]

/-- Gram matrix of the four-dimensional escalator number 125. -/
def escalator4_125 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 12]]

/-- Gram matrix of the four-dimensional escalator number 126. -/
def escalator4_126 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 12]]

/-- Gram matrix of the four-dimensional escalator number 127. -/
def escalator4_127 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 12]]

/-- Gram matrix of the four-dimensional escalator number 128. -/
def escalator4_128 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -2], [0, -1, -2, 14]]

/-- Gram matrix of the four-dimensional escalator number 129. -/
def escalator4_129 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, -1], [0, -1, -1, 14]]

/-- Gram matrix of the four-dimensional escalator number 130. -/
def escalator4_130 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 4, 0], [0, -1, 0, 14]]

/-- Gram matrix of the four-dimensional escalator number 131. -/
def escalator4_131 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 14]]

/-- Gram matrix of the four-dimensional escalator number 132. -/
def escalator4_132 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -1], [0, 0, -1, 14]]

/-- Gram matrix of the four-dimensional escalator number 133. -/
def escalator4_133 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 14]]

/-- Gram matrix of the four-dimensional escalator number 134. -/
def escalator4_134 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 135. -/
def escalator4_135 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 2, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 136. -/
def escalator4_136 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 3, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 137. -/
def escalator4_137 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 138. -/
def escalator4_138 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 139. -/
def escalator4_139 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 140. -/
def escalator4_140 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]]

/-- Gram matrix of the four-dimensional escalator number 141. -/
def escalator4_141 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 142. -/
def escalator4_142 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 143. -/
def escalator4_143 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 144. -/
def escalator4_144 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 145. -/
def escalator4_145 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 146. -/
def escalator4_146 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 147. -/
def escalator4_147 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 148. -/
def escalator4_148 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 149. -/
def escalator4_149 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 150. -/
def escalator4_150 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 151. -/
def escalator4_151 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 152. -/
def escalator4_152 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 153. -/
def escalator4_153 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 154. -/
def escalator4_154 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 8]]

/-- Gram matrix of the four-dimensional escalator number 155. -/
def escalator4_155 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 156. -/
def escalator4_156 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, -1], [0, -1, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 157. -/
def escalator4_157 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 3, 0], [0, -1, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 158. -/
def escalator4_158 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, -1], [0, 0, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 159. -/
def escalator4_159 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 160. -/
def escalator4_160 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 3, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 161. -/
def escalator4_161 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 162. -/
def escalator4_162 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -2], [0, 0, -2, 5]]

/-- Gram matrix of the four-dimensional escalator number 163. -/
def escalator4_163 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 5, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 164. -/
def escalator4_164 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 5, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 165. -/
def escalator4_165 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 5, -1], [0, -1, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 166. -/
def escalator4_166 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -2], [0, 0, -2, 6]]

/-- Gram matrix of the four-dimensional escalator number 167. -/
def escalator4_167 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 168. -/
def escalator4_168 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 169. -/
def escalator4_169 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 170. -/
def escalator4_170 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 171. -/
def escalator4_171 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 5, -1], [0, -1, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 172. -/
def escalator4_172 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, -1], [0, -1, 5, 0], [0, -1, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 173. -/
def escalator4_173 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -2], [0, 0, -2, 7]]

/-- Gram matrix of the four-dimensional escalator number 174. -/
def escalator4_174 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, -1], [0, 0, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 175. -/
def escalator4_175 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 5, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 176. -/
def escalator4_176 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 2, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 177. -/
def escalator4_177 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, -1, 0], [0, -1, 3, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 178. -/
def escalator4_178 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -2], [0, -1, -2, 6]]

/-- Gram matrix of the four-dimensional escalator number 179. -/
def escalator4_179 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -1], [0, -1, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 180. -/
def escalator4_180 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, 0], [0, -1, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 181. -/
def escalator4_181 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 5]]

/-- Gram matrix of the four-dimensional escalator number 182. -/
def escalator4_182 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 6]]

/-- Gram matrix of the four-dimensional escalator number 183. -/
def escalator4_183 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 6]]

/-- Gram matrix of the four-dimensional escalator number 184. -/
def escalator4_184 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 6]]

/-- Gram matrix of the four-dimensional escalator number 185. -/
def escalator4_185 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 7]]

/-- Gram matrix of the four-dimensional escalator number 186. -/
def escalator4_186 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 187. -/
def escalator4_187 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 7]]

/-- Gram matrix of the four-dimensional escalator number 188. -/
def escalator4_188 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -2], [0, -1, -2, 8]]

/-- Gram matrix of the four-dimensional escalator number 189. -/
def escalator4_189 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -2], [0, -1, -2, 9]]

/-- Gram matrix of the four-dimensional escalator number 190. -/
def escalator4_190 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -1], [0, -1, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 191. -/
def escalator4_191 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, 0], [0, -1, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 192. -/
def escalator4_192 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 8]]

/-- Gram matrix of the four-dimensional escalator number 193. -/
def escalator4_193 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 9]]

/-- Gram matrix of the four-dimensional escalator number 194. -/
def escalator4_194 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 9]]

/-- Gram matrix of the four-dimensional escalator number 195. -/
def escalator4_195 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 9]]

/-- Gram matrix of the four-dimensional escalator number 196. -/
def escalator4_196 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 5]]

/-- Gram matrix of the four-dimensional escalator number 197. -/
def escalator4_197 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 8]]

/-- Gram matrix of the four-dimensional escalator number 198. -/
def escalator4_198 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 8]]

/-- Gram matrix of the four-dimensional escalator number 199. -/
def escalator4_199 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -1], [0, -1, -1, 7]]

/-- Gram matrix of the four-dimensional escalator number 200. -/
def escalator4_200 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -2], [0, -1, -2, 10]]

/-- Gram matrix of the four-dimensional escalator number 201. -/
def escalator4_201 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, -1], [0, -1, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 202. -/
def escalator4_202 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 5, 0], [0, -1, 0, 10]]

/-- Gram matrix of the four-dimensional escalator number 203. -/
def escalator4_203 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 5]]

/-- Gram matrix of the four-dimensional escalator number 204. -/
def escalator4_204 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -2], [0, 0, -2, 10]]

/-- Gram matrix of the four-dimensional escalator number 205. -/
def escalator4_205 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, -1], [0, 0, -1, 10]]

/-- Gram matrix of the four-dimensional escalator number 206. -/
def escalator4_206 : List (List ℤ) := [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 5, 0], [0, 0, 0, 10]]

/-- Gram matrices of the 207 four-dimensional escalators of Bhargava's proof, one for each
isometry class. -/
def escalators4 : List (List (List ℤ)) :=
  [escalator4_000, escalator4_001, escalator4_002, escalator4_003, escalator4_004, escalator4_005,
    escalator4_006, escalator4_007, escalator4_008, escalator4_009, escalator4_010, escalator4_011,
    escalator4_012, escalator4_013, escalator4_014, escalator4_015, escalator4_016, escalator4_017,
    escalator4_018, escalator4_019, escalator4_020, escalator4_021, escalator4_022, escalator4_023,
    escalator4_024, escalator4_025, escalator4_026, escalator4_027, escalator4_028, escalator4_029,
    escalator4_030, escalator4_031, escalator4_032, escalator4_033, escalator4_034, escalator4_035,
    escalator4_036, escalator4_037, escalator4_038, escalator4_039, escalator4_040, escalator4_041,
    escalator4_042, escalator4_043, escalator4_044, escalator4_045, escalator4_046, escalator4_047,
    escalator4_048, escalator4_049, escalator4_050, escalator4_051, escalator4_052, escalator4_053,
    escalator4_054, escalator4_055, escalator4_056, escalator4_057, escalator4_058, escalator4_059,
    escalator4_060, escalator4_061, escalator4_062, escalator4_063, escalator4_064, escalator4_065,
    escalator4_066, escalator4_067, escalator4_068, escalator4_069, escalator4_070, escalator4_071,
    escalator4_072, escalator4_073, escalator4_074, escalator4_075, escalator4_076, escalator4_077,
    escalator4_078, escalator4_079, escalator4_080, escalator4_081, escalator4_082, escalator4_083,
    escalator4_084, escalator4_085, escalator4_086, escalator4_087, escalator4_088, escalator4_089,
    escalator4_090, escalator4_091, escalator4_092, escalator4_093, escalator4_094, escalator4_095,
    escalator4_096, escalator4_097, escalator4_098, escalator4_099, escalator4_100, escalator4_101,
    escalator4_102, escalator4_103, escalator4_104, escalator4_105, escalator4_106, escalator4_107,
    escalator4_108, escalator4_109, escalator4_110, escalator4_111, escalator4_112, escalator4_113,
    escalator4_114, escalator4_115, escalator4_116, escalator4_117, escalator4_118, escalator4_119,
    escalator4_120, escalator4_121, escalator4_122, escalator4_123, escalator4_124, escalator4_125,
    escalator4_126, escalator4_127, escalator4_128, escalator4_129, escalator4_130, escalator4_131,
    escalator4_132, escalator4_133, escalator4_134, escalator4_135, escalator4_136, escalator4_137,
    escalator4_138, escalator4_139, escalator4_140, escalator4_141, escalator4_142, escalator4_143,
    escalator4_144, escalator4_145, escalator4_146, escalator4_147, escalator4_148, escalator4_149,
    escalator4_150, escalator4_151, escalator4_152, escalator4_153, escalator4_154, escalator4_155,
    escalator4_156, escalator4_157, escalator4_158, escalator4_159, escalator4_160, escalator4_161,
    escalator4_162, escalator4_163, escalator4_164, escalator4_165, escalator4_166, escalator4_167,
    escalator4_168, escalator4_169, escalator4_170, escalator4_171, escalator4_172, escalator4_173,
    escalator4_174, escalator4_175, escalator4_176, escalator4_177, escalator4_178, escalator4_179,
    escalator4_180, escalator4_181, escalator4_182, escalator4_183, escalator4_184, escalator4_185,
    escalator4_186, escalator4_187, escalator4_188, escalator4_189, escalator4_190, escalator4_191,
    escalator4_192, escalator4_193, escalator4_194, escalator4_195, escalator4_196, escalator4_197,
    escalator4_198, escalator4_199, escalator4_200, escalator4_201, escalator4_202, escalator4_203,
    escalator4_204, escalator4_205, escalator4_206]

/-- Pairs `(j, m)`: the six four-dimensional escalators that, by Bhargava, are not universal,
each with the one positive integer `m` it does not represent. `Univ4Statement` exempts exactly
these values. -/
def exceptional4 : List (ℕ × ℕ) := [(58, 10), (69, 10), (169, 15), (188, 15), (190, 15), (203, 15)]

/-- Indices of the eight four-dimensional escalators that are not covered by a single regular
ternary sublattice and its orthogonal complement; `QuaternaryHard` treats them. -/
def hard4 : List ℕ := [52, 65, 66, 71, 72, 74, 75, 119]

end MathlibExt.NumberTheory.FifteenTheorem
