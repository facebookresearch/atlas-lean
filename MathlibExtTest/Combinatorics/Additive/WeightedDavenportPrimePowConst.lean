/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedDavenportPrimePowConst

namespace MetaMathlibExt

/-- The weight bound for $p=3$, $e=a=1$ is $1$, which divides $3$.
The general divisible-case formula gives $1+2(3-1)=5$. -/
example : weightedDavenport {1} (Fin 2 → ZMod 3) = 5 := by
  exact (weightedDavenport_pi_zmod_prime_pow_of_dvd 3 2 1 (by decide) (by decide)
    (fun _ => 1) monotone_const (by decide) (by decide) {1}
    (by decide) (by decide) (by decide)).trans (by decide)

/-- The weight bound for $p=2$, $e=4$, $a=2$ is $5$, and $16$ leaves remainder $1$.
The general non-divisible-case formula gives $1+2(\lceil 16/5\rceil-1)=7$. -/
example : weightedDavenport {4, 5} (Fin 2 → ZMod 16) = 7 := by
  exact (weightedDavenport_pi_zmod_prime_pow_of_not_dvd 2 2 2 Nat.prime_two (by decide)
    (fun _ => 4) monotone_const (by decide) (by decide) {4, 5}
    (by decide) (by decide) (by decide) (by decide)).trans (by decide)

/-- The equal-exponent theorem gives the same divisible-case threshold. -/
example : weightedDavenport {1} (Fin 2 → ZMod 3) = 5 :=
  (weightedDavenport_pi_zmod_prime_pow_const 3 1 1 2 (by decide) (by decide) (by decide)
    (by decide) {1} (by decide) (by decide)).trans (by decide)

/-- The equal-exponent theorem allows both the required weight and the interval endpoint. -/
example : weightedDavenport {4, 5} (Fin 2 → ZMod 16) = 7 :=
  (weightedDavenport_pi_zmod_prime_pow_const 2 4 2 2 Nat.prime_two (by decide) (by decide)
    (by decide) {4, 5} (by decide) (by decide)).trans (by decide)

end MetaMathlibExt
