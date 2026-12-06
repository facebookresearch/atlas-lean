/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.NonicProduct
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductDifference
public import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
public import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations

/-!
# Theta-function lemmas for the order-eighteen Rogers-Ramanujan-Slater relations

Statements from A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103: the modular relations of Theorem 2. The theorem
`ramanujanTheta_eta_quotients` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients`.
The theorem `slaterOrderEighteen_modular_relations` is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations`.

Ramanujan's notation, on the open unit disk `‖q‖ < 1`:
* `f(a, b) = ∑_{n ∈ ℤ} a^{n(n+1)/2} b^{n(n-1)/2}` is `ramanujanThetaRaw a b`;
* `φ(q) = f(q, q)`, `ψ(q) = f(q, q³)`, `f(-q) = f(-q, -q²)`;
* `χ(q) = (-q; q²)_∞` is `qPochhammerInfRaw (-q) (q ^ 2)`.
All raw sums and products converge on the disk (for `f(a, b)`, when `‖ab‖ < 1`), where they
equal the canonical values. Identities with a theta quotient are stated with the denominator
cleared; the cleared factor does not vanish on the disk.
-/

namespace MetaMathlibExt

@[expose] public section

open MetaMathlibExt.QPochhammer

/-- **Relations between the order-eighteen and the nonic Rogers–Ramanujan functions.** Let $q$
be a complex number with $|q| < 1$. Write $(a;q)_\infty = \prod_{n \ge 0} (1 - a q^n)$ and
$f_k = (q^k;q^k)_\infty$, let $f(a,b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$ be
Ramanujan's theta function, and set $P_n = f(-q^{7n},-q^{11n})/f_{6n}$,
$Q_n = f(-q^{5n},-q^{13n})/f_{6n}$, $R_n = f(-q^n,-q^{17n})/f_{6n}$,
$A_n = f(-q^{4n},-q^{5n})/f_{3n}$, $B_n = f(-q^{2n},-q^{7n})/f_{3n}$ and
$C_n = f(-q^n,-q^{8n})/f_{3n}$. Then

$$P_1 Q_1 R_1 = \frac{(q;q^2)_\infty \, f_{18}^3}{(q^3;q^6)_\infty \, f_6^3},$$

$$\frac{P_1 A_2 + q^3 R_1 C_2}{A_1} = \frac{Q_1 A_2 - q^2 R_1 B_2}{B_1} =
\frac{P_1 B_2 - q Q_1 C_2}{C_1} = \frac{f_9^2}{f_6 f_{18}}$$

and

$$\frac{P_1 A_2 + Q_1 B_2 + q^3 R_1 C_2}{A_1} = \frac{Q_1 A_2 - q^2 R_1 B_2 + P_1 C_2}{B_1} =
\frac{R_1 A_2 + P_1 B_2 - q Q_1 C_2}{C_1} = \frac{f_9^2}{f_6 f_{18}} +
\frac{f_3 f_{18}^2}{f_6^2 f_9}.$$

These are the source's relations (21)–(27). Here $P_n$, $Q_n$, $R_n$ are the order-eighteen
functions of Theorem 1 and $A_n$, $B_n$, $C_n$ the nonic Rogers–Ramanujan functions
$A(q) = f(-q^4,-q^5)/f(-q^3)$, $B(q) = f(-q^2,-q^7)/f(-q^3)$, $C(q) = f(-q,-q^8)/f(-q^3)$
evaluated at $q^n$, with $f(-q^3) = f_3$; the first relation reads
$P_1 Q_1 R_1 = \chi(-q) f_{18}^3 / (\chi(-q^3) f_6^3)$ with $\chi(-q) = (q;q^2)_\infty$.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 2, Equations (21)-(27) (`integers-2024-A103-thm-2`). -/
public theorem_wanted slaterOrderEighteen_nonic_relations {q : ℂ} (hq : ‖q‖ < 1) :
    let f : ℕ → ℂ := fun k => qPochhammerInfRaw (q ^ k) (q ^ k)
    let P : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) / f (6 * n)
    let Q : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) / f (6 * n)
    let R : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) / f (6 * n)
    let A : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 4) (-(q ^ n) ^ 5) / f (3 * n)
    let B : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 2) (-(q ^ n) ^ 7) / f (3 * n)
    let C : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 8) / f (3 * n)
    P 1 * Q 1 * R 1 =
        qPochhammerInfRaw q (q ^ 2) * f 18 ^ 3 / (qPochhammerInfRaw (q ^ 3) (q ^ 6) * f 6 ^ 3) ∧
      (P 1 * A 2 + q ^ 3 * R 1 * C 2) / A 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (Q 1 * A 2 - q ^ 2 * R 1 * B 2) / B 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (P 1 * B 2 - q * Q 1 * C 2) / C 1 = f 9 ^ 2 / (f 6 * f 18) ∧
      (P 1 * A 2 + Q 1 * B 2 + q ^ 3 * R 1 * C 2) / A 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) ∧
      (Q 1 * A 2 - q ^ 2 * R 1 * B 2 + P 1 * C 2) / B 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) ∧
      (R 1 * A 2 + P 1 * B 2 - q * Q 1 * C 2) / C 1 =
        f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9)

end

end MetaMathlibExt
