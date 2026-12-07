# Week 5 — Compile DSIC and ex-post IR to a linear program

[Course overview](../automated-mechanism-design.md) · Previous: [Week 4](week-04-representation.md) · Next: [Week 6](week-06-lp-correctness.md)

**Prerequisites.** Weeks 1–4 and the standard form "maximize `c·x` subject to `Ax ≤ b`, `x ≥ 0`".

**Lean prerequisites.** The checker of week 8, [`checksLPGap`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L39), uses exactly this standard form. Equalities must be written as two inequalities.

**Objectives.**

1. Generate every column and row of the design LP from a finite instance.
2. Prove that each row's dot product with a coordinate vector computes the intended semantic quantity.
3. Detect the two classic compiler bugs: a reversed sign and a deviation evaluated at the reported type.

## Lesson: the compiler

**Columns.** There is one column `z(r, o)` for each profile `r` and outcome `o`, and one column each for `t_i⁺(r)` and `t_i⁻(r)`, for each agent `i` and profile `r`. That makes `|R||O| + 2|N||R|` columns.

**Rows** (each of the form `≤`):

| family | for each | row |
|---|---|---|
| N⁺ | `r` | `∑_o z(r, o) ≤ 1` |
| N⁻ | `r` | `−∑_o z(r, o) ≤ −1` |
| F | `r`, `o ∉ A(r)` | `z(r, o) ≤ 0` |
| IR | `i, r` | `−∑_o v_i(r_i, o) z(r, o) + t_i⁺(r) − t_i⁻(r) ≤ 0` |
| IC | `i, r`, `a ≠ r_i`, `r' = (a, r_{−i})` | `∑_o v_i(r_i, o) z(r', o) − t_i⁺(r') + t_i⁻(r') − ∑_o v_i(r_i, o) z(r, o) + t_i⁺(r) − t_i⁻(r) ≤ 0` |

**Objective.** The coefficient of `z(r, o)` is `π(r) g(r, o)`, the coefficient of `t_i⁺(r)` is `π(r) w_i(r)`, and the coefficient of `t_i⁻(r)` is `−π(r) w_i(r)`.

The compiler takes these objective coefficients as **data**: one weight per `(r, o)` and one per `(r, i)`. For an *expected* score, the prior must already be multiplied in, as above. A weight that omits `π(r)` optimizes an unweighted sum over profiles, which is a different objective (Exercise 5.5). The compiler itself needs neither `∑_r π(r) = 1` nor full support. Normalization of the prior matters only for reading the value as an expectation and for the Bayesian rows of week 6. A nonzero outside option `ū_i(θ_i)` changes only the right-hand side of the IR row, to `−ū_i(r_i)`.

Both IC terms use `v_i(r_i, ·)`, the **true** type. The case `a = r_i` would give the row `0 ≤ 0`, so it is omitted. For one agent, the LP in the proof of [CS, Theorem 5] has the same probability and incentive constraints, but no participation rows and no forbidden outcomes, and it uses one signed payment per type where this compiler splits each charge into two nonnegative parts.

**Coefficient lemma.** For every row `k` and every coordinate vector `x`, `(Ax)_k` equals the semantic expression named in the table when evaluated on `decode(x)`. For example, for IR the expression is `−U_i(r_i; r)`. Also `c·x = S(decode x)`. *Proof:* expand the dot product. Each entry of `A` and `c` is a value, a prior weight or `±1`, placed in the column of the coordinate it multiplies. The same formulas define `A, b, c` over `ℚ` when the data are rational and over `ℝ` in general. Casting rational data to `ℝ` commutes with the dot product.

## Exercises

**5.1 (warm-up: the running example).** Write all eight columns and eight rows for one buyer, `T = {L, H}`, values `1` and `3`, uniform prior and revenue objective.

*Answer.* The columns are `(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)`, where `s` is sell and `k` is keep. The rows and right-hand sides are:

1. N⁺ for L: `z_Ls + z_Lk ≤ 1`.
2. N⁻ for L: `−z_Ls − z_Lk ≤ −1`.
3. N⁺ for H: `z_Hs + z_Hk ≤ 1`.
4. N⁻ for H: `−z_Hs − z_Hk ≤ −1`.
5. IR for L: `−z_Ls + t_L⁺ − t_L⁻ ≤ 0`.
6. IR for H: `−3z_Hs + t_H⁺ − t_H⁻ ≤ 0`.
7. IC for `H → L`: `3z_Ls − t_L⁺ + t_L⁻ − 3z_Hs + t_H⁺ − t_H⁻ ≤ 0`.
8. IC for `L → H`: `z_Hs − t_H⁺ + t_H⁻ − z_Ls + t_L⁺ − t_L⁻ ≤ 0`.

The objective is `c = (0, 0, 0, 0, 1/2, −1/2, 1/2, −1/2)`. Week 12 certifies this exact LP.

**5.2 (derivation).** Prove the coefficient lemma for row 7.

*Answer.* Row 7 times `x` is `(3z_Ls − (t_L⁺ − t_L⁻)) − (3z_Hs − (t_H⁺ − t_H⁻)) = U(H; L) − U(H; H)`, the gain of `H` from reporting `L`. The keep columns have coefficient 0 because `v(·, keep) = 0`.

**5.3 (falsification: two compiler bugs).** Take the table `(x_L, t_L; x_H, t_H) = (1, 0; 1, 2)`.
(a) Bug 1: row 7 evaluates the deviation at the *reported* type, `1·z_Ls − t_L − (3z_Hs − t_H) ≤ 0`.
(b) Bug 2: the charge sign is reversed, `3z_Ls + t_L − (3z_Hs + t_H) ≤ 0`.
Show that the correct row 7 rejects the table and that each buggy row accepts it.

*Answer.* Correct row: `3 − 0 − (3 − 2) = 2 > 0`, so it rejects. Indeed `H` gains 2 by reporting `L`. Bug 1: `1 − 0 − (3 − 2) = 0 ≤ 0`, so it accepts. Bug 2: `3 + 0 − (3 + 2) = −2 ≤ 0`, so it accepts. Each bug certifies a manipulable mechanism.

**5.4 (derivation: sizes).** Count the columns and rows for two buyers with types `{1, 3}`, outcomes `{to 1, to 2, keep}`, no forbidden outcomes, DSIC and ex-post IR.

*Answer.* `|R| = 4` and `|O| = 3`. Columns: `12 + 2·2·4 = 28`. Rows: N⁺ and N⁻ give `2·4 = 8`, IR gives `2·4 = 8`, and IC gives, for each agent, `4` profiles times `1` alternative report, `8` in all. The total is `24` **active** rows. A compiler that indexes every family for every requirement set has more row indices: here `4 + 4` normalization, `12` forbidden-outcome, `16` deviation (including the `8` diagonal ones), `8` ex-post IR, `8` Bayesian deviation and `4` interim rows, `56` in all. With every outcome allowed and only DSIC and ex-post IR selected, the other `32` are zero rows with right-hand side `0`, so they constrain nothing.

**5.5 (falsification: drop the prior from the objective).** Take the running example with `P(H) = 1/4`. Use the charge weights `w = 1` *without* multiplying by `π`, so the objective is `t_L + t_H`. Which posted price does the LP prefer, and what is its expected revenue?

*Answer.* The unweighted objective gives price 3 the value `0 + 3 = 3` and price 1 the value `1 + 1 = 2`, so it prefers price 3. The expected revenues are `(1/4)·3 = 3/4` for price 3 and `1` for price 1 (week 11, Exercise 11.3). The unweighted LP picks the mechanism with lower expected revenue. The correct coefficients are `π(L) = 3/4` on `t_L` and `π(H) = 1/4` on `t_H`.

## Independent problem

Write the Bayesian IC row `(i, s → a)` for the LP of week 6. It is a single row whose coefficients are prior weights times values.

*Answer key.* `∑_{r ∈ F_i(s)} π(r) [∑_o v_i(s, o) z(r', o) − t_i⁺(r') + t_i⁻(r') − ∑_o v_i(s, o) z(r, o) + t_i⁺(r) − t_i⁻(r)] ≤ 0`, with `r' = (a, r_{−i})`. Collect terms column by column. A column at a profile `r'` with `r'_i = a` can receive weight even when `m_i(a) = 0`.

## Boundary

The compiler is stated for finite, explicit, private-value tables. The soundness argument in week 6 uses only LP feasibility of the coordinates. It assumes in advance neither that a table is a mechanism nor that a candidate is feasible.

## Formal statements

- Lesson: [`Instance`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L98) (Lean structure), [`rowCoeff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L305) (Lean definition), [`rhs`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L328) (Lean definition), [`objectiveCoeff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L299) (Lean definition), [`matrix_mulVec_apply`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L382) (Lean theorem), [`objectiveCoeff_dotProduct`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L375) (Lean theorem), [`matrix_map`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L655) (Lean theorem).
- Exercise 5.1: [`ex5_1`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L231) (Lean theorem). Note: Each of the eight lesson rows equals the compiler row coefficientwise; rhs and objective too.
- Exercise 5.2: [`rowCoeff_dotProduct_dsic`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L404) (Lean theorem).
- Exercise 5.3: [`ex5_3`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L253) (Lean theorem). Note: Both bugs on the lesson table (1,0;1,2).
- Exercise 5.4: [`ex5_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L268) (Lean theorem), [`ex5_4_zero_rows`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L194) (Lean theorem), [`ex5_4_family_counts`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L201) (Lean theorem).
- Exercise 5.5: [`ex5_5_prior_in_objective`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L78) (Lean theorem).
- Independent problem: [`rowCoeff_dotProduct_bic`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L419) (Lean theorem), [`bic_ruleOfRows_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L155) (Lean theorem). Note: The compiler row for (i, s -> a) evaluates to the prior-weighted fiber sum; the semantic predicate on tables is exactly these rows.
