# Week 12 — Replay the certificate with the general compiler and checker

[Course overview](../automated-mechanism-design.md) · Previous: [Week 11](week-11-capstone-algebra.md) · Next: [Week 13](week-13-sensitivity-menus.md)

**Prerequisites.** Weeks 5, 6, 8 and 11.

**Lean prerequisites.** [`checksLPGap`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L39) and [`optimal_of_checks_zero`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L190).

**Objectives.**

1. Feed the week 5 LP for the running example and the week 11 optimum to the checker, primal and dual, without assuming feasibility in advance.
2. Read the dual weights as the algebra of week 11.
3. Show which corrupted inputs are rejected, and why a rejected input can still be IR.

## The instance

Columns are `(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)`.

| row | `A` | `b` |
|---|---|---|
| 1 N⁺(L) | `( 1,  1,  0,  0,  0,  0,  0,  0)` | `1` |
| 2 N⁻(L) | `(−1, −1,  0,  0,  0,  0,  0,  0)` | `−1` |
| 3 N⁺(H) | `( 0,  0,  1,  1,  0,  0,  0,  0)` | `1` |
| 4 N⁻(H) | `( 0,  0, −1, −1,  0,  0,  0,  0)` | `−1` |
| 5 IR(L) | `(−1,  0,  0,  0,  1, −1,  0,  0)` | `0` |
| 6 IR(H) | `( 0,  0, −3,  0,  0,  0,  1, −1)` | `0` |
| 7 IC(H→L) | `( 3,  0, −3,  0, −1,  1,  1, −1)` | `0` |
| 8 IC(L→H) | `(−1,  0,  1,  0,  1, −1, −1,  1)` | `0` |

The objective is `c = (0, 0, 0, 0, 1/2, −1/2, 1/2, −1/2)`.

The candidates are the primal `x* = (0, 1, 1, 0, 0, 0, 3, 0)`, which is the posted price 3, and the dual `y* = (0, 0, 3/2, 0, 1, 0, 1/2, 0)`.

**Reading the dual.** Before scaling by the prior `1/2`, the weights are `2` on IR(L) and `1` on IC(H→L), which is the combination of week 11. The weight `3/2` on N⁺(H) is the upper allocation bound `x_H ≤ 1` times `3/2`.

## Exercises

**12.1 (warm-up: run every check).**

*Answer.*

- Primal: `x* ≥ 0`. `Ax*` is `(1, −1, 1, −1, 0, 0, 0, −2)`, which is at most `b = (1, −1, 1, −1, 0, 0, 0, 0)` entrywise.
- Dual: `y* ≥ 0`. `Aᵀy*`, column by column:
  - `z_Ls`: `−1 + 3/2 = 1/2 ≥ 0`.
  - `z_Lk`: `0 ≥ 0`.
  - `z_Hs`: `3/2 − 3/2 = 0 ≥ 0`.
  - `z_Hk`: `3/2 ≥ 0`.
  - `t_L⁺`: `1 − 1/2 = 1/2 ≥ 1/2`.
  - `t_L⁻`: `−1 + 1/2 = −1/2 ≥ −1/2`.
  - `t_H⁺`: `1/2 ≥ 1/2`.
  - `t_H⁻`: `−1/2 ≥ −1/2`.
- Gap: `b·y* = 3/2` and `c·x* = 3/2`, so the gap is 0.

With `ε = 0` the checker accepts. On the displayed program this is the case `s = 1/2` of a formal characterization of one family of duals: those with zero weight on both `N⁻` rows, parametrized by the incentive weight `s`, which the checker accepts exactly for `s ∈ [1/4, 1/2]`. That family is not every accepted dual. Exercise 12.5 adds the paired normalization shifts; for example `(1, 1, 7/2, 2, 1, 0, 1/2, 0)` is also accepted and optimal. By `optimal_of_checks_zero`, every **real** feasible vector of the displayed program has value at most `3/2`.

That bound is about vectors. Reading it as a bound on mechanisms takes two different routes, which should be kept apart.

- *By hand, for the displayed program:* in a feasible vector the two normalization rows of each type force keep `= 1 − sell`, so the keep columns can be eliminated; what remains is a menu with probabilities in `[0, 1]` and real charges. No formal statement identifies the displayed eight-column vectors with mechanisms.
- *Formally, through the compiled program:* the general compiler of week 5 builds its own program for this instance, with 20 rows and 8 columns. Eight rows are active; the other 12 are identically zero (the two diagonal incentive rows, four forbidden-outcome rows, and the four Bayesian and two interim rows that are switched off). A corresponding, separately indexed certificate is accepted there at zero gap, and three facts give optimality. Primal soundness (week 6) makes the accepted primal a DSIC, ex-post IR mechanism with real probabilities and charges. Weak duality makes the accepted dual's value an upper bound on the value of every feasible real competitor. At zero gap the primal attains that bound, so it is optimal among all such mechanisms. The library states the menu form of the same conclusion: every menu with valid probabilities that is IR and incentive compatible, with real charges, earns at most `3/2`.

**12.2 (falsification: same primal, corrupted dual).** (a) Set the weight on IC(H→L) to 0, so `y = (0, 0, 3/2, 0, 1, 0, 0, 0)`. (b) Instead set the weight on IR(L) to 0, keeping `1/2` on IC(H→L).

*Answer.* (a) The `t_H⁺` column becomes `0 ≥ 1/2`, which is false, so the checker rejects. The primal is still feasible. Only the proposed certificate failed: zeroing a dual coefficient invalidates this particular certificate and proves nothing else about the program. In particular it does not show that the charges are unbounded above. Even with IC(H→L) deleted from the program, IR(H) gives `t_H ≤ 3x_H ≤ 3`. (b) The `t_L⁺` column becomes `0 − 1/2 = −1/2 ≥ 1/2`, which is false, so the checker rejects again. Again the charges stay bounded above: even with low participation deleted, high participation and the low-to-high incentive row give `t_L ≤ t_H + x_L − x_H ≤ 3x_H + x_L − x_H = 2x_H + x_L ≤ 3`. There is no lower bound, with or without these rows: no sale with the same subsidy `K` at both reports (charge `−K`) is feasible for every `K ≥ 0`.

**12.3 (falsification: a rejected IR mechanism).** Submit the primal for `(1, 1; 1, 3)`: `x = (1, 0, 1, 0, 1, 0, 3, 0)`.

*Answer.* Rows 5 and 6 give `−1 + 1 = 0 ≤ 0` and `−3 + 3 = 0 ≤ 0`, so IR holds. Row 7 gives `3 − 1 − 3 + 3 = 2 > 0`, so the checker rejects. The checker's output is only `false`; it does not report a row. Inspecting the rows by hand identifies row 7, IC(H→L), as the one that fails. The rejected mechanism **is** IR. It fails only incentive compatibility, and a rejection does not mean that every property fails.

**12.4 (derivation: no premise of feasibility).** Explain why the replay needs no separate proof that `x*` is a mechanism.

*Answer.* Acceptance includes `x* ≥ 0` and `Ax* ≤ b`. For the general compiler's program these imply the mechanism properties formally: week 6 soundness makes the decoded table a DSIC, ex-post IR mechanism, and the menu form concludes from acceptance alone that the posted price 3 has valid probabilities and is IR and incentive compatible. For the displayed program the same reading goes through the hand elimination of the keep columns described in 12.1. In every case feasibility is a conclusion of the check, not a hypothesis.

A further formal route connects the general compiler to the library's finite revenue program, for the program with all outcomes allowed, zero outside utility, and the DSIC and ex-post IR rows. It gives two separate statements. First, any certificate accepted at any gap budget bounds the weighted revenue of every real ex-post feasible mechanism, including lotteries with irrational probabilities, by its dual value; this is an upper bound only and claims no optimality. Second, a certificate accepted at zero gap is realized as a lottery mechanism of that program, with net charges of either sign, which is ex-post feasible and whose weighted revenue equals the dual value; by the first statement it is therefore a real optimum. The profile weights may be any rationals. The weighted revenue is an expected revenue exactly when the weights are nonnegative and sum to one, and full support is not required. Like the other formal routes, this is a statement about the compiled program, not about the displayed matrix or the hand worksheet of Exercise 12.6.

**12.5 (derivation: why these dual weights, and which others work).** Derive every optimal dual of this LP. Explain why `y*` has weight 1 on IR(L), `1/2` on IC(H→L) and `3/2` on N⁺(H).

*Answer.* Write `U_L = y₁ − y₂` and `U_H = y₃ − y₄`. The `z_Lk` and `z_Hk` columns force `U_L, U_H ≥ 0`, and the objective is `b·y = U_L + U_H`. Each charge appears as `t⁺ − t⁻`, so its two columns together force equalities:

- `t_L`: `y₅ − y₇ + y₈ = 1/2`.
- `t_H`: `y₆ + y₇ − y₈ = 1/2`.

Substituting into the allocation columns gives `U_L ≥ y₅ − 3y₇ + y₈ = 1/2 − 2y₇` and `U_H ≥ 3y₆ + 3y₇ − y₈ = 3/2 + 2y₈`. To minimize, take `y₈ = 0` (the slack row IC(L→H) gets weight 0, as complementary slackness requires) and `y₇ ≥ 1/4`, so that `U_L = 0`. Then `U_H = 3/2`. The optimal duals are exactly the **coordinatewise nonnegative** vectors with `y₇ ∈ [1/4, 1/2]`, `y₆ = 1/2 − y₇`, `y₅ = 1/2 + y₇`, `y₈ = 0`, `y₁ − y₂ = 0` and `y₃ − y₄ = 3/2`. Two different kinds of freedom are present, and they should not be confused.

- **The parameter interval** `y₇ ∈ [1/4, 1/2]` moves weight between the incentive row and the two participation rows. It changes which inequalities the bound is built from.
- **The normalization-pair gauge** `y₁ = y₂ = c` and `y₄ = d`, `y₃ = 3/2 + d` with `c, d ≥ 0`. It exists only because each equality `∑_o z(θ, o) = 1` is written as two inequalities: the columns and the objective see only `y₁ − y₂` and `y₃ − y₄`, so adding the same amount to both coordinates of a pair preserves every column sum and the objective. It preserves feasibility only if both new coordinates remain nonnegative. From `y*`, replacing `(y₁, y₂) = (0, 0)` by `(−1/2, −1/2)` keeps every net and the objective but fails the sign check. Conversely, `(0, 1)` has two nonnegative entries but net `−1`, so it fails the low keep column. In the reduced worksheet of Exercise 12.6 there are no `N⁻` rows and no gauge. The general compiler's 20-row program has a further, different redundancy: its 12 identically zero rows (the diagonal rows IC(L→L) and IC(H→H), the forbidden-outcome rows and the switched-off Bayesian and interim rows) can carry any nonnegative weight. Its optimal duals are therefore the interval, the paired normalization shifts, and arbitrary nonnegative weights on those 12 rows. That set is not the displayed program's set; the two are related by restricting to the active rows, not identified.

Either freedom alone already makes the dual **not unique**.

`y*` is the endpoint `y₇ = 1/2`, `y₆ = 0`. It is the endpoint that uses no IR(H) weight, and so it reproduces the week 11 derivation exactly:

- `(1/2)·[2·IR(L) + 1·IC(H→L)]` gives `(t_L + t_H)/2 ≤ (3x_H − x_L)/2`.
- `(3/2)·(x_H ≤ 1)` gives `≤ 3/2`.
- The unused `−x_L/2` is the reduced cost `1/2` of column `z_Ls`.

At the other endpoint, `y = (0, 0, 3/2, 0, 3/4, 1/4, 1/4, 0)` is also accepted. It proves the same bound from `(1/2)·[(3/2)·IR(L) + (1/2)·IR(H) + (1/2)·IC(H→L)]`.

**12.6 (extension: a reduced hand worksheet).** Drop the keep columns. Keep one allocation column `x_θ` with an upper-bound row `x_θ ≤ 1`, the IR rows and the IC rows. What becomes of `x*` and `y*`?

*Answer.* The columns are `(x_L, x_H, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` and `x* = (0, 1, 0, 0, 3, 0)`. The dual keeps weight 1 on IR(L), `1/2` on IC(H→L) and `3/2` on `x_H ≤ 1`, with 0 elsewhere. The upper-bound row replaces N⁺(H): the rows `0 ≤ x_θ` and `x_θ ≤ 1` are exactly what makes keep `= 1 − x_θ` a valid probability, so the keep column is not needed. The checks are the same as in 12.1 after deleting the keep columns and N⁻ rows, and the value is still `3/2`. Both layouts describe the same menus, because `0 ≤ x ≤ 1` makes keep `= 1 − x` valid. The diagonal incentive rows IC(L→L) and IC(H→H) compare a type with itself; they are the tautology `0 ≤ 0`, and this hand layout without them is the **reduced layout**: six rows (`x_L ≤ 1`, `x_H ≤ 1`, IR(L), IR(H), IC(H→L), IC(L→H)) and six columns. It is checked formally as a literal worksheet, not produced by a compiler: for every nonnegative vector its six rows hold exactly when the menu has valid probabilities and is IR and incentive compatible, eliminating the keep columns gives this worksheet, and the certificate above is accepted. The general compiler's own program for this instance is the 20-row, 8-column program of 12.1.

**12.7 (falsification, reduced layout).**
(a) Submit price 1, `x = (1, 1, 1, 0, 1, 0)`, with `y*`.
(b) Submit `x*` with the dual that puts `−1/2` on `x_L ≤ 1` and `2` on `x_H ≤ 1`, and keeps 1 on IR(L) and `1/2` on IC(H→L).

*Answer.* (a) Every primal row holds, `c·x = 1/2·(1 + 1) = 1` and `b·y* = 3/2`, so the gap is `1/2`. The checker accepts at `ε = 1/2` and rejects at `ε = 0`. The mechanism is feasible but not optimal. (b) Every column passes:

- `x_L`: `−1/2 − 1 + 3/2 = 0 ≥ 0`.
- `x_H`: `2 − 3/2 = 1/2 ≥ 0`.
- The charge columns are as in 12.1.

`b·y = −1/2 + 2 = 3/2`, the true optimum. The checker still rejects at `y ≥ 0`. The number is right, but the argument is not: with a negative weight, the step `y·(Ax) ≤ y·b` of weak duality fails. A certificate is accepted for its reasoning, not for its value.

That this dual covers every column is a fact about the six-column worksheet. In the general compiler's program a negative weight on the low type's upper row alone would violate the keep column `z_Lk`; that program's own negative example instead puts `−1/2` on both normalization rows of the low type, covers every column there, and is rejected for the same reason.

## Independent problem

Repeat the replay for `P(H) = 1/4`. The optimum is price 1, so `x = (1, 0, 1, 0, 1, 0, 1, 0)` with value 1. Find a dual with gap 0.

*Answer key.* The objective is `c = (0, 0, 0, 0, 3/4, −3/4, 1/4, −1/4)`. Use the weights of week 11, Exercise 11.4, at `p = 1/4`: `(1 − p) + p = 1` on IR(L), `p = 1/4` on IC(H→L), and N⁺ weights that close the `z` columns. Take `y = (y₁, 0, y₃, 0, 1, 0, 1/4, 0)`:

- `z_Ls`: `y₁ − 1 + 3/4 ≥ 0`, so `y₁ = 1/4`.
- `z_Hs`: `y₃ − 3/4 ≥ 0`, so `y₃ = 3/4`.
- `t_L⁺`: `1 − 1/4 = 3/4 ≥ 3/4`.
- `t_H⁺`: `1/4 ≥ 1/4`.

`b·y = 1/4 + 3/4 = 1 = c·x`, so the gap is 0.

## Try the capstone in Lean

In an Atlas workspace with the certificate module built, paste this into a new Lean file. It uses the compiler’s 20-row program, not the eight-row display above.

```lean
import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.Economics.TwoValueBuyerCertificate

#eval (checks prior primalThree dualThree 0,
       checks prior primalThree dualNoParticipation 0,
       checks prior primalFull dualThree 0,
       checks quarterPrior primalOne dualQuarter 0)

example (m : Menu) (hq : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) : revenue m ≤ 3 / 2 :=
  revenue_le_of_certificate.2.2.2 m hq hir hic
```

The output is `(true, false, false, true)`. With equal type probabilities, the price-3 certificate passes. Keeping its primal and removing the low participation weight fails; keeping its dual and substituting the full-extraction primal also fails. With high-type probability `1/4`, the price-1 certificate passes. These are four computations. The `example` checks a different claim: **every** IR, incentive-compatible menu with valid sale probabilities and real charges has expected revenue at most `3/2` under the equal prior.

## Boundary

The replay certifies one rational instance. Generality comes from weeks 5–6, not from this example. A minimal importing client should reproduce the evaluation and the theorem applications. Results that exist only in a notebook do not count.

## Formal statements

- Exercise 12.1: [`display_checks_dualAtQ_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L359) (Lean theorem), [`yDSIC`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L78) (Lean definition, local to its test module; reuse needs `import all`), [`accepts_priceThree`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L144) (Lean theorem, local to its test module; reuse needs `import all`), [`priceThree_isOptimal`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L218) (Lean theorem, local to its test module; reuse needs `import all`), [`revenue_le_of_certificate`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L308) (Lean theorem). Note: Displayed program: the checker theorem characterizes the family with zero lower-normalization weights (s = 1/2 is y*); the full optimal dual set adds the paired normalization shifts (Exercise 12.5). Mechanism readings, both through the general compiler (20 rows, 8 columns): its separately indexed certificate (accepts_priceThree, priceThree_isOptimal) and the certificate module menu bound (revenue_le_of_certificate); the displayed-to-mechanism step is by hand.
- Exercise 12.2: [`TwoValueBuyerDuals test, line 418`](../../../DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L418) (kernel-checked test), [`TwoValueBuyerDuals test, line 426`](../../../DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L426) (kernel-checked test), [`TwoValueBuyerDuals test, line 443`](../../../DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L443) (kernel-checked test), [`ex12_2_corrupted_ic`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L146) (Lean theorem), [`dualNoParticipation_rejected`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L436) (Lean theorem), [`subsidyAt`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L331) (Lean definition), [`ex12_2_subsidy`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L337) (Lean theorem), [`ex12_2_no_lower_bound`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L354) (Lean theorem). Note: Displayed program: the two corrupted duals are rejected at the stated columns, and both charges stay bounded above by 3 (there is no lower bound). General compiler: ex12_2_corrupted_ic and dualNoParticipation_rejected. The subsidy menu meets every row of the full program; that it meets the programs with a dropped row follows because it satisfies each inequality separately, not from a theorem about a newly compiled program.
- Exercise 12.3: [`TwoValueBuyerDuals test, line 434`](../../../DomainsTest/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L434) (kernel-checked test), [`fullExtraction_rejected`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L341) (Lean theorem), [`decode_primalFull_individuallyRational`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L352) (Lean theorem). Note: Displayed program: IR rows 0 and 0, incentive row 2, rejected. General compiler: fullExtraction_rejected and decode_primalFull_individuallyRational.
- Exercise 12.4: [`revenue_le_of_certificate`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L308) (Lean theorem), [`isFeasibleRule_decode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L514) (Lean theorem), [`exists_optimal_of_checks_zero`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP/Revenue.lean#L101) (Lean theorem), [`revenue_le_dual_of_checks`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP/Revenue.lean#L152) (Lean theorem). Note: Compiled program only (all outcomes allowed, zero outside utility, DSIC and ex-post IR rows); for the displayed program the reading is the hand elimination of 12.1. revenue_le_dual_of_checks: any accepted certificate, at any gap, bounds the weighted revenue of every real ex-post feasible mechanism by its dual value (upper bound only, no optimality claim). exists_optimal_of_checks_zero: at zero gap, a witness mechanism of the finite revenue program, ex-post feasible with net charges of either sign, whose weighted revenue equals the dual value and is the real optimum. Arbitrary rational weights; expected revenue exactly when the weights are nonnegative and sum to one; no full-support requirement.
- Exercise 12.5: [`isDisplayOptimalDual_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L278) (Lean theorem), [`isDisplayOptimalDual_iff_shift`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L325) (Lean theorem), [`isDisplayOptimalDual_zeroNegNorm_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L307) (Lean theorem), [`display_checks_dualAtQ_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L359) (Lean theorem), [`isCanonicalOptimalDual_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L854) (Lean theorem), [`isCanonicalOptimalDual_iff_decomp`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L889) (Lean theorem), [`isCanonicalOptimalDual_canonical_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L920) (Lean theorem), [`canonical_checks_dualAtQ_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerDuals.lean#L949) (Lean theorem), [`ex12_5_endpoint_half`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L111) (Lean theorem), [`ex12_5_not_unique`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L125) (Lean theorem). Note: Displayed 8-row program: the parameter interval s in [1/4, 1/2] plus the two paired normalization shifts. General compiler (20 rows, 8 columns, 8 active, 12 identically zero): the same plus free nonnegative weights on the 12 zero rows; the zero-N- family with zero weights on those rows is exactly the interval. The two sets are different and are not identified.
- Exercise 12.6: [`ex12_6_reduced_rows`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L175) (Lean theorem), [`ex12_6_keep_elimination`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L197) (Lean theorem), [`ex12_6_reduced_certificate`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L208) (Lean theorem). Note: A literal checked six-row, six-column worksheet, not a compiler: rows exactly express valid probabilities, IR and IC for nonnegative vectors; keep elimination; the certificate. The general compiler program has 20 rows and 8 columns.
- Exercise 12.7: [`ex12_7_reduced_gap`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L215) (Lean theorem), [`ex12_7_reduced_negative`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L224) (Lean theorem), [`primalOne_accepted_half`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L427) (Lean theorem), [`primalOne_rejected`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L388) (Lean theorem), [`dualNegative_covers`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L448) (Lean theorem), [`dualNegative_rejected`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L456) (Lean theorem). Note: Six-column hand worksheet: ex12_7_reduced_gap and ex12_7_reduced_negative (the negative upper multiplier covers every column of that worksheet only). General compiler: primalOne_* and its own negative example dualNegative_* (-1/2 on both normalization rows of the low type).
- Independent problem: [`quarter_certificate_accepted`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L488) (Lean theorem), [`quarter_revenueAt_le_of_certificate`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L495) (Lean theorem).
