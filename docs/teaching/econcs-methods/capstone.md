# Week 15: capstone

Part of [Mathematical methods for economics and computation](README.md).

The capstone asks students to reproduce, from a small file that imports only the course's declarations, every kind of evidence the course has produced: a greedy failure certificate, two exact optimality certificates that a checker accepts, a certificate it rejects, a welfare comparison between fractional and integral assignments, and the existence and location of a competitive equilibrium. Then each student writes up one economic application and one boundary case.

## Objectives

- Run a self-contained Lean client and read its output and its axiom report.
- Explain, for each check, which theorem turns a finite computation into a statement about *all* competitors or *all* prices.
- Combine an optimization certificate with an equilibrium existence theorem in one economic story, and say which parts are computed and which are only shown to exist.

## The reproduction client

The client is [docs/teaching/examples/EconCSMethodsCapstone.lean](../examples/EconCSMethodsCapstone.lean). Build each module named in its `import` lines with `lake build`, then run it from the repository root:

```sh
lake env lean docs/teaching/examples/EconCSMethodsCapstone.lean
```

It checks the following claims:

1. **Greedy failure (weeks 1–4).** The scan runs on the manager's family in the order $[c, a, b]$. Its value and the value of the rival pair are printed as `([0], 3, 4)`. The scan keeps only $c$ (element `0`). The separate proof `pairOrSingleton_optimum` establishes that no feasible set weighs more than the pair's $4$.
2. **Two exact acceptance cases (weeks 9 and 11).** `checksLPGap` on the workshop, with $x = (1, 3)$, $y = (1, 1)$ and $\varepsilon = 0$, prints `true`. The triangle's degree-constrained matching program is certified at its exact optimum $\tfrac32$, and its best matching at exactly $1$, by theorem-valued assertions.
3. **A rejected certificate (week 9).** The same call with the false price $y = (1, 0)$ prints `false`.
4. **Equilibrium (week 14).** The interior economy clears at $(\tfrac12, \tfrac12)$. The client also checks that $(1,0)$ is the only free-disposal equilibrium price of `E2`, but no normalized price clears both its markets.
5. **Axiom report.** `#print axioms` for the greedy optimum, both triangle optima, the real welfare bound and the equilibrium certificate lists only `propext`, `Classical.choice` and `Quot.sound`.

A printed `true` is an execution result. Separately, `pricesCertify` proves in the kernel that the same Boolean equals `true`. Applying `optimal_of_checks_zero` to that proof, not to the printed output, gives the bound on every real competitor.

## Worked solution: what each line proves

| Line | Computation | Theorem that generalizes it | Conclusion |
|---|---|---|---|
| Greedy | scan $[c, a, b]$, values of five feasible sets | `greedyOptimal_iff_exists_matroid` | the manager's family is not a matroid |
| Workshop accepted | finite rational sign, constraint and gap checks | `optimal_of_checks_zero` | no real production plan earns more than $9$; the prices $(1, 1)$ are optimal |
| Workshop rejected | both dual column bounds fail; the gap is $-5$ | `checksLPGap_eq_true_iff` | the prices undervalue both chairs and tables, so the claimed upper bound is invalid |
| Triangle | $\tfrac32$ attained by halves, bounded by the summed degree constraints | weak duality, and Edmonds' theorem for the matching side | fractional optimum $\tfrac32$, integral optimum $1$ |
| Equilibrium | excess demand $z(p) = 2(\tfrac12 - p_0)(p_1, -p_0)$ | `ExchangeEconomy.exists_isFreeDisposalEquilibrium` and `exists_excessDemand_eq_zero` | an equilibrium exists; by direct computation it is $(\tfrac12, \tfrac12)$ and clears exactly |

The client also proves that a zero-gap rational certificate exists for $\max x$ subject to $2x\le1$ and $x\ge0$, starting from the feasible point $0$ and the upper bound $1/2$. It does not run an optimizer.

The client also verifies the week-10 midpoint value and nonintegrality. For the general comparison, `exists_perm_assignmentValue_le` applied to the $2 \times 2$ valuation $\begin{pmatrix} 3 & 1 \\ 2 & 4 \end{pmatrix}$ and the even split gives a permutation with welfare at least $5$; `isGreatest_welfare` identifies the best as $7$.

The final source-form examples use the transpose to apply weak and strong duality with the minimization primal of Williamson–Shmoys, Appendix A, Theorems A.1–A.2. For A.2 the client compares an arbitrary optimal pair with an attained equal-objective pair; optimality is not silently identified with objective equality.

## Project

Choose one economic setting, for example allocating shifts to workers, pricing two resources, or allocating seats in a course. Submit:

1. **A model** as a linear program in the convention of weeks 7–9, with every variable and constraint interpreted.
2. **An optimal pair** $(x, y)$ in exact rationals, accepted by `checksLPGap` at $\varepsilon = 0$, and a sentence interpreting each positive price and each binding constraint through complementary slackness.
3. **A rejected certificate**: perturb one price so that one named check fails, and say which.
4. **A boundary case** for one theorem of the course: an instance satisfying every hypothesis but one and violating the conclusion, with the failed hypothesis named.
5. **An equilibrium question** about the same setting: either a two-good exchange economy in demand form for which you verify continuity and budget exhaustion and locate the free-disposal equilibria, or a two-player game whose mixed equilibrium you compute.
6. **A scope paragraph**: which of your claims are kernel-checked, which are computed by hand, and which statements (running times, algorithms, rectangular assignment, general polytopes) your evidence does not support.

**Rubric.** Model 15%, certificate and interpretation 25%, rejected certificate 10%, boundary case 20%, equilibrium 20%, scope paragraph 10%.

## Warm-up

Before writing the project, predict the client's output if the workshop's wood supply changes from $5$ to $6$ while the plan and prices stay $x = (1, 3)$, $y = (1, 1)$.

**Solution.** Now $b = (4, 6)$. The checks $x \ge 0$, $y \ge 0$, $A^{\mathsf T} y \ge c$ and $Ax = (4, 5) \le (4, 6)$ pass, but the gap is $b \cdot y - c \cdot x = 10 - 9 = 1$, so the check "gap $\le 0$" fails and the output is `false`. Complementary slackness explains why: wood now has slack $1$ but a positive price. In fact $x = (1, 3)$ is no longer optimal. The plan $x' = (2, 2)$ has $Ax' = (4, 6) \le (4, 6)$ and earns $10$, and $y = (1, 1)$, still dual feasible, has value $b \cdot y = 10$; so the pair $(x', y)$ is accepted at $\varepsilon = 0$ and the new optimum is $10$.

## Transfer

Extend the client with a third certificate for the square assignment problem: write the $2 \times 2$ assignment linear program in the convention of weeks 7–9 (four variables, four equality constraints written as eight inequalities) and give a dual vector that certifies welfare $7$.

**Solution.** Variables $X_{11}, X_{12}, X_{21}, X_{22} \ge 0$; for each agent $i$, $X_{i1} + X_{i2} \le 1$ and $-X_{i1} - X_{i2} \le -1$; for each job $j$, $X_{1j} + X_{2j} \le 1$ and $-X_{1j} - X_{2j} \le -1$; objective $3X_{11} + X_{12} + 2X_{21} + 4X_{22}$. A dual for equality constraints is a free price per agent, $u_i$, and per job, $p_j$, with $u_i + p_j \ge v_{ij}$; each free price is the difference of the two nonnegative prices of its pair of inequalities. Take $u = (3, 4)$ and $p = (0, 0)$: $u_1 + p_1 = 3 \ge 3$, $u_1 + p_2 = 3 \ge 1$, $u_2 + p_1 = 4 \ge 2$, $u_2 + p_2 = 4 \ge 4$, with value $u_1 + u_2 + p_1 + p_2 = 7$, equal to the identity's welfare. So the identity is optimal. In the checker's form, the nonnegative dual vector has the entries $3$ and $0$ for agent $1$'s pair, $4$ and $0$ for agent $2$'s, and $0$ for every job inequality, and the checker accepts at $\varepsilon = 0$.
