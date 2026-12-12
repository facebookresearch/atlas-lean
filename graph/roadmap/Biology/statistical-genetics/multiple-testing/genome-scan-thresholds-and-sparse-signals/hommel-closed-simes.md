# Hommel's closed Simes procedure

Closed testing with Simes local tests yields Hommel's procedure, which controls the familywise error rate whenever the Simes inequality holds and rejects every hypothesis that Hochberg's procedure rejects.

Let $p_1,\dots,p_m$ be p-values with the Simes inequality valid for every subset of true nulls, let $\alpha\in(0,1)$, and let $j^\ast$ be the largest $j\in\{1,\dots,m\}$ such that $p_{(m-j+k)}>k\alpha/j$ for all $k=1,\dots,j$ (if no such $j$ exists, all hypotheses are rejected).

**Theorem (Hommel, 1988).** Under the hypotheses above the closed testing procedure with Simes local tests rejects exactly

$$
\Bigl\{H_i:\ p_i\le\frac{\alpha}{j^\ast}\Bigr\},
$$

it controls the familywise error rate at $\alpha$, and it weakly dominates Hochberg's step-up procedure: every hypothesis rejected by Hochberg's procedure is rejected.

## Depends on

None.

## Proof depends on

- [The closed testing principle](../../../../Probability/hypothesis-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [Simes' inequality and global test](simes-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Simes local tests on all intersections.
2. Shortcut for the closed procedure.
3. FWER control and dominance over Hochberg.

## Sources

- [G. Hommel, *A stagewise rejective multiple test procedure based on a modified Bonferroni test*, Biometrika 75 (1988), 383-386](https://doi.org/10.1093/biomet/75.2.383)
