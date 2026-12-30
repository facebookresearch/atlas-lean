# Adjunction between contract composition and quotient

Let $C$ be a system specification, $C_1$ the specification of a given component and $C_2$ a candidate specification for the missing component. Assume all three are saturated contracts over the same behaviour space $B$.

The composite refines the system specification exactly when the candidate refines the quotient:

$$
C_2\parallel C_1\le C\quad\Longleftrightarrow\quad C_2\le C/C_1.
$$

## Depends on

- [Saturation of a behaviour contract](contract-saturation.md)
- [Refinement of saturated contracts](contract-refinement.md)
- [Parallel composition of saturated contracts](contract-composition.md)
- [Quotient of saturated contracts](contract-quotient.md)

## Proof depends on

- [Contract completion by refinement](contract-completion-refinement.md)
- [Three inclusion tests for contract completion](contract-completion-inclusions.md)

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, §3.2.1, equation (3.1) and Theorem 3.2.5 (pp. 24–26); §§3.3.2–3.3.3 (pp. 32–34, second derivation via Lemmas 3.3.3–3.3.4) and §3.4 (p. 34, missing component).
