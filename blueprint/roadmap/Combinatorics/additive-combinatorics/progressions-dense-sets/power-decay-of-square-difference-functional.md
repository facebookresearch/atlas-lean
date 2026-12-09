# Power decay of the diagonal functional $Y_J$

Fix a finite family of distinct primes with modulus $M\ge2$ as in [A conditional induction-step estimate over exceptional prime sets](exceptional-prime-recurrence.md). There are constants $a_0>0$ and $C_0\ge1$ such that for every $N\ge1$, every prime family $J$ satisfying that step's prime hypotheses at $N$, and every square-difference-free $A\subseteq\{0,\ldots,N-1\}$,

$$
Y_J(N,A)\le C_0 N^{-a_0}.
$$

The constants may depend on the fixed primes but not on $N$, $J$, or $A$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [A conditional induction-step estimate over exceptional prime sets](exceptional-prime-recurrence.md), for the modulus $M$ and the prime hypotheses at length $N$.

## Proof depends on

- [A conditional induction-step estimate over exceptional prime sets](exceptional-prime-recurrence.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)
- The uniform bound on the finite initial range.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=46), September 24, 2026, Theorem 9.2 and its strong induction (pp. 46–47).
- [Existence of an exponent with a strict contraction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductionParameters.lean#L52-L62); [uniform decay for all positive lengths](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformInduction.lean#L28-L84).
- [Prime hypotheses and their restriction to shorter lengths](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/PrimeSetup.lean#L11-L24); [finite initial range](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformBase.lean#L31-L56).
