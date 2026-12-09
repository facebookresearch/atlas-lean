# Power decay of the maximal signed functional

Fix a finite family of distinct small primes with modulus $M\ge2$ as in the weighted induction step. There are constants $a_0>0$ and $C_0\ge1$ such that for every $N\ge1$, every prime family $J$ satisfying that step's prime hypotheses at $N$, and every square-difference-free $A\subseteq\{0,\ldots,N-1\}$,

$$
Y_J(N,A)\le C_0 N^{-a_0}.
$$

In particular the same bound holds for the maximum over $A$. The constants may depend on the fixed small primes but not on $N$, $J$, or $A$. This is a bound on the functional itself; it uses no density lower bound.

To choose an exponent, fix the good-residue proportion $\rho>0$ first. At $a=0$ the coefficient $M^{2a}(1-3\rho/4)$ is strictly below one. By continuity there exists $a_0$ with $0<a_0<\sigma_0$, $2a_0\le1$, and $\theta=M^{2a_0}(1-3\rho/4)<1$. No particular value of $a_0$ is asserted.

The ceiling factor $(1+M^2 N^{2\tau-1})^d$ tends to one, and $E N^{a_0-\sigma_0}$ tends to zero. Choose a threshold at which both errors fit in the gap $1-\theta$. Enlarge $C_0$ to cover the finite initial range, including $N=1$. Strong induction then supplies the hypothesis at every smaller positive length: the prime family at $N$ still covers every prime required at $n<N$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- The small modulus and the prime hypotheses at length $N$ (`SourcePrimeHyp`).

## Proof depends on

- [The weighted recurrence over exceptional prime sets](exceptional-prime-recurrence.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)
- The uniform bound on the finite initial range.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=46), September 24, 2026, Theorem 9.2 and its strong induction (pp. 46–47).
- [Existence of an exponent with a strict contraction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductionParameters.lean#L52-L62); [uniform decay for all positive lengths](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformInduction.lean#L28-L84).
- [Prime hypotheses and their restriction to shorter lengths](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/PrimeSetup.lean#L11-L24); [finite initial range](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformBase.lean#L31-L56).
