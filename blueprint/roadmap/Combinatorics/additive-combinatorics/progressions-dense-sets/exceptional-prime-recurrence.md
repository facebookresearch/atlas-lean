# A conditional induction-step estimate over exceptional prime sets

The induction step assumes a power bound at every shorter length and gives a bound at length $N$.

Fix a finite family $S$ of primes. Its modulus $M\ge2$ is their product with the factor $2$, if present, replaced by $8$. Let $\rho$ be the proportion of good assignments modulo $M$: each directed cycle increment is a nonzero square at every odd prime in $S$ and is $1\pmod 8$ if $2\in S$. Use the tuple size $d$ and exponents $\beta,\tau,\sigma_0$ of the signed functional.

There are $E>0$ and $N_0$ depending only on this fixed setup. For $N\ge N_0$, take a finite family $J$ of primes such that the two families together have no repetitions and contain every prime up to $N$. Each $p\in J$ is coprime to $M$, is at least $64$, meets the mass, conditional-mixing and reflection thresholds as defined in the claimed preprint, Prop. 3.1 (p. 8), as on the signed square-difference functional page, and has exceptional mass $\eta_p\le p^{-4}$. Write $Y_J(n,A)$ for the functional $Z_J(L_{\{0,\ldots,n-1\},J,\lfloor n^\beta\rfloor}\mathbf1_A)$ of the signed square-difference functional page.

Let $0\le a\le1/2$ and $K\ge0$. **Assume** that for every $1\le n<N$ and every square-difference-free $A'\subseteq\{0,\ldots,n-1\}$, one has $Y_J(n,A')\le K n^{-a}$, with the same $J$. Then every square-difference-free $A\subseteq\{0,\ldots,N-1\}$ satisfies

$$
Y_J(N,A)\le E N^{-\sigma_0}+(1+M^2N^{2\tau-1})^d K N^{-a}\,M^{2a}(1-3\rho/4).
$$

This step follows the argument of a 2026 unrefereed preprint. Proposition 9.1 of the manuscript gives a recurrence before any induction hypothesis is applied; the conditional, aggregated estimate above is the statement of `OAI.SquareDifference.source_inductive_step`.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)

## Proof depends on

- [Transfer to a shorter square-step interval](square-step-transfer.md)
- [Cancellation on good residue assignments](good-residue-square-contraction.md)
- Uniform moments of the signed lifts for the large-product tail (Lemma 5.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=44), September 24, 2026, Proposition 9.1, (9.3)–(9.12) (pp. 44–45), and the induction in Theorem 9.2 (pp. 46–47).
- [Conditional induction step, including its prime hypotheses and quantifiers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductiveBounds.lean#L27-L42); [weighted sums and good-event averaging](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductiveBounds.lean#L64-L132).
- [Transfer factor and ceiling bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/TransferRates.lean#L74-L105); [exceptional-prime budgets](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/ExceptionalBudget.lean#L51-L98).
