# Near-maximum circuit lower bound for exponential time with a prMA oracle

Exponential time with smart queries to a promise-MA oracle and one bit of advice contains a function that requires circuits of size $2^n/n$, a near-maximum bound far beyond the half-exponential bounds known before for Merlin–Arthur-type classes.

With $\mathsf{prMA}$ and smart oracle access as defined for the smart $\mathsf{prMA}$ range-avoidance algorithm, let $\mathsf{smart}\text{-}\mathsf{E}^{\mathsf{prMA}}/1$ be the class of languages decided in time $2^{O(n)}$ by a deterministic oracle machine with one advice bit that, under the correct advice, queries a $\mathsf{prMA}$ oracle only on strings satisfying its promise. A function $f:\mathbb{N}\to\mathbb{N}$ is *nice* if some deterministic algorithm computes $f(n)$ from $n$ in time $\mathrm{polylog}(n,f(n))$. Then:

1. $\mathsf{smart}\text{-}\mathsf{E}^{\mathsf{prMA}}/1\not\subseteq\mathrm{SIZE}[2^n/n]$; in particular some function in $\mathsf{E}^{\mathsf{prMA}}/1$ requires circuits of size $\Omega(2^n/n)$.
2. For constants $\delta_1,\delta_2>0$ with $\delta_1+2\delta_2<1$, some $L\in\mathsf{smart}\text{-}\mathsf{E}^{\mathsf{prMA}}/1$ cannot be $(1/2+2^{-\delta_2 n})$-approximated by circuits of size $2^{\delta_1 n}$.
3. For every constant $k\ge 1$ and nice function $\alpha(n)\ge\omega(1)$, $\mathsf{smart}\text{-}\mathsf{E}^{\mathsf{prMA}}/1\not\subseteq\mathsf{TIME}[2^{kn}]/_{2^n-\alpha(n)}$.

By contrast, for a nice $f$ with $f(f(n^c)^c)=2^{o(n)}$ for every constant $c\ge 1$, the bound $\mathsf{E}^{\mathsf{prMA}}\not\subseteq\mathrm{SIZE}[f(n)]$ has a relativizing proof from the Karp–Lipton-type collapse of Chakaravarthy and Roy, but that argument stops at half-exponential size.

## Expansion

Run the smart $\mathsf{FP}^{\mathsf{prMA}}/1$ range-avoidance algorithm on the truth-table generator that maps an $n$-bit description of a circuit on $k+1$ inputs ($n=2^k$) to its $2n$-bit truth table. On infinitely many $k$ it outputs, in time $\mathrm{poly}(2^k)$, a truth table of length $2^{k+1}$ with no circuit of size $0.1\cdot 2^k/k$, which decides a language with the $\Omega(2^n/n)$ lower bound (Theorems 1.1 and 4.3). Combining this with Korten's reduction solves range avoidance for all circuits (Theorems 1.2 and 4.5, on [Smart prMA algorithm with one advice bit for range avoidance](smart-prma-algorithm-for-range-avoidance.md)), and the sharper $2^n/n$ bound of item 1, like items 2 and 3, then follows by direct reductions to range avoidance (Corollary 4.6). The method extends the iterative win-win paradigm introduced for the [polynomial-time pseudodeterministic construction of primes](../../../randomized-counting-and-interactive-complexity/probabilistic-complexity-classes/bounded-error-probabilistic-classes-rp-and-bpp/pseudodeterministic-algorithms/polynomial-time-pseudodeterministic-primes.md).

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../../structural-complexity/meta-complexity/minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [The class MA (Merlin–Arthur)](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-04/ma.md)
- [Deterministic time classes on multi-tape machines](../../../structural-complexity/time-and-space-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Smart prMA algorithm with one advice bit for range avoidance](smart-prma-algorithm-for-range-avoidance.md)

## Proof depends on

- [Korten: solving Avoid yields hard truth tables](../../boolean-circuits-and-parallel-classes/range-avoidance-and-near-maximum-lower-bounds/korten-avoid-to-hard-truth-table.md)

## Sources

- Hanlin Ren and Ryan Williams, "Near-Maximum Circuit Lower Bounds for Exponential Time with Merlin-Arthur Queries", *IEEE Symposium on Foundations of Computer Science (FOCS)*, 2026, arXiv:2607.09963v1 (Theorems 1.1, 1.2, 4.3 and 4.5, Corollary 4.6, Theorem A.1).
