# Boolean quadratic systems with large coefficients in low-degree certificates

**Theorem (Raghavendra–Weitz, Theorem 2).** There is a family of systems of quadratic equations on $N$ variables, including $x_j^2-x_j=0$ for every variable, and an objective polynomial with a degree-two [sum-of-squares certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). Nevertheless every certificate in the theorem’s low-degree range has a large coefficient. With $N$ denoting the paper’s variable count $n$, its displayed range is $d\le\sqrt N$ and its displayed lower bound on the maximum absolute coefficient is $\Omega(N^{-d}2^{\exp(\sqrt N)})$. Coefficients are measured in the usual monomial basis. This is a square-root-scale degree obstruction, not a proof-search time bound.

## Depends on

- [Sum-of-squares certificates, their equality multipliers, and total degree](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). The only Boolean axioms here are the explicitly listed equations.

## Proof depends on

- The repeated-squaring degree-two certificate in §5.1, display $(*)$, and the Boolean block substitution in §5.2.
- The linear-degree Boolean knapsack pseudoexpectation, its product across blocks, and the bound it gives on every low-degree multiple of the terminal equality. Section 5.2 uses an asymptotic knapsack degree bound. The implicit constants and the block count must be reconciled before treating the printed range as an exact cutoff for a particular parametrized instance.

## Expansion

**Derived here.** Specialize the construction to $n$ blocks of $2n$ variables $w_{ij}$, so that $N=2n^2$. Write $Y_i=\sum_{j=1}^{2n}w_{ij}-n$. Impose $w_{ij}^2-w_{ij}=0$, $Y_i^2-Y_{i+1}=0$ for $i<n$, and $Y_n^2=0$, with no inequalities. Fix the objective $r=1/4-Y_1$. Here $n$ is the **block count**, not $N$ in the theorem above.

For some absolute $c>0$, all sufficiently large $n$ and $2\le d\le cn$, the proof gives a coefficient in the multiplier of $Y_n^2$ of absolute value at least

$$\frac{2^{2^n-2}}{\binom{N+d-2}{d-2}}.$$

Indeed, use the block knapsack functionals at $\rho_i=(1/2)^{2^{i-1}}$, where the prescribed sum is $n+\rho_i$ (or $n-\rho_i$ after bit complementation). Their product is positive on the permitted squares and annihilates bounded-degree multiples of the Boolean and chain equations except the terminal one; it sends $r$ to $-1/4$. Its moment matrix is a principal submatrix of the tensor product of the block moment matrices. It sends a monomial $mY_n^2$ to $2^{-2^n}$ times its value on $m$, of absolute value at most one by Cauchy–Schwarz and Boolean reduction. The multiplier has degree at most $d-2$, hence at most $\binom{N+d-2}{d-2}$ monomials. This exact count replaces the paper’s coarse bound. For a reduced rational coefficient it forces at least $2^n-2-\log_2\binom{N+d-2}{d-2}$ bits in the numerator; no finite exact encoding of all reals is assumed.

There is also an explicit degree-two witness at this specialization. Choose $a,b_i>0$ with $a^2=1/(4n)$ and $b_i^2=n^{2^i-1}$. Expanding $\sum_i(a-b_iY_i)^2$ gives $r+\sum_{i<n}b_i^2(Y_i^2-Y_{i+1})+b_n^2Y_n^2$. This witness, sharpened count and rational consequence belong to the specialization, not to the displayed statement of Theorem 2.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Theorem 2, p. 80:3, and §§5.1–5.2, pp. 80:10–11. Section 5.2 uses $n$ blocks of $2k$ bits and then takes $k=n$; hence the total number of variables here is $2n^2$. The expansion retains the unspecified constant from the knapsack estimate and does not identify it with the coefficient of $\sqrt N$ in the printed headline.
- [Barak and Steurer, *Integrality Gap for the Knapsack Problem*](https://www.sumofsquares.org/public/lec-lowerbound-knapsack.pdf), Theorem 1: for a sum $s\le m/2$ on $m$ bits the pseudoexpectation has degree $\Omega(s)$. The coefficient argument uses this theorem, not a numerical value of its implicit constant.
