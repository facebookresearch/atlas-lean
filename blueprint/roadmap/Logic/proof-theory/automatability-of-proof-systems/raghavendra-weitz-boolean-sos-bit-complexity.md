# Boolean quadratic systems with large coefficients in low-degree certificates

For each positive integer $n$, put $N=2n^2$ and take $n$ blocks of $2n$ variables $w_{ij}$. Write $Y_i=\sum_{j=1}^{2n}w_{ij}-n$. Impose the Boolean equations $w_{ij}^2-w_{ij}=0$, the equations $Y_i^2-Y_{i+1}=0$ for $i<n$, and $Y_n^2=0$. There are no inequalities. Set $r=1/4-Y_1$.

There exist absolute constants $c>0$ and $n_0$ such that, for all $n\ge n_0$ and integers $2\le d\le cn$, every degree-at-most-$d$ [certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) of $r$ has a coefficient of absolute value at least

$$\frac{2^{2^n-2}}{\binom{N+d-2}{d-2}}$$

in the equality multiplier of $Y_n^2$, expanded in the usual monomial basis. The family admits a degree-two certificate, so this obstruction is not vacuous. The certificate coefficients may be real. For a rational coefficient written as a reduced fraction with positive denominator, the magnitude forces at least $2^n-2-\log_2\binom{N+d-2}{d-2}$ bits in its numerator; this does not assign a finite bit encoding to an arbitrary real.

## Depends on

- [Sum-of-squares certificates, their equality multipliers, and total degree](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). The only Boolean axioms here are the explicitly listed equations.

## Proof depends on

- The linear-degree Boolean knapsack pseudoexpectation on $2n$ bits, with a nonintegral prescribed sum $n+\rho$ for $0<\rho<1$. Complementing all bits changes this sum to $n-\rho$ in the range of the knapsack theorem.
- Take the product of the block functionals at $\rho_i=(1/2)^{2^{i-1}}$. Its moment matrix is a principal submatrix of the tensor product of the block moment matrices. It is positive on the permitted squares, and annihilates bounded-degree multiples of every Boolean and chain equation except the terminal $Y_n^2$. Applying it to $r$ gives $-1/4$.
- For each monomial $m$ of degree at most $d-2$, the product functional sends $mY_n^2$ to $2^{-2^n}$ times its value on $m$, whose absolute value is at most one. Split $m$ into two factors of degree at most $\lfloor d/2\rfloor$ and apply Cauchy–Schwarz, reducing squared Boolean monomials by the Boolean equations. There are at most $\binom{N+d-2}{d-2}$ such monomials in the terminal multiplier.
- For the degree-two witness substitute the displayed $Y_i$ into the squared linear forms of §5.1, display $(*)$. With $a^2=1/(4n)$, $b_i^2=n^{2^i-1}$ and $a,b_i>0$, the polynomial $\sum_i(a-b_iY_i)^2$ is $r+\sum_{i<n}b_i^2(Y_i^2-Y_{i+1})+b_n^2Y_n^2$.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Theorem 2, p. 80:3, and §§5.1–5.2, pp. 80:10–11. Section 5.2 uses $n$ blocks of $2k$ bits and then takes $k=n$; hence the total number of variables here is $2n^2$. The degree range has an unspecified absolute constant, not a claimed cutoff at exactly $\sqrt N$.
- [Barak and Steurer, *Integrality Gap for the Knapsack Problem*](https://www.sumofsquares.org/public/lec-lowerbound-knapsack.pdf), Theorem 1: for a sum $s\le m/2$ on $m$ bits the pseudoexpectation has degree $\Omega(s)$. The coefficient argument uses this theorem, not a numerical value of its implicit constant.
