# Uniform consistency of generalized quantile values

**Theorem (Polonik, Proposition 2.1, interior-interval case).** Let $F$ be a probability law on $\mathbb R^d$, let $F_n$ be the empirical measure of the first $n$ observations from an independent sequence with law $F$, and let $\mathcal C$ be a Glivenko–Cantelli class for $F$. For a nonnegative size function $\lambda$ on $\mathcal C$ and a mass level $\alpha\in[0,1]$, put

$$
V(\alpha)=\inf\{\lambda(C): C\in\mathcal C,\ F(C)\ge\alpha\},\qquad V_n(\alpha)=\inf\{\lambda(C): C\in\mathcal C,\ F_n(C)\ge\alpha\},
$$

where the infimum of the empty set is $+\infty$. Suppose that $V_n(\alpha)^*<\infty$ almost surely for each $n$ and $\alpha\in[0,1]$, where the star denotes the measurable cover. Let $[a,b]$ be contained in the interior of a closed interval $J\subset(0,1)$ on which $V$ is finite and uniformly continuous. Then

$$
\left(\sup_{\alpha\in[a,b]}|V_n(\alpha)-V(\alpha)|\right)^*\longrightarrow 0\qquad\text{almost surely}.
$$

The result concerns the infimum values and does not require either infimum to be attained.

## Depends on

- [Glivenko–Cantelli class for a probability law](glivenko-cantelli-class-for-a-law.md)

## Sources

- W. Polonik, *Minimum volume sets and generalized quantile processes*, Stochastic Processes and their Applications 69(1) (1997), 1–24, Section 2, assumptions (A0)–(A1) and Proposition 2.1, p. 4. <https://doi.org/10.1016/S0304-4149(97)00028-8>
