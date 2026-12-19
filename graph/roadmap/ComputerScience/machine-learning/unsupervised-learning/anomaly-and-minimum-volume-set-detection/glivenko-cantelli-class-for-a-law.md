# Glivenko–Cantelli class for a probability law

**Definition (Polonik, Section 2).** Let $F$ be a probability law on $\mathbb R^d$, let $X_1,X_2,\ldots$ be independent with law $F$, and let $F_n$ be their empirical measure based on the first $n$ observations, so that $F_n(C)=n^{-1}\sum_{i=1}^n \mathbf{1}_C(X_i)$ for each measurable set $C$. For a possibly nonmeasurable nonnegative function $Z$ on the sample space, write $Z^*$ for its measurable cover, a measurable majorant that is almost surely no larger than any other measurable majorant. A nonempty class $\mathcal C$ of measurable subsets of $\mathbb R^d$ is Glivenko–Cantelli for $F$ if

$$
\left(\sup_{C\in\mathcal C}|F_n(C)-F(C)|\right)^*\longrightarrow 0\qquad\text{almost surely}.
$$

## Depends on

## Sources

- W. Polonik, *Minimum volume sets and generalized quantile processes*, Stochastic Processes and their Applications 69(1) (1997), 1–24, Section 2, definition of a Glivenko–Cantelli class, p. 4. <https://doi.org/10.1016/S0304-4149(97)00028-8>
