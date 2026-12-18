# Higher-order analytic remainders are dominated by a homogeneous leading term

Near the origin, a holomorphic remainder of order strictly greater than a homogeneous leading term is uniformly smaller than that leading term on any closed cone where the leading term has no zero other than the origin.

Let $d\ge1$ and $\alpha\ge0$ be integers. Let $A$ be a nonzero homogeneous polynomial of degree $\alpha$ on $\mathbb{C}^d$, and let $K\subseteq\mathbb{C}^d$ be a closed cone under multiplication by nonnegative real scalars such that $A(x)\ne0$ for every $x\in K\setminus\{0\}$. Let $R$ be holomorphic near the origin, of order at least $\alpha+1$, with Taylor expansion

$$
R(x)=\sum_{|m|\ge\alpha+1} b_m x^m.
$$

**Lemma.** There is an $\varepsilon>0$ such that this Taylor series converges absolutely to $R(x)$ for $\|x\|<\varepsilon$ and

$$
\sum_{|m|\ge\alpha+1}
\frac{|b_m x^m|}{|A(x)|}
\le \frac12
$$

for every $x\in K$ with $0<\|x\|<\varepsilon$. Consequently,

$$
\left|\frac{R(x)}{A(x)}\right|\le\frac12,
$$

and $A(x)+R(x)$ does not vanish there.

## Depends on

None.

## Proof depends on

- [The Taylor series of a holomorphic map converges to it](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md): local Taylor expansion of a holomorphic function
- [Normal convergence implies pointwise absolute convergence](../../../../../Analysis/sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/summable-norm.md): absolute convergence on a smaller neighborhood

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024). Locators refer to the [authors' PDF of this edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf), whose page numbers differ from the printed book's: proof of Lemma 11.36, including the Taylor majorant and homogeneity estimate, p. 380.
