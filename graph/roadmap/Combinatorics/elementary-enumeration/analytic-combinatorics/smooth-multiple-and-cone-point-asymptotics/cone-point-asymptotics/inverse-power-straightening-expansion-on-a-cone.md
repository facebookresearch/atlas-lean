# Straightening expansion of an inverse power on a cone

Near the origin, an inverse real power of a holomorphic function has a homogeneous expansion on any closed cone where its leading homogeneous part has no zero other than the origin.

Let $d\ge1$ and $\alpha\ge0$ be integers. Near the origin in $\mathbb{C}^d$, write

$$
q(x)=A(x)+R(x),
$$

where $A$ is a nonzero homogeneous polynomial of degree $\alpha$ and $R$ is holomorphic of order at least $\alpha+1$. Let $K\subseteq\mathbb{C}^d$ be a closed cone under multiplication by nonnegative real scalars such that $A(x)\ne0$ for every $x\in K\setminus\{0\}$.

For $s\in\mathbb{R}$, choose a branch of $A^{-s}$ along each positive ray in $K$, and use the compatible branch

$$
q^{-s}=A^{-s}(1+R/A)^{-s},
$$

where the logarithm of $1+R/A$ is normalized to vanish when $R/A=0$.

**Lemma (straightening lemma).** On the punctured intersection of $K$ with a sufficiently small neighborhood of the origin, $q$ does not vanish and the following expansion converges absolutely:

$$
q(x)^{-s}
=
\sum_{n\ge0}\ \sum_{|m|\ge n(\alpha+1)}
 c_{m,n}\,x^m A(x)^{-s-n},
\qquad
c_{m,n}
=
[x^m]\binom{-s}{n}R(x)^n.
$$

Here $m$ is a multi-index and $A^{-s-n}=A^{-s}A^{-n}$. For every positive integer $N$, truncating to the terms with $|m|-\alpha n<N$ gives

$$
q(x)^{-s}
-
\sum_{\substack{n\ge0,\ |m|\ge n(\alpha+1)\\|m|-\alpha n<N}}
 c_{m,n}\,x^m A(x)^{-s-n}
=
O\!\left(\|x\|^{-\alpha s+N}\right)
$$

as $x\to0$ through the punctured cone.

## Depends on

None.

## Proof depends on

- [Complex binomial power series on the unit disk](complex-binomial-power-series-on-the-unit-disk.md): specialization to $a=-s$ and $|R/A|\le\tfrac12$
- [Higher-order analytic remainders are dominated by a homogeneous leading term](higher-order-analytic-remainder-vs-homogeneous-leading-term.md): nonvanishing of $q$ and the majorant bound $\sum_m|b_mx^m|/|A(x)|\le\tfrac12$

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024). Locators refer to the [authors' PDF of this edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf), whose page numbers differ from the printed book's: §11.3, Lemma 11.36 and eqs. (11.12)–(11.13), with proof, p. 380; real-power convention, p. 381.
