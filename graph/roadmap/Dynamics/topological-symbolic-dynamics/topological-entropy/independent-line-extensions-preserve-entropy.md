# Independent-line extensions preserve subshift entropy

**Lemma (Gangloff and Hellouin de Menibus, Section 3.3.11).** Let $\mathcal A$ be a finite alphabet, let $X\subseteq\mathcal A^{\mathbb Z}$ be a nonempty subshift, and let $d\ge 2$ be an integer. Define the independent-line extension of $X$ by

$$
X^{[d]}=\{x\in\mathcal A^{\mathbb Z^d} : (x_{(i,j)})_{i\in\mathbb Z}\in X\text{ for every }j\in\mathbb Z^{d-1}\}.
$$

Then $X^{[d]}$ and $X$ have the same topological entropy. Here, for an $m$-dimensional subshift $Y$, with $m=d$ or $m=1$ respectively, the entropy is

$$
h(Y)=\lim_{n\to\infty}\frac{\log_2\#\mathcal L_n(Y)}{n^m},
$$

where $\mathcal L_n(Y)$ is the set of patterns on $\{0,\ldots,n-1\}^m$ that occur in configurations of $Y$.

## Depends on

- [Subshifts of finite type on a finitely generated group](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Sources

- S. Gangloff and B. Hellouin de Menibus, "Effect of quantified irreducibility on the computability of subshift entropy", Discrete and Continuous Dynamical Systems 39 (2019), no. 4, 1975–2000, https://doi.org/10.3934/dcds.2019083; arXiv:1602.06166v3, Section 2.2, p. 4 (entropy formula), and Section 3.3.11, p. 26 (independent-line construction and entropy identity).
