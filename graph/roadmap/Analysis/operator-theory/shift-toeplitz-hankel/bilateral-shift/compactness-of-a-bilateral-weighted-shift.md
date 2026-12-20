# Compactness of a bilateral weighted shift

Let $(w_j)_{j\in\mathbb Z}$ be a bounded sequence of complex numbers. On
$\ell^2(\mathbb Z;\mathbb C)$ let $T$ be the forward weighted shift defined by
$(Tx)_{j+1}=w_j x_j$ for every $j\in\mathbb Z$.

The operator $T$ is compact (the image of the unit ball has compact closure)
if and only if both tails of the weights tend to zero:

$$
\lim_{n\to\infty}w_{-n}=0\qquad\text{and}\qquad\lim_{n\to\infty}w_n=0.
$$

Equivalently, for each $\varepsilon>0$ only finitely many integers $j$ satisfy
$|w_j|\ge\varepsilon$.

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)

## Proof depends on

- [Bilateral backward shift](bilateral-backward-clm.md)
- [Compactness of a diagonal operator is decay outside finite sets](../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), Definition 2.2.1, pp. 4–5, and Proposition 2.2.7, p. 7, bilateral case with $p=2$. [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529): *RACSAM* **117** (2023).
