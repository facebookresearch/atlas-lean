# Supremum estimate on a translated unit interval

Fix $j\in\mathbb Z$. Suppose $u:[j,j+1]\to\mathbb C$ has the representation $u(x)=u(j)+\int_j^x g(t)\,dt$ for every $x\in[j,j+1]$, where $g\in L^2([j,j+1],dx)$ and $dx$ denotes Lebesgue measure. Then for every $\varepsilon>0$,

$$
\sup_{x\in[j,j+1]}|u(x)|^2\le \varepsilon\int_j^{j+1}|g(x)|^2\,dx+(1+\varepsilon^{-1})\int_j^{j+1}|u(x)|^2\,dx.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), §9.7, Lemma 9.32, (9.119), p. 250.
