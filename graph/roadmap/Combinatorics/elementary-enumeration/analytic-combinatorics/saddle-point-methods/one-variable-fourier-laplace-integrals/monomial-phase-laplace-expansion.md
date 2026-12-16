# Laplace expansion with a monomial phase

Let $\varepsilon>0$ and let $k\ge1$ and $M\ge1$ be integers. Let $A:[0,\varepsilon]\to\mathbb C$ be Lebesgue integrable and suppose there are complex numbers $b_0,\dots,b_{M-1}$ with

$$A(x)=\sum_{j=0}^{M-1}b_jx^j+O(x^M)\qquad(x\to0^+).$$

Write $C(k,j)=\Gamma\big((1+j)/k\big)/k$, where $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$ for $s>0$. Then, as the real parameter $\lambda\to+\infty$,

$$\int_0^\varepsilon A(x)\,e^{-\lambda x^k}\,dx=\sum_{j=0}^{M-1}b_j\,C(k,j)\,\lambda^{-(1+j)/k}+O\!\left(\lambda^{-(1+M)/k}\right),$$

with positive real powers of $\lambda$. No smoothness of $A$ is assumed beyond the displayed expansion at $0$.

## Proof depends on

- [Big-O bound for a Laplace integral at a finite-order zero](laplace-integral-big-o-bound.md)
- [Change of variables in the Lebesgue integral on the line](../../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, §4.1, (4.3) and Remark 4.2, printed p. 108; Lemma 4.4, the remark after it and its proof, printed pp. 109–110; complex amplitudes by linearity, opening paragraph of §4.2, printed p. 113. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
