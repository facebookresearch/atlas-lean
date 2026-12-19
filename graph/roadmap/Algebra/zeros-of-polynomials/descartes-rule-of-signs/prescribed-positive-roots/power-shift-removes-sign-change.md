# Differentiation after a power shift removes a chosen sign change

**Lemma (Albouy–Fu, §2(iii), pp. 2–3).** Let $Y(x)=\sum_{i=0}^n a_i x^{\alpha_i}$ for $x>0$, where $n\ge 1$, the real exponents satisfy $\alpha_0<\cdots<\alpha_n$, and the real coefficients $a_i$ are nonzero. Suppose $a_j$ and $a_{j+1}$ have opposite signs for some $0\le j<n$. For any real $u$ with $\alpha_j<u<\alpha_{j+1}$, the ordered coefficient signs of

$$\frac{d}{dx}\bigl(x^{-u}Y(x)\bigr)=\sum_{i=0}^n a_i(\alpha_i-u)x^{\alpha_i-u-1}$$

have a sign change at exactly the same adjacent pairs as those of $Y$, except that the change between indices $j$ and $j+1$ is gone. The exponents remain in increasing order. The coefficients through index $j$ reverse sign, while those after $j$ keep their signs, so only the comparison across that boundary changes.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers on the positive half-line.
- [Number of sign changes of a sign pattern](../sign-changes.md), for changes between adjacent coefficient signs.

## Proof depends on

- [Iterated derivatives of complex powers at nonzero reals](../../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/asymptotic-expansions-of-power-sums/ch7-entry1-iterated-deriv-cpow.md), for the first derivative with real exponent and positive argument.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* **69** (2014), no. 4, 186–194. Locator in [arXiv:1307.6842v1](https://arxiv.org/abs/1307.6842v1): §2(iii), pp. 2–3.
