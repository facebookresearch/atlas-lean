# Symmetric density bounds for imaginary boundary values

Let $\mu$ be a nonnegative measure on the Borel $\sigma$-algebra of $\mathbb R$ with $\mu(\mathbb R)<\infty$. For $z\in\mathbb C$ with $\operatorname{Im}z>0$, put $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$. For each $x\in\mathbb R$ and real $r>0$, let $q_x(r)=\mu((x-r,x+r))/(2r)$. Then, for every $x\in\mathbb R$, the following inequalities hold in $[0,+\infty]$:

$$\liminf_{r\downarrow0}q_x(r)\;\le\;\liminf_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}\;\le\;\limsup_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}\;\le\;\limsup_{r\downarrow0}q_x(r).$$

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, second edition, AMS Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §3.4, Theorem 3.26, (3.109), pp. 125–126, specialized to the Borel transform in §3.2, (3.62), p. 112.
