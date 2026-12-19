# Weighted measure integrability from imaginary-axis growth

**Lemma (Teschl, §3.4, Lemma 3.30, p. 127).** Let $F$ be a Herglotz–Nevanlinna function on the upper half-plane, meaning that it is holomorphic and has nonnegative imaginary part there. Assume its representation has no linear term: for some real constant $d$ and positive Borel measure $\nu$ on $\mathbb R$ with $\int_{\mathbb R}(1+\lambda^2)^{-1}\,d\nu(\lambda)<\infty$,

$$F(z)=d+\int_{\mathbb R}\left(\frac{1}{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)\,d\nu(\lambda).$$

For every $0<\gamma<2$,

$$\int_{\mathbb R}\frac{d\nu(\lambda)}{1+|\lambda|^\gamma}<\infty\quad\Longleftrightarrow\quad\int_1^\infty\frac{\operatorname{Im}F(it)}{t^\gamma}\,dt<\infty.$$

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Lemma 3.30, (3.113), p. 127.
