# No continuous function is at integral distance zero from the step function

Let $\chi$ be the step function on $[0,2]$ with $\chi(x)=0$ for $0\le x<1$ and $\chi(x)=1$ for $1\le x\le2$. There is no complex-valued continuous function $g$ on $[0,2]$ with

$$
\int_0^2|g(x)-\chi(x)|^2\,dx=0 .
$$

In the pinned Mathlib, `Continuous.ae_eq_iff_eq` says that two continuous functions which agree almost everywhere for a measure positive on open sets agree everywhere; it applies on each of $(0,1)$ and $(1,2)$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, read in the [author's PDF](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36) (page numbers from that version): §0.3, the sentence after the example (0.52), p. 24 (the step function is discontinuous), with Problem 0.25, p. 26.
