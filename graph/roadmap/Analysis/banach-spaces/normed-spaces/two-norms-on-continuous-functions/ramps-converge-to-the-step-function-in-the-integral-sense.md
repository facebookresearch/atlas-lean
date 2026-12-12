# The ramps converge to the step function in the integral sense

On $[0,2]$ let $r_n(x)=\min\{1,\max\{0,1+n(x-1)\}\}$ for $n=1,2,\ldots$, and let $\chi$ be the step function with $\chi(x)=0$ for $0\le x<1$ and $\chi(x)=1$ for $1\le x\le2$. Then

$$
\int_0^2|r_n(x)-\chi(x)|^2\,dx\ \longrightarrow\ 0\qquad(n\to\infty).
$$

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, read in the [author's PDF](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36) (page numbers from that version): §0.3, the example (0.52) and the sentence after it, p. 24 (the limit of the ramps should be this step function), with Problem 0.25, p. 26.
