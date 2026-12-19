# Imaginary diagonal as a weighted row norm

Let $A$ have the canonical separated Green kernel $G$, let $x\in(a,b)$, and take $z\in\mathbb C\setminus\mathbb R$. Its diagonal determines the entire row's squared weighted norm:

$$\frac{\operatorname{Im}G(z,x,x)}{\operatorname{Im}z}=\int_a^b |G(z,x,t)|^2 r(t)\,dt.$$

The same quotient applies in either open half-plane.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md): the formula is symmetric in the spatial arguments; conjugation of its endpoint solutions as in (9.30) gives $G(\bar z,t,x)=\overline{G(z,x,t)}$ for the canonical representative.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Resolvent identity for endpoint Green kernels](resolvent-identity-for-endpoint-green-kernels.md): set $y=x$ and $w=\bar z$.

## Expansion

Attach the conjugation property of the endpoint solutions from Lemma 9.8, (9.30), p. 226, used with (9.28) in the substitution giving (9.36), p. 229.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Lemma 9.12, (9.36) and the preceding substitution on p. 229; (9.28), p. 224, and Lemma 9.8, (9.30), p. 226; §2.4, (2.72), p. 83.
