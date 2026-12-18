# Interior Green kernel at large nonreal energy

Let $A$ be a separated self-adjoint realization of $-u''+qu$ in $L^2((a,b),dx)$ with real locally integrable potential $q$ and finite regular left endpoint $a$ ($q$ is integrable up to $a$). Let $G(z,x,y)$ be the canonical Green kernel of $(A-zI)^{-1}$, obtained from the left and right endpoint solutions. Fix $x,y\in(a,b)$ and $\varepsilon>0$. As $|z|\to\infty$ with $|\operatorname{Im}z|\ge\varepsilon|\operatorname{Re}z|$, set $\kappa=\sqrt{-z}$ with $\operatorname{Re}\kappa>0$. Then

$$G(z,x,y)=\frac{e^{-\kappa|x-y|}}{2\kappa}\left(1+O(|z|^{-1/2})\right).$$

The error is relative to the displayed kernel. On the diagonal the exponential is one. The estimate is at fixed interior points and does not claim uniformity up to an endpoint or along the positive real axis.

## Depends on


- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the shifted inverse uses the self-adjoint realization with separated endpoint data, not a coupling between endpoints.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the solutions and their first derivatives are locally absolutely continuous; the differential equation holds almost everywhere.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): square integrability is with respect to ordinary Lebesgue measure because the Sturm–Liouville weight is one.
- [Endpoint-product representation of the Schrödinger resolvent](endpoint-product-resolvent.md)

## Proof depends on


- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): the two endpoint solutions give the canonical kernel divided by their constant Wronskian, with sign chosen for $(A-zI)^{-1}$. At the diagonal its value is the negative reciprocal of the sum of the two outward-oriented Weyl logarithmic derivatives. Their sector estimates give the factor $1/(2\kappa)$. Off diagonal the right-solution ratio supplies the exponential decay for $y\ge x$; the other order uses the interchanged variables.
- [Left branch of the Green kernel](kernel-of-le.md)
- [Right branch of the Green kernel](kernel-of-lt.md)
- [Dirichlet Weyl functions at an interior cut](dirichlet-cut-weyl-functions.md)
- [Diagonal Green value from the sum of the cut Weyl functions](diagonal-green-reciprocal-weyl-sum.md)

## Expansion

Establish the fixed-interior-point sector estimates for the Dirichlet-normalized fundamental solutions in Lemma 9.18, (9.77)–(9.78), pp. 238–239. Problem 9.12, p. 241, gives the starting integral equation but leaves its estimation as an exercise. Establish the Dirichlet case of the Weyl asymptotics in Lemma 9.19, (9.80), p. 239, including the diagonal spectral bound used in its proof. Apply that estimate to $(a,x)$ after reflection and to $(x,b)$, imposing $f(x)=0$ at the cut and preserving the original outer endpoint conditions. Justify the nonvanishing of the endpoint solutions at the cut for nonreal $z$ by excluding eigenvalues of the two self-adjoint Dirichlet restrictions.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=252), AMS Graduate Studies in Mathematics 157 (2014), §9.4, Corollary 9.20, (9.81), p. 240. The one-dimensional Schrödinger convention and square-root branch are fixed on p. 238; the cut-point Weyl estimate is Lemma 9.19, (9.80), p. 239. The kernel is the continuous endpoint-solution representative of Lemma 9.7, (9.28), pp. 224–225, not an arbitrary almost-everywhere representative.
