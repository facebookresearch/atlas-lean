# Galois corestriction and cup projection

Let $E/F$ be finite separable, with $E$ embedded in a separable closure $F^{\mathrm{sep}}$,
and write $G=\operatorname{Gal}(F^{\mathrm{sep}}/F)$ and
$U=\operatorname{Gal}(F^{\mathrm{sep}}/E)$. For discrete continuous $G$-modules $A,B$,
let $A\otimes_{\mathbb Z}B$ carry the diagonal action. If
$\alpha\in H^p(G,A)$ and $\beta\in H^q(U,B|_U)$, then

$$
\operatorname{cor}_{E/F}\bigl(\operatorname{res}_{E/F}(\alpha)\cup\beta\bigr)
=\alpha\cup\operatorname{cor}_{E/F}(\beta)
\qquad\text{in }H^{p+q}(G,A\otimes_{\mathbb Z}B).
$$

## Proof sketch

Use the common homogeneous resolution with tuples in $G^{r+1}$ in degree $r$;
restriction regards a $G$-equivariant cochain on these tuples as $U$-equivariant.
Corestriction on this model is the finite sum over the left cosets $gU$, with a
summand $g\cdot b(g^{-1}\mathbf x)$ for a $U$-equivariant cochain $b$. In the cup
product, the first cochain is evaluated on the initial tuple and the second on
the terminal tuple, with one argument shared. Equivariance of a $G$-cochain $a$
gives $g\cdot a(g^{-1}\mathbf x)=a(\mathbf x)$ in every summand, so the first
factor exits the sum with no interchange of the cup factors or sign. The
homogeneous cochain formula for corestriction induces the indicated map on
continuous cohomology.

## Depends on

- [Cohomology with discrete coefficients](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Cup products with discrete coefficients](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)
- [Corestriction for open subgroups](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction.md)

## Proof depends on

- [The cochain formula for corestriction](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/cochain-formula-for-corestriction.md)

## Sources

- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter III, Proposition 6.10.3, proof (cup projection formula in the norm argument).
