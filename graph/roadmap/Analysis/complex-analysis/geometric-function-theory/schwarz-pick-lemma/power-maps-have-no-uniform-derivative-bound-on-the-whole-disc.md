# Power maps have no uniform derivative bound on the whole disc

For each integer $n\ge2$, the power map $f_n(z)=z^n$ takes the open unit disc $\mathbb D$ into itself, fixes zero and satisfies $f_n'(0)=0$. At every $z$ with $0<|z|<1$, one has $|f_n(z)|<|z|$.

Nevertheless, for every real $M>0$ there are an integer $n\ge2$ and a point $z\in\mathbb D$ such that $|f_n'(z)|>M$. Thus no single finite bound controls these derivatives as both the degree and the point range over this family.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): the evaluation point is strictly inside the unit circle.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): the derivative is with respect to the complex variable.

## Proof depends on

- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): $|z^n|=|z|^n$, which is strictly less than $|z|$ for $0<|z|<1$ and $n\ge2$.
- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): in one variable the power map has derivative $nz^{n-1}$, which vanishes at zero. Choose an integer $n>\max\{1,M\}$. As $r$ increases to $1$ through positive reals, $nr^{n-1}$ tends to $n$, so it exceeds $M$ at some $r<1$.

## Related topics

- [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md): the Schwarz–Pick bound depends on the point of evaluation; it is not a uniform bound over the whole disc.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=87), v1.10 (November 5, 2026), §3.5.1, power-map example immediately following the proof of Lemma 3.5.1, printed p. 87.
