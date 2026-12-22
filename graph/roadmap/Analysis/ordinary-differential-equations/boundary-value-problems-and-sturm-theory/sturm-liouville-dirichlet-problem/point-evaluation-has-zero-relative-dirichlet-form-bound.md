# Point evaluation has zero relative Dirichlet form bound

Fix $0<c<1$. On $H^1(0,1;\mathbb C)$ define $q_c(u)=|u(c)|^2$ using the absolutely continuous representative. On the Dirichlet form domain $H^1_0(0,1;\mathbb C)$ put $E(u)=\int_0^1|u'(x)|^2\,dx$. For every $\varepsilon>0$ and every $u$ in this latter domain,

$$q_c(u)\le \varepsilon E(u)+\varepsilon^{-1}\|u\|_{L^2(0,1)}^2.$$

Thus the relative form bound of $q_c$ with respect to $E$ is zero: the coefficient of $E$ in such an estimate can be made arbitrarily small if the coefficient of the squared $L^2$ norm is allowed to depend on it.

## Depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): use the absolutely continuous zero-endpoint representative on the interval; for complex functions take the two real components.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the energy and the lower-order term are squared Lebesgue norms, respectively of the weak derivative and of the function.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the almost-everywhere derivative $2\operatorname{Re}(\overline u\,u^\prime)$ of $|u|^2$ between the zero left endpoint and $c$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the resulting integral by $2\|u\|_2\|u^\prime\|_2$ and use the nonnegative square $(\sqrt\varepsilon\,\|u^\prime\|_2-\|u\|_2/\sqrt\varepsilon)^2$.

## Related topics

- [Sup-norm bound by the $H^1$ energy for functions vanishing at both ends](../../../function-spaces/sup-norm-bounds-by-derivatives-on-an-interval/s-sup-norm-sq-le-half-integral-sq-add-de.md): for real continuously differentiable functions on an interval, this bounds the squared supremum by half the sum of the two squared norms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), AMS Graduate Studies in Mathematics 157 (2014), §6.5, the point-evaluation example on p. 175, between the definition (6.41) on p. 174 and Theorem 6.24 on p. 175. The form is evaluated on the Dirichlet energy domain, not on arbitrary $L^2$ representatives.
