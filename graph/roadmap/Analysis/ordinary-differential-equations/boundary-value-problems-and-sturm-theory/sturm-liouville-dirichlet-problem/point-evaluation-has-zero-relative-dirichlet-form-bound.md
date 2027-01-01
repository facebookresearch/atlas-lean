# Point evaluation has zero relative Dirichlet form bound

Fix $0<c<1$. On $H^1(0,1;\mathbb C)$ define $q_c(u)=|u(c)|^2$ using the absolutely continuous representative. On the Dirichlet form domain $H^1_0(0,1;\mathbb C)$ put $E(u)=\int_0^1|u'(x)|^2\,dx$. For every $\varepsilon>0$ and every $u$ in this latter domain,

$$q_c(u)\le \varepsilon E(u)+\varepsilon^{-1}\|u\|_{L^2(0,1)}^2.$$

Thus the relative form bound of $q_c$ with respect to $E$ is zero: the coefficient of $E$ in such an estimate can be made arbitrarily small if the coefficient of the squared $L^2$ norm is allowed to depend on it.

## Related topics

- [Sup-norm bound by the $H^1$ energy for functions vanishing at both ends](../../../function-spaces/sup-norm-bounds-by-derivatives-on-an-interval/s-sup-norm-sq-le-half-integral-sq-add-de.md): for real continuously differentiable functions on an interval, this bounds the squared supremum by half the sum of the two squared norms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), AMS Graduate Studies in Mathematics 157 (2014), §6.5, the point-evaluation example on p. 175, between the definition (6.41) on p. 174 and Theorem 6.24 on p. 175. The form is evaluated on the Dirichlet energy domain, not on arbitrary $L^2$ representatives.
