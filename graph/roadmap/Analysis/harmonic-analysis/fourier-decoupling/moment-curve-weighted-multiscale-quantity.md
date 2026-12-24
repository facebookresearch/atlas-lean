# Weighted multiscale decoupling quantity for moment-curve interval families

Fix an integer $n\ge 2$, put $M_n=n!$, and take an integer $K\ge 2M_n$.
Let $0<\delta\le 1$ and let $q\le r$ be real. Fix the
[interval families](moment-curve-interval-families.md): the nonadjacent grid
intervals $I_1,\ldots,I_{M_n}$ of length $1/K$ and, in each $I_i$, a subdivision
or finitely overlapping cover $\mathcal J_{i,q}$ at length $\delta^q\le 1/K$.

For $g\in L^1([0,1];\mathbb C)$ and $J\in\mathcal J_{i,q}$, write $E_J^{(n)}g$
for the [extension](moment-curve-extension-operator.md) along the
[moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)
over $J$. Fix $1\le t<\infty$ and a weight exponent $E\ge 100n$. For a ball
$B^r\subset\mathbb R^n$ with center $c$ and radius $\delta^{-r}$, use the
[weighted norm normalization](moment-curve-extension-operator.md) with exponent
$E$ in place of $100n$. Thus for $F=E_J^{(n)}g$,

$$
w_{B^r,E}(x)=\left(1+\frac{|x-c|}{\delta^{-r}}\right)^{-E},\qquad x\in\mathbb R^n,
$$

$$
\|F\|_{L^t_\sharp(w_{B^r,E})}
=\left(\frac{1}{|B^r|}\int_{\mathbb R^n}|F(x)|^t w_{B^r,E}(x)\,dx\right)^{1/t}.
$$

Here $|B^r|$ denotes Lebesgue volume and $|x-c|$ Euclidean distance.
For each $I_i$ take the $\ell^2$ norm over $\mathcal J_{i,q}$, then the
geometric mean over $i$:

$$
D_t(q,B^r,g)
=
\left[
\prod_{i=1}^{M_n}
\left(
\sum_{J\in\mathcal J_{i,q}}
\|E_J^{(n)}g\|_{L^t_\sharp(w_{B^r,E})}^2
\right)^{1/2}
\right]^{1/M_n}.
$$

Both the interval families and $E$ are implicit. Use the same $E$ on both sides of an inequality; its implicit constant may depend on $E$. With $g$ fixed one also writes $D_t(q,B^r)$.

## Depends on

- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)
- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Interval families for multiscale moment-curve decoupling](moment-curve-interval-families.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, [*Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n2-p07-p.pdf), Ann. of Math. 184(2) (2016), 633–682, §1, pp. 634–635 (weight, extension, and the paragraph after Theorem 1.2 on interval sums); §2, p. 636 (normalization); §3, p. 637 (weight exponent); §6, Lemma 6.3, p. 641 ($M_n$); §8, pp. 656–657 (definition of $D_t$ and suppressed parameters before Theorem 8.3).
