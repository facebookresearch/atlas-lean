# Extension operator for the moment curve

Let $n\ge2$ be an integer, let $\gamma_n(t)=(t,t^2,\ldots,t^n)$ for $t\in[0,1]$ be the [moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md), and let $g\in L^1([0,1])$ be complex valued. For an interval $J\subseteq[0,1]$, the extension operator is

$$
E_J^{(n)}g(x)=\int_Jg(t)\exp\!\left(2\pi i\sum_{\ell=1}^n x_\ell t^\ell\right)\,dt,
\qquad x=(x_1,\ldots,x_n)\in\mathbb R^n.
$$

For a ball $B=B(c_B,R)$ with $R>0$, the weight and weighted norms are

$$
w_B(x)=\left(1+\frac{|x-c_B|}{R}\right)^{-100n},
$$

$$
\|F\|_{L^p(w_B)}
=\left(\int_{\mathbb R^n}|F(x)|^p w_B(x)\,dx\right)^{1/p},
\qquad
\|F\|_{L^p_\sharp(w_B)}
=\left(\frac1{|B|}\int_{\mathbb R^n}|F(x)|^p w_B(x)\,dx\right)^{1/p},
\quad 1\le p<\infty.
$$

Here $|B|$ is Lebesgue measure, $|x-c_B|$ is Euclidean distance, and $E_J$ abbreviates $E_J^{(n)}$ when the dimension is fixed.

## Depends on

- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)

## Proof depends on

None.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Sections 1 and 2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
