# Liouville mean bound from normalized marked lengths

Let $g_0$ be a smooth metric with Anosov geodesic flow on a nonempty closed connected smooth manifold $M$ of dimension at least two. Set $S=S_{g_0}M$, its unit tangent bundle, and let $\mu$ be the Liouville probability measure, obtained by normalizing the product of Riemannian volume on the base and round sphere measure in each fiber. There are $\varepsilon,K>0$ such that the following holds for every $C^3$ metric $g$ with Anosov geodesic flow and $\|h\|_{C^3}<\varepsilon$, where $h=g-g_0$ and the norm is taken with respect to $g_0$. For each nontrivial free homotopy class $c$ of loops, let $I_2^{g_0}h(c)$ be the time average of $h(\dot\gamma_c,\dot\gamma_c)$ along its unit-speed $g_0$-geodesic, using the full period for an iterate. If all these averages are nonnegative, then

$$
0\le \int_S h_x(v,v)\,d\mu(x,v)\le K\left(\sup_c\left|\frac{\mathcal L_g(c)}{\mathcal L_{g_0}(c)}-1\right|+\|h\|_{C^3}^2\right),
$$

where the supremum ranges over the same classes.

## Depends on

- [Marked length spectrum and the Burns–Katok rigidity conjecture](marked-length-spectrum-and-burns-katok-conjecture.md)
- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)

## Proof depends on

- [Uniform quadratic remainder for normalized marked lengths](normalized-marked-length-taylor-bound.md)

## Sources

- C. Guillarmou and T. Lefeuvre, The marked length spectrum of Anosov manifolds, Ann. of Math. (2) 190 (2019), 321–344, doi:10.4007/annals.2019.190.1.6; arXiv:1806.04218v2, Lemma 4.4, equations (4.1)–(4.4).
