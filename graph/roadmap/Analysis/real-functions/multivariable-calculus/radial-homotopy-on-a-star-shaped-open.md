# Radial homotopy on a star-shaped open set

Let $U\subseteq\mathbb R^m$ be open, and fix $a\in U$ such that $a+t(x-a)\in U$ whenever $x\in U$ and $0\le t\le1$. For a smooth real $k$-form $\omega$ on $U$, $k\ge1$, define a $(k-1)$-form by

$$
(K_k\omega)_x(v_1,\ldots,v_{k-1})=
\int_0^1 t^{k-1}\omega_{a+t(x-a)}(x-a,v_1,\ldots,v_{k-1})\,dt .
$$

Then $K_k\omega$ is smooth on $U$, and on this whole open set

$$
d(K_k\omega)+K_{k+1}(d\omega)=\omega .
$$

In particular, if $d\omega=0$, the formula gives a single primitive on $U$. The identity holds without this closedness assumption. In degree zero the endpoint term at $a$ survives: $K_1(df)(x)=f(x)-f(a)$.

## Sources

- R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), [cylinder and homotopy formulas, 10.7–10.8](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=134), [Theorem 10.17 and Example 10.18](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=137), and [Exercises 10.3 and 10.7](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=142). Exercise 10.7 gives the radial formula on coordinate monomials about the origin; translating the centre and using the segment condition gives the formula on $U$.
- L. Sadun, *Notes on Differential Forms*, [arXiv:1604.07862v1, ch. 5, §3, pp. 35–37](https://arxiv.org/pdf/1604.07862v1#page=35), for the cancellation in the fibre integral and the Euclidean exactness consequence.
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435).
