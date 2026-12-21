# Minimax manifold estimation in Hausdorff distance

Estimating a $d$-dimensional manifold from samples with perpendicular noise has minimax Hausdorff risk between $c\,n^{-2/(2+d)}$ and $C(\log n/n)^{2/(2+d)}$, tight up to logarithmic factors.

**Theorem (Genovese–Perone-Pacifico–Verdinelli–Wasserman).** Fix $d<D$, $\kappa>0$ and $0<\sigma<\kappa$, and let $\mathcal Q$ be the class of distributions $Q_M$ of $Y=\xi+\epsilon$ satisfying: (A1) $M$ is a compact $d$-dimensional manifold contained in a fixed compact set $K\subset\mathbb R^D$; (A2) $M$ has reach (condition number) $\Delta(M)\ge\kappa$; (A3) $\xi$ is drawn uniformly on $M$, and given $\xi$, $Y$ is uniform on the normal disc $(\xi+T_\xi^\perp M)\cap B_D(\xi,\sigma)$, where $T_\xi^\perp M$ is the normal space at $\xi$; (A4) $0<\sigma<\kappa$. Let $H$ be the Hausdorff distance and observe $Y_1,\dots,Y_n$ i.i.d. from $Q_M$. For the lower bound, assume $K$ is rich enough to contain the source's two-point construction (two manifolds of reach at least $\kappa$ that agree except for a smooth local bump), for instance $K$ containing a closed ball whose radius is large enough relative to $\kappa$, $\sigma$, $d$ and $D$; the upper bound holds for every compact $K$. Then there are constants $C_1,C_2>0$ such that for all large $n$,

$$
C_1\Big(\frac1n\Big)^{2/(2+d)}\le\inf_{\hat M}\sup_{Q\in\mathcal Q}\mathbb E_Q\,H(\hat M,M)\le C_2\Big(\frac{\log n}{n}\Big)^{2/(2+d)}.
$$

The exponent depends on $d$ but not on the ambient dimension $D$.

## Expansion

Upper bound: the source's estimator (of theoretical interest) builds a sieve of candidate manifolds and selects one by a likelihood or minimum-distance criterion; bound bracketing entropies of the induced class of densities on the tube and apply a sieve maximum-likelihood rate theorem, then convert Hellinger closeness of the observed laws into Hausdorff closeness of the manifolds using the perpendicular noise geometry and the reach; the entropy calculation produces the logarithmic factor. Lower bound: Le Cam's two-point method with two manifolds differing by a smooth bump of height of order $n^{-2/(2+d)}$, whose observed laws are close in total variation.

## Depends on

None.

## Proof depends on

- [Le Cam's two-point bound](../../../../Probability/statistical-estimation/minimax-lower-bounds/lecam-two-point.md)

## Sources

- C. R. Genovese, M. Perone-Pacifico, I. Verdinelli and L. Wasserman, *Minimax manifold estimation*, Journal of Machine Learning Research 13 (2012), Theorems 1–2 and assumptions (A1)–(A4). [https://jmlr.org/papers/v13/genovese12a.html](https://jmlr.org/papers/v13/genovese12a.html)
