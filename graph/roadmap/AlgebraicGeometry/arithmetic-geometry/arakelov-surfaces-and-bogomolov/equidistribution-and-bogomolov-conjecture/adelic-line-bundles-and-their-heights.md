# Adelic line bundles, their heights and intersection numbers (Zhang)

Let $K$ be a number field and $X$ a projective variety over $K$ of dimension $d \ge 1$. For a place $v$ of $K$ let $K_v$ be the completion of $K$ at $v$ with its normalised absolute value $\lvert \cdot \rvert_v$, and $\mathbb C_v$ the completion of an algebraic closure of $K_v$, with the extended absolute value; fix an embedding of an algebraic closure $\overline K$ of $K$ into each $\mathbb C_v$.

- An *adelic metric* on a line bundle $L$ on $X$ is a family $(\lVert \cdot \rVert_v)_v$ indexed by the places of $K$, where $\lVert \cdot \rVert_v$ is a norm, for $\lvert \cdot \rvert_v$, on the fibre of $L$ at each algebraic point of $X$ over $\mathbb C_v$, continuous at every place, such that one model of $(X, L)$ over a nonempty open subset of the spectrum of the ring of integers of $K$ induces $\lVert \cdot \rVert_v$ at all but finitely many places $v$. A line bundle with an adelic metric is an *adelic line bundle* $\overline L$.
- $\overline L$ is *semipositive* if its metric is a uniform limit of model metrics coming from integral models $(\mathcal X_j, \mathcal L_j)$ of $(X, L^{\otimes e_j})$, $e_j \ge 1$, where every $\mathcal L_j$ is an arithmetic line bundle that is [relatively semipositive](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md), and *integrable* when it is isometric to a difference of two semipositive adelic line bundles.
- The arithmetic intersection number $\hat c_1(\overline L_0) \cdots \hat c_1(\overline L_k)$ of integrable adelic line bundles on a $k$-dimensional subvariety of $X$ is defined by Zhang's limit from the [intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md) of approximating model metrics, and extended by multilinearity.
- For integrable $\overline L$ with $\deg_L(X) \ne 0$, the height of $X$ is $h_{\overline L}(X) = \hat c_1(\overline L)^{d+1}/((d+1) \deg_L(X))$. An algebraic point $x$ of $X$ has height $h_{\overline L}(x) = \hat c_1(\overline L|_{\bar x})/\deg(x)$, where $\bar x$ is the closed point of $X$ under $x$, viewed as a subvariety of dimension $0$, and $\deg(x)$ is the degree over $K$ of its residue field. In this normalisation the absolute values at all places are the normalised ones and no other weights enter.

## Remarks

The source's claims beyond the statement above. The limit defining the intersection numbers is unique (Yuan, §3.1, p. 33). For semipositive adelic line bundles the global intersection number is the sum over the places of the local heights, weighted by the logarithms of the residue field sizes at the finite places; Chambert-Loir argues this at the non-archimedean places and states it without proof at the archimedean ones (§2.9, (2.10), p. 9). For a global section $s$ of $L$ that does not vanish at $x$, $h_{\overline L}(x) = \frac{1}{\deg(x)} \sum_v \sum_{y \in O(x)} -\log \lVert s(y) \rVert_v$, where $O(x)$ is the Galois orbit of $x$ (Yuan, §3.1, p. 33).

## Depends on

- [Positivity of hermitian line bundles](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)

## Expansion

A good expansion adds pages for Zhang's convergence of the intersection numbers along approximating model metrics, and for the formula of a global intersection number as a sum of local heights over the places.

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, doi:10.1007/s00222-008-0127-9 (not read; unverified); read in arXiv:math/0612424v2: §3.1, pp. 32–33 (adelic metrics, semipositive and integrable metrics, intersection numbers, and the heights of $X$ and of algebraic points). <https://arxiv.org/abs/math/0612424v2>
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, doi:10.1515/CRELLE.2006.049 (not read; unverified); read in arXiv:math/0304023v3: §2.9, p. 9. <https://arxiv.org/abs/math/0304023v3>
- S. Zhang, *Positive line bundles on arithmetic varieties*, Journal of the American Mathematical Society 8 (1995), 187–221 (not read; unverified).
- S. Zhang, *Small points and adelic metrics*, Journal of Algebraic Geometry 4 (1995), 281–300 (not read; unverified).
