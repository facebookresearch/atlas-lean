# Geometry of differential privacy and the K-norm mechanism

Hardt and Talwar introduced the K-norm mechanism for linear queries under pure differential privacy and proved a matching volume-based lower bound, tight up to constants for random query matrices and up to $O(\log^{3/2} d)$ in general under the hyperplane conjecture.

**Theorem (Hardt–Talwar, 2010).** Let $\varepsilon > 0$ and let $F \in \mathbb{R}^{d \times n}$ have rank $d$ (so $1 \le d \le n$), defining linear queries $x \mapsto F x$ on $x \in \mathbb{R}^n$, with two inputs neighbouring when $\lVert x - x' \rVert_1 \le 1$. Let $K = F B_1^n$, a symmetric convex body with nonempty interior in $\mathbb{R}^d$, and $\lVert \cdot \rVert_K$ its gauge norm. Define the error of a mechanism $M$ as $\sup_{x} \mathbb{E}\,\lVert M(x) - F x \rVert_2$. (a) Lower bound: every $\varepsilon$-differentially private mechanism has error $\Omega\big(\varepsilon^{-1} d \sqrt d \cdot \mathrm{vol}(K)^{1/d}\big)$. (b) Upper bound: the K-norm mechanism, which on input $x$ outputs a point $a \in \mathbb{R}^d$ with Lebesgue density $Z^{-1} \exp(-\varepsilon \lVert a - F x \rVert_K)$, where $Z = \Gamma(d+1)\,\mathrm{vol}(\varepsilon^{-1} K)$, is $\varepsilon$-differentially private, and for every $p > 0$,

$$
\mathbb{E}\,\lVert a - F x \rVert_2^p = \frac{\Gamma(d + 1 + p)}{\varepsilon^p\, \Gamma(d + 1)}\; \mathbb{E}_{z \sim \mathrm{Unif}(K)} \lVert z \rVert_2^p ,
$$

so the error is at most $\frac{d+1}{\varepsilon} \mathbb{E}_{z \sim \mathrm{Unif}(K)} \lVert z \rVert_2$, and the expected squared error is $\frac{(d+1)(d+2)}{\varepsilon^2} \mathbb{E}_{z \sim \mathrm{Unif}(K)} \lVert z \rVert_2^2$. (c) For $d \le n/2$ and all but a vanishing fraction of matrices $F \in \{-1,1\}^{d \times n}$, the bounds in (a) and (b) agree up to constant factors at $\Theta(d/\varepsilon) \cdot \min\{\sqrt d, \sqrt{\log(n/d)}\}$. (d) Assuming the hyperplane (slicing) conjecture, a recursive variant of the K-norm mechanism is $\varepsilon$-differentially private with error $O(\log^{3/2} d)$ times a generalized volume lower bound on the error of every $\varepsilon$-differentially private mechanism, and both mechanisms can be implemented in time polynomial in $n$ and $1/\varepsilon$ with the same error bounds up to constant factors.

## Expansion

Privacy follows because $\lVert F(x - x') \rVert_K \le \lVert x - x' \rVert_1$, so densities at neighbouring inputs differ by a factor at most $e^{\varepsilon}$. The moment identity follows by sampling the mechanism as $a = F x + R z$ with $R \sim \mathrm{Gamma}(d+1, \varepsilon^{-1})$ independent of $z$ uniform on $K$, so that $\mathbb{E} R^p = \Gamma(d+1+p)/(\varepsilon^p \Gamma(d+1))$. The lower bound is a packing argument: points $F x$ for $x \in r B_1^n$ fill $r K$, and an $\varepsilon$-private mechanism with small error would have to place probability at least $e^{-\varepsilon r}$ near each of $\exp(\Omega(d))\, \mathrm{vol}(r K)/\mathrm{vol}(\text{small ball})$ disjoint regions. Comparing $\mathbb{E}_{z \in K} \lVert z \rVert_2$ with $\sqrt d\, \mathrm{vol}(K)^{1/d}$ brings in the isotropic constant of $K$, which is where the hyperplane conjecture enters; the recursive mechanism splits $K$ into nearly isotropic pieces.

Key unstated prerequisites needed before this node is ready for formalization:

- Gauge norms of symmetric convex bodies with nonempty interior, and densities proportional to $\exp(-\varepsilon \lVert \cdot \rVert_K)$.
- Packing lower bounds for pure differential privacy.
- Isotropic position, the isotropic constant and the hyperplane conjecture, and volume estimates for random $\pm 1$ polytopes.

## Depends on

None.

## Proof depends on

- [Packing lower bound for pure differential privacy](../differential-privacy/packing-lower-bound-for-pure-differential.md)

## Sources

- M. Hardt and K. Talwar, "On the geometry of differential privacy", Proc. 42nd ACM STOC (2010), 705–714, [https://doi.org/10.1145/1806689.1806786](https://doi.org/10.1145/1806689.1806786) (Theorem 1.1 (lower bound, Theorem 3.3), Theorem 4.3 (K-norm mechanism), Theorem 1.3 (random matrices), and Theorems 1.5–1.6, numbered as in the full version).
