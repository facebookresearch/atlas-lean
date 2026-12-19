# Finite-measure norm convergence of flow averages

**Theorem (Paulin, Théorème 1.7(iv); Théorème 2.2(4)).** Let $(X,\mathcal B,\mu)$ be a measure space with $\mu(X)<\infty$, and let $(\phi_t)_{t\in\mathbb R}$ be a jointly measurable flow on $X$ such that each $\phi_t$ preserves $\mu$. For a real observable $f\in L^1(X,\mu)$, choose a measurable representative. For $\mu$-almost every $x\in X$, the function $t\mapsto f(\phi_t x)$ is integrable on $[0,R]$ for every real $R>0$. For such $x$ set

$$B_R f(x)=\frac{1}{R}\int_0^R f(\phi_t x)\,dt.$$

For each $R>0$, this defines an element of $L^1(X,\mu)$ independently of the representative of $f$. Suppose $L:X\to\mathbb R$ is measurable and $B_R f(x)\to L(x)$ as $R\to\infty$ for $\mu$-almost every $x\in X$. Then $L\in L^1(X,\mu)$ and

$$\lim_{R\to\infty}\|B_R f-L\|_{L^1(X,\mu)}=0.$$

## Depends on

- [Measure Preserving Flow](../von-neumann-mean-ergodic-theorem/measure-preserving-flow.md)

## Proof depends on

- [Tonelli's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): gives almost-everywhere integrability on bounded time intervals and, with measure preservation, the bound $\|B_R f\|_{L^1(X,\mu)}\le\|f\|_{L^1(X,\mu)}$ uniformly in $R$.

## Sources

- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=16), 2022–23 M2 course, Théorème 1.7(iv), pp. 16–17 (norm convergence to the given almost-everywhere limit).
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=40), preliminary 2026–27 course, §2.2, Théorème 2.2(4), pp. 40–41 (norm convergence to the given almost-everywhere limit).
