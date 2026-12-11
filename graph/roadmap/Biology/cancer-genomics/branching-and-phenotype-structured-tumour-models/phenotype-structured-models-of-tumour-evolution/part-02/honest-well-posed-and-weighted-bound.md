# Honest Fokker–Planck evolution and weighted bound of the drift–division tumour model

Let
$G$ be a daughter-trait density (`DaughterDensity`: a symmetric probability density on
$[0, \infty)^2$ with marginal $g$) that satisfies, for some $b > 0$ and $\beta \ge 3$, the decay
bound (`DaughterDensity.DecayBound`)

$$G(y, z) \le b\,[\psi_{\beta+1}(y)\psi_\beta(z) + \psi_\beta(y)\psi_{\beta+1}(z)]
\qquad (y, z \ge 0), \qquad \psi_\beta(y) = (1 + y)^{-\beta}.$$

Let $m_0 = \frac{(\beta - 1)(b - \beta)}{2\beta - 5}$ if $b > \beta$ and $m_0 = 0$ otherwise
(`honestyThreshold`), and let the death rate satisfy $m > m_0$ (so $m > 0$). Write
$E = L^1(\lambda)$ for the state space over the Lebesgue–Poisson measure $\lambda$, and $L$ for
the Fokker–Planck generator on its domain $D(A) = W \cap E_m$ (`generatorGraph`),

$$(Lf)(\gamma) = (Df)(\gamma) + m\int_0^\infty f(\gamma \cup x)\,dx - m|\gamma|\,f(\gamma) +
2\sum_{\{x, y\} \subset \gamma} G(x, y)\,f(\gamma \setminus \{x, y\} \cup 0).$$

For $\alpha, \sigma > 0$ write (`weightedNorm`)

$$\|f\|_{\alpha,\sigma} = \int |f(\gamma)|\,\Big(1 + \sigma|\gamma| +
\sum_{x \in \gamma} e^{-\alpha x}\Big)\,\lambda(d\gamma).$$

Then:

1. **Closability.** The closure of the graph of $L$ on $D(A)$ in $E \times E$ is the graph of an
   operator $\bar L$: two of its pairs with the same first component have the same second
   component. The source presupposes this when it takes classical solutions in the domain of
   the closure of $L$.
2. **Honest well-posedness.** For every initial probability density $f_0 \in D^+_1(A)$
   (`IsInitialDensity`: $f_0 \in D(A)$, $f_0 \ge 0$, $\|f_0\| = 1$) there is a classical solution
   $t \mapsto f_t$ of $\frac{d}{dt} f_t = \bar L f_t$ on $[0, \infty)$ with this initial value
   (`IsClassicalSolution`: continuously differentiable on $[0, \infty)$, with values in the domain
   of $\bar L$), and for every $t \ge 0$, $f_t \ge 0$ and $\|f_t\| = 1$: no probability mass is
   lost. It is the only positive classical solution with initial value $f_0$.
3. **Weighted bound.** If moreover $m > m_1 = \max\{m_0, m_*\}$ (`stabilityThreshold`), where
   $m_* > 0$ solves $2\int_0^\infty e^{-m_*y} g(y)\,dy = 1$
   (`DaughterDensity.extinctionThreshold`), then for every $f_0 \in D^+_1(A)$ and every positive
   classical solution $f$ with initial value $f_0$ there are $\alpha > 0$ and $\sigma > 0$ with
   $\|f_t\|_{\alpha,\sigma} \le \|f_0\|_{\alpha,\sigma}$ for all $t > 0$.

The norm in item 3 is finite for $f_0 \in D(A)$ (`weightedNorm_lt_top`), and it bounds
$\sigma$ times the expected number of cells (`expectedSize_le_weightedNorm`), so the expected
number of cells stays bounded by $\sigma^{-1}\|f_0\|_{\alpha,\sigma}$ for all times. As in the
statement of the source, $\alpha$ and $\sigma$ are given after $f_0$. The domain $D(A)$, its
regular representatives and the terms of $L$ are those of the model module, following formulas
(3.8)–(3.27) of the source.

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, Theorem 3.3, with formulas (3.21), (3.27)–(3.31) and the notion of classical solution stated before it, <https://arxiv.org/abs/2003.09342>.
