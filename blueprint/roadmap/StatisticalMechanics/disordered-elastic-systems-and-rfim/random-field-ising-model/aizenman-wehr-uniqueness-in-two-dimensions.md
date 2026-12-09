# Aizenman–Wehr uniqueness of Gibbs states in two dimensions

In dimensions $d \le 2$, any i.i.d. quenched random field with finite variance and non-degenerate law destroys the ferromagnetic phase transition of the nearest-neighbor Ising model: the infinite-volume Gibbs state is almost surely unique at every temperature $\beta > 0$.

Let $d \in \{1, 2\}$, let $\beta > 0$, $J > 0$, $\epsilon > 0$, and let $h = (h_x)_{x \in \mathbb{Z}^d}$ be an i.i.d. family of real-valued random variables with non-degenerate continuous law $\nu$ satisfying $\mathbb{E}[h_0^2] < \infty$ (more generally, Aizenman–Wehr (1990) covers arbitrary translation-invariant finite-range ferromagnetic interactions with continuous or finite-variance non-degenerate field laws under their regularity hypotheses).

**Theorem (Aizenman–Wehr, 1989, 1990).**

1. (Almost-sure uniqueness of DLR states in $d \le 2$.) For $\mathbb{P}$-almost every realization $h$ of the random fields, the extremal plus and minus Gibbs states coincide:

$$
\mu_{\beta, \epsilon h}^{+} = \mu_{\beta, \epsilon h}^{-} \qquad \mathbb{P}\text{-a.s.},
$$

and therefore the RFIM has a unique infinite-volume DLR Gibbs state at every $\beta > 0$ and every $\epsilon > 0$.

2. (Rounding of the first-order magnetization jump.) For every $\beta > 0$ and $\epsilon > 0$, the quenched free energy $f(\beta, \epsilon, B) := \lim_{L \to \infty} (\beta |\Lambda_L|)^{-1} \log Z_{\Lambda_L, \beta, \epsilon h + B}$ is continuously differentiable with respect to a uniform external magnetic field $B$ at $B = 0$, with zero spontaneous magnetization jump:

$$
\left.\frac{\partial f}{\partial B}\right|_{B = 0^+} - \left.\frac{\partial f}{\partial B}\right|_{B = 0^-} = \mathbb{E}\bigl[\mu_{\beta, \epsilon h}^{+}(\sigma_0) - \mu_{\beta, \epsilon h}^{-}(\sigma_0)\bigr] = 0.
$$

3. (Marginal contradiction in $d = 2$.) In $d = 1$, $L^{d-1} = 1 \ll L^{1/2}$ immediately contradicts the $\Omega(L^{1/2})$ lower bound whenever $m_* > 0$. In the marginal dimension $d = 2$, $L^{d-1} = L^{d/2} = L$; the contradiction arises because $L^{-1} F_{\Lambda_L}^{\mathrm{cond}}(h)$ is uniformly bounded by $8 J$ while its limiting distribution dominates a non-degenerate Gaussian of strictly positive variance $b^2 > 0$, whose support is unbounded.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): RFIM finite-volume specification and DLR Gibbs states
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): equivalence of Gibbs uniqueness with $m_* = \mathbb{E}[\mu^+(\sigma_0) - \mu^-(\sigma_0)] = 0$
- [Aizenman–Wehr free-energy fluctuation lower bound](aizenman-wehr-free-energy-fluctuation-bound.md): surface upper bound $O(L^{d-1})$ versus bulk Gaussian fluctuation lower bound $\Omega(L^{d/2})$

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): FKG monotonicity and translation covariance of extremal states $\mu_{\beta, \epsilon h}^{\pm}$
- [Aizenman–Wehr free-energy fluctuation lower bound](aizenman-wehr-free-energy-fluctuation-bound.md): unbounded Gaussian tail lower bound contradicting the uniform surface bound $8 J$ in $d = 2$

## Expansion

Break into: (1) construction of the translation-covariant joint measure (metastate) coupling the random field $h$ with the extremal states $(\mu^+, \mu^-)$ and finite-volume free-energy differences $G_{\Lambda_L}$; (2) proof of the sitewise FKG derivative identity $\partial G_{\Lambda_L}^\infty / \partial h_x = \epsilon(\mu^+(\sigma_x) - \mu^-(\sigma_x)) \ge 0$; (3) proof of the martingale central-limit / Laplace lower bound for $L^{-d/2} F_{\Lambda_L}^{\mathrm{cond}}$ when $m_* > 0$; (4) contradiction with the deterministic bound $|F_{\Lambda_L}^{\mathrm{cond}}| \le 4 d J L^{d-1}$ in $d = 1$ and $d = 2$ (using unbounded support of the Gaussian lower bound for $d = 2$).

## Sources

- M. Aizenman and J. Wehr, "Rounding of first-order phase transitions in systems with quenched disorder", *Physical Review Letters* 62 (1989), 2503–2506, [doi:10.1103/PhysRevLett.62.2503](https://doi.org/10.1103/PhysRevLett.62.2503).
- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, Theorem 1.1 and Corollary 1.2, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933).
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, Theorem 7.3.1, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
