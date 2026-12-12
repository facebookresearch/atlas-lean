# Heilmann-Lieb Absence of Phase Transitions in Monomer-Dimer Systems

The monomer-dimer partition function of any finite graph with nonnegative dimer weights has all its zeros in the monomer activity on the imaginary axis. Hence lattice monomer-dimer free energies are analytic for all positive monomer activities: there is no phase transition.

(a) Let $G = (V, E)$ be a finite simple graph and $w : E \to [0, \infty)$ dimer weights. A matching is a set $M \subset E$ of pairwise disjoint edges. The monomer-dimer partition function is the polynomial

$$
Z_G(x) = \sum_{M \text{ matching}} x^{|V| - 2|M|} \prod_{e \in M} w_e
$$

in the monomer activity $x$. Then every zero $\zeta \in \mathbb{C}$ of $Z_G$ satisfies $\operatorname{Re} \zeta = 0$.

(b) Let $d \ge 1$, $\Lambda_L = \{1, \dots, L\}^d$ with its nearest-neighbour edges, and constant dimer weight $w > 0$. Then for every $x > 0$ the limit

$$
f(x) = \lim_{L \to \infty} L^{-d} \log Z_{\Lambda_L}(x)
$$

exists, and there is a holomorphic function $\tilde f$ on the half-plane $\{ x \in \mathbb{C} : \operatorname{Re} x > 0 \}$ such that $L^{-d} \log Z_{\Lambda_L} \to \tilde f$ uniformly on compact subsets, using the branch of the logarithm that is real on $(0, \infty)$, and $\tilde f = f$ on $(0, \infty)$. In particular $f$ and the monomer density $x f'(x)$ are real-analytic on $(0, \infty)$.

## Context

Monomer-dimer models describe adsorption of diatomic molecules on surfaces, mixtures of monomers and dimers on lattices, and close-packed dimer coverings related to resonance structures in aromatic hydrocarbons. The theorem shows that, unlike lattice gases with attractions, these systems never undergo a phase transition at positive monomer activity and temperature.

## Depends on

None.

## Proof depends on

- [Yang-Lee Theorem on Analyticity of the Pressure](yang-lee-analyticity-of-pressure.md)

## Expansion

For (a), write $Z_G(x) = \sum_k m_k x^{|V| - 2k}$ with $m_k \ge 0$, so it suffices to show that the matching polynomial in $y = x^2$ has only real nonpositive roots. Heilmann and Lieb prove the vertex recursion $Z_G(x) = x Z_{G - v}(x) + \sum_{u \sim v} w_{uv} Z_{G - u - v}(x)$ and show by induction that $Z_G$ and $Z_{G - v}$ have real interlacing roots in the variable $\mathrm{i} x$; more generally $Z_G \neq 0$ whenever every vertex activity has positive real part. For (b), super- and sub-additivity of $\log Z_{\Lambda}$ under splitting boxes gives existence of the limit for $x > 0$. The polynomials $Z_{\Lambda_L}$ have nonnegative coefficients and degree $L^d$, and by (a) they have no zeros in the simply connected right half-plane, so the Yang-Lee theorem with $V_L = L^d$, $I = (0, \infty)$ and $z_0 = 1$ gives locally uniform convergence to a holomorphic limit and real-analyticity on $(0, \infty)$; convergence of derivatives gives the monomer density. Prerequisites are matchings of finite graphs, the vertex recursion and interlacing of real-rooted polynomials, and additivity estimates for lattice partition functions.

## Sources

- [O. J. Heilmann and E. H. Lieb, Theory of monomer-dimer systems, Commun. Math. Phys. 25 (1972), 190-232](https://doi.org/10.1007/BF01877590)
