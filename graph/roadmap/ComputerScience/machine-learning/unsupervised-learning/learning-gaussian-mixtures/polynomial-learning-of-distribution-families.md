# Polynomial learning of distribution families

Belkin and Sinha proved that families of distributions whose moments are polynomial in the parameters, including mixtures of any fixed number of Gaussians, can be learned to accuracy epsilon with a polynomial number of samples, using algebraic geometry of the moment map.

**Theorem (Belkin–Sinha, 2010).** Let $\{p_\theta : \theta \in \Theta\}$ be a family of distributions on $\mathbb{R}^n$ indexed by a compact semialgebraic set $\Theta \subset \mathbb{R}^m$, such that every moment $\mathbb{E}_{p_\theta}[x^\alpha]$ is a polynomial in $\theta$ and each $p_\theta$ is determined by its moments. Let $E(\theta) = \{\omega \in \Theta : p_\omega = p_\theta\}$ and define the *extended neighbourhood* (Eq. (1) of the source)

$$
N(\theta, \varepsilon) = \{\omega \in \Theta : \exists\, \omega', \theta' \in \Theta,\ 0 < \varepsilon' < \varepsilon,\ \|\omega - \omega'\| < \varepsilon',\ \omega' \in E(\theta'),\ \|\theta' - \theta\| < \varepsilon - \varepsilon'\} :
$$

a small move from $\theta$, then a parameter with the same distribution, then another small move. Then (Theorem 2.8) there is an algorithm that, given $\varepsilon, \delta \in (0, 1)$ and $N$ i.i.d. samples from $p_\theta$, outputs with probability at least $1 - \delta$ a parameter $\hat\theta \in N(\theta, \varepsilon)$, provided $N \ge P(1/\varepsilon, 1/\delta, B)$ for a polynomial $P$ depending only on the family, where $\Theta$ lies in a ball of radius $B$. This is weaker than closeness to the exact fibre $E(\theta)$: for $\Theta = [0, 1] \cup [2, 3]$ and $p_\theta = \mathrm{Bernoulli}(1/2 + \theta(\theta - 2)/12)$, the parameters $h$ and $2 + h$ have singleton fibres in different intervals but distributions converging to the same law as $h \to 0$, so no fixed sample size can locate the fibre to accuracy $1/4$ uniformly. With the radius of identifiability $R(\theta)$, the supremum of $r$ such that distinct parameters within $r$ of $\theta$ have distinct distributions, Corollary 2.10 upgrades the guarantee: for identifiable $\theta$ the output is within $\min(\varepsilon, R(\theta))$ of $\theta$, using a number of samples polynomial in $\max(1/\varepsilon, 1/R(\theta))$, $1/\delta$ and $B$, and Corollary 2.11 gives the same up to a finite fibre $E(\theta) = \{\theta_1, \ldots, \theta_k\}$ with $\min_j R(\theta_j)$ in place of $R(\theta)$. In particular, for every fixed $k$ and $n$, the family of mixtures $\sum_{i=1}^kw_iN(\mu_i, \Sigma_i)$ with parameters ranging over a compact semialgebraic set (weights in the simplex, bounded means, covariances with eigenvalues in a fixed interval $[a, b] \subset (0, \infty)$) satisfies these hypotheses, so its parameters are learned in the sense of the extended neighbourhood with polynomially many samples in $1/\varepsilon$. Equivalence is in general coarser than permutation of components: equal components with weights $(1/2, 1/2)$ and $(1/4, 3/4)$ give the same distribution. On a subfamily with weights bounded below and components pairwise distinct by a fixed margin, equivalence is exactly permutation of the components, the fibres are finite, and their radii of identifiability are bounded below in terms of the weight and separation bounds, so by Corollary 2.11 the weights, means and covariances are recovered to accuracy $\varepsilon$ up to permutation.

## Expansion

Since each $p_\theta$ is determined by its moments, two parameters are equivalent exactly when all their moments agree, and by Hilbert's basis theorem the moments up to some finite degree $D$ already determine all of them, so the moment map $\Phi(\theta) = (\mathbb{E}_{p_\theta}x^\alpha)_{|\alpha| \le D}$ separates equivalence classes. Because $\Phi$ is polynomial on a compact semialgebraic set, a Łojasiewicz-type argument through quantifier elimination (Theorem 2.5) gives a quantitative inverse in terms of the extended neighbourhood: if all moments up to degree $D$ of $\theta$ and $\hat\theta$ differ by less than $\eta$, then $\hat\theta \in N(\theta, C\eta^{c})$ for constants $C, c > 0$ depending on the family; the conclusion is membership in the extended neighbourhood, not closeness to $E(\theta)$. Estimating the moments to accuracy $\eta = (\varepsilon/C)^{1/c}$ needs polynomially many samples in $1/\varepsilon$ (moments of bounded degree have bounded variance on the compact family), and a search over a fine grid of $\Theta$, or a semialgebraic optimization, finds $\hat\theta$ whose moments match the empirical ones.

Key unstated prerequisites needed before this node is ready for formalization:

- Compact semialgebraic parameter sets, polynomial moment maps, and the reduction of moment identifiability to finitely many moments via Hilbert's basis theorem.
- A Łojasiewicz-type inequality giving a polynomial inverse modulus for the moment map up to equivalence.
- Concentration of empirical moments of bounded degree, and the identification of equivalence classes for Gaussian mixtures with weights bounded below and separated components.

## Depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Proof depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Sources

- M. Belkin and K. Sinha, "Polynomial learning of distribution families", Proceedings of the 51st IEEE Symposium on Foundations of Computer Science (FOCS 2010), 103–112, [doi:10.1109/FOCS.2010.16](https://doi.org/10.1109/FOCS.2010.16) (Eq. (1), the extended neighbourhood; Theorem 2.5; Theorem 2.8, learning into the extended neighbourhood; Definition 2.9 and Corollaries 2.10 and 2.11 for the radius of identifiability; arXiv:1004.4864).
