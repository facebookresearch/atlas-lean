# Tight bounds for learning a mixture of two Gaussians

Hardt and Price determined the sample complexity of learning the parameters of a mixture of two univariate Gaussians: order sigma to the twelfth over epsilon to the twelfth samples are necessary and sufficient in the worst case, with a different rate when the components are well separated.

**Theorem (Hardt–Price, 2015).** Let $F = wN(\mu_1, \sigma_1^2) + (1 - w)N(\mu_2, \sigma_2^2)$ be a mixture of two univariate Gaussians with overall variance $\sigma^2 = \operatorname{Var}(F)$ and with weight bounded away from zero, $w, 1 - w \ge w_0$ for a fixed constant $w_0 > 0$. For $0 < \varepsilon < 1$, say that an algorithm learns $F$ to accuracy $\varepsilon$ if, with probability at least $2/3$, it outputs $\hat\mu_1, \hat\mu_2, \hat\sigma_1^2, \hat\sigma_2^2$ such that, for some matching of the components, $|\hat\mu_j - \mu_j| \le \varepsilon\sigma$ and $|\hat\sigma_j^2 - \sigma_j^2| \le \varepsilon^2\sigma^2$ for $j = 1, 2$. Then $\Theta(\varepsilon^{-12})$ samples are necessary and sufficient in the worst case (the constants depending on $w_0$), and there is an efficient algorithm achieving this based on the first six moments. When the components are well separated relative to $\varepsilon$, $\tilde O(\varepsilon^{-2})$ samples suffice. Without the lower bound on the weights, the weights themselves cannot be recovered: identical components with different weights induce the same distribution.

## Expansion

Upper bound: estimate the first six moments of $F$ to accuracy $O(\varepsilon^6\sigma^k)$ using $O(\varepsilon^{-12})$ samples, and solve Pearson's polynomial system for the parameters; a stability analysis of the system shows that parameters within the stated accuracies are determined by moments within these tolerances. Lower bound: construct two mixtures whose first five moments agree exactly and whose sixth moments differ by $\Theta(\varepsilon^6)$, with parameters differing by more than the accuracy; their squared Hellinger distance is $O(\varepsilon^{12})$, which forces $\Omega(\varepsilon^{-12})$ samples to distinguish them.

Key unstated prerequisites needed before this node is ready for formalization:

- Pearson's method of moments for two-component Gaussian mixtures and the stability of its polynomial system.
- Moment matching constructions and Hellinger-distance lower bounds.
- The role of the weight lower bound $w_0$ in identifiability.

## Depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Proof depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Sources

- M. Hardt and E. Price, "Tight bounds for learning a mixture of two Gaussians", Proceedings of the 47th ACM Symposium on Theory of Computing (STOC 2015), 753–760, [doi:10.1145/2746539.2746579](https://doi.org/10.1145/2746539.2746579) (Theorem 3.10 and Corollary 3.3 for the upper bounds, and the matching lower bound).
