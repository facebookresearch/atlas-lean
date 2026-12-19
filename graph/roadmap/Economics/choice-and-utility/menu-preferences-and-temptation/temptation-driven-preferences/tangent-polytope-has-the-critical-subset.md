# The tangent polytope inherits the finite critical subset

_Setting._ Let $K \ge 2$, let the prizes be $B = \{0, \dots, K-1\}$, and identify $\Delta(B)$ with the probability vectors in $\mathbb R^K$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus) with the Hausdorff metric, and let $\mathrm{StrictPref}$ be a binary relation on $X$ satisfying _weak order_ ($\mathrm{StrictPref}$ is asymmetric and negatively transitive), _continuity_ (for every menu $x$ the sets $\{x' : x' \mathrel{\mathrm{StrictPref}} x\}$ and $\{x' : x \mathrel{\mathrm{StrictPref}} x'\}$ are open in the Hausdorff topology) and _independence_ (if $x \mathrel{\mathrm{StrictPref}} x'$, then $\lambda x + (1-\lambda) z \mathrel{\mathrm{StrictPref}} \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$, where

$$\lambda x + (1-\lambda) z = \{\lambda\beta' + (1-\lambda)\beta'' : \beta' \in x, \beta'' \in z\}$$

); $\sim$ is the induced indifference. Let $S_K = \{s \in \mathbb R^K : \sum_k s_k = 0,\ \sum_k s_k^2 = 1\}$.

_Construction._ Let $x^*$ be a set $\{\beta \in \Delta(B) : \|\beta - c\| \le \rho\}$ with $\rho > 0$ and centre $c \in \Delta(B)$, contained in the relative interior of $\Delta(B)$. For $\beta$ on its relative boundary let $g(\beta) \in S_K$ be the unique $s$ such that $\beta$ is the unique maximizer of $\alpha \cdot s$ over $\alpha \in x^*$. Let $x_c$ be a finite subset of the relative boundary of $x^*$ that is critical for $x^*$, and let

$$x = \bigcap_{\beta \in x_c} \{\alpha \in \Delta(B) : \alpha \cdot g(\beta) \le \beta \cdot g(\beta)\},$$

the polytope cut out by the hyperplanes tangent to $x^*$ at the points of $x_c$.

A set $x' \subseteq \operatorname{conv}(z)$ is _critical_ for a set $z$ if $y \sim z$ for every menu $y$ with $x' \subseteq \operatorname{conv}(y) \subseteq \operatorname{conv}(z)$.

**Lemma.** $x_c$ is critical for $x$, and $x \sim x^*$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix B, pp. 958–960: the construction of $S_K$, $\sigma$, $x^*$, $x_c$, $g$ and $S^*$; equation (B1); Lemma 3 with Claim 1 and their proofs. The source says $x_c \subset x$ and that $x_c$ may be taken on the boundary of $x^*$ (p. 958); the page assumes the latter.
    - The page takes $x^*$, the source's "sphere in the interior of $\Delta(B)$", to be a closed Euclidean ball of radius $\rho > 0$ relative to the affine hull of $\Delta(B)$.
