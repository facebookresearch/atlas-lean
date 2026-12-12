# Mertens–Zamir universal type space theorem

Harsanyi modeled incomplete information by types, but a player's type must encode beliefs about the state of nature, beliefs about the other players' beliefs, and so on without end. Mertens and Zamir (1985) showed that this infinite regress closes up: the coherent hierarchies of beliefs that are commonly known to be coherent form a compact space of types in which each type is identified with a belief about the state and the other players' types, and every type space, however it is constructed, maps uniquely into this universal one.

## Statement

Let $\Theta$ be a nonempty compact Hausdorff space and $N=\lbrace 1,\dots,n\rbrace$ a finite set of players, and let $X^k_i$ and belief hierarchies be as in the companion definitions. For every type space $(T_i,\beta_i)_{i\in N}$ over $\Theta$, define for each type its hierarchy of beliefs inductively by $\varphi^1_i(t_i)=(\psi^0_i)_{\ast}\beta_i(t_i)\in\Delta(X^0_i)$ and $\varphi^{k+1}_i(t_i)=(\psi^k_i)_{\ast}\beta_i(t_i)\in\Delta(X^k_i)$, where $\psi^0_i(\theta,t_{-i})=\theta$ and

$$
\psi^k_i(\theta,t_{-i})=\big(\psi^{k-1}_i(\theta,t_{-i}),(\varphi^k_j(t_j))_{j\ne i}\big)\in X^k_i .
$$

1. **Coherent hierarchies.** For each player $i$, the set $H_i$ of coherent belief hierarchies is a compact Hausdorff space, and there is a canonical homeomorphism between $H_i$ and $\Delta\big(\Theta\times\prod_{j\ne i}\prod_{k\ge 0}\Delta(X^k_j)\big)$ that maps a coherent hierarchy to the unique measure whose marginals are its finite-order beliefs.
2. **Universal belief space.** Let $T^{\ast}_i\subseteq H_i$ be the set of coherent hierarchies of player $i$ under which coherence of all players' hierarchies is common certainty, that is, which assign probability one to the other players having coherent hierarchies, to those hierarchies assigning probability one to the same event, and so on at every finite level. Then each $T^{\ast}_i$ is a nonempty compact Hausdorff space, and the canonical map restricts to a homeomorphism

    $$
    \beta^{\ast}_i\colon T^{\ast}_i\to\Delta(\Theta\times T^{\ast}_{-i}),\quad T^{\ast}_{-i}=\prod_{j\ne i}T^{\ast}_j .
    $$

3. **Universality.** $(T^{\ast}_i,\beta^{\ast}_i)_{i\in N}$ is a universal type space over $\Theta$: for every type space $(T_i,\beta_i)_{i\in N}$ over $\Theta$, the maps $t_i\mapsto(\varphi^1_i(t_i),\varphi^2_i(t_i),\dots)$ take values in $T^{\ast}_i$ and form the unique morphism into $(T^{\ast}_i,\beta^{\ast}_i)_{i\in N}$.

## Depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)
- [Common knowledge at a state](../../noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)

## Proof depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)

## Expansion

- Kolmogorov extension for regular probability measures on inverse limits of compact Hausdorff spaces: a coherent sequence of measures on the spaces $X^k_i$ extends uniquely to their inverse limit, and the extension map is a homeomorphism for the weak-$\ast$ topologies.
- Continuity of image measure maps and of marginal maps on spaces of regular probability measures, giving compactness of $H_i$ and closedness of each level of the common certainty condition.
- Show that $T^{\ast}_i$ is the intersection of a decreasing sequence of nonempty compact sets, and that the extension of a hierarchy in $T^{\ast}_i$ is concentrated on $\Theta\times T^{\ast}_{-i}$.
- Universality: the hierarchies induced by any type space are coherent and commonly certain to be coherent, the induced maps are continuous and belief preserving, and two morphisms agreeing on all finite-order beliefs coincide.

## Sources

- Jean-François Mertens and Shmuel Zamir, "Formulation of Bayesian analysis for games with incomplete information", *International Journal of Game Theory* 14(1):1–29, 1985, [doi:10.1007/bf01770224](https://doi.org/10.1007/bf01770224).
