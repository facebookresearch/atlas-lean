# Wu-Jiang existence of essential components

Wu and Jiang showed that every finite game has an essential component of Nash equilibria, a connected set of equilibria that cannot be eliminated by any small perturbation of payoffs, and that generic games have only essential equilibria.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. Let $\Gamma=\mathbb{R}^{n|S|}$ be the space of payoff vectors with the Euclidean norm and $d$ the Euclidean metric on $\Sigma$. A connected component $C$ of $\operatorname{NE}(G)$ is essential if for every $\gamma>0$ there is $\delta>0$ such that every game $G'$ with $\|G'-G\|<\delta$ has an equilibrium $\sigma'$ with

$$
\min_{\sigma\in C}d(\sigma',\sigma)<\gamma.
$$

An equilibrium is essential if the singleton containing it has this property.

**Theorem (Wu–Jiang 1962).** Every finite normal-form game has at least one essential component of its Nash equilibrium set. Moreover, the games all of whose equilibria are essential form a dense residual subset of $\Gamma$.

## Expansion

- The Nash correspondence $G\mapsto\operatorname{NE}(G)$ is upper hemicontinuous with nonempty compact values, so the whole equilibrium set is essential.
- Fort's lemma on essential fixed points shows that if no component were essential, a covering argument over the finitely many neighborhoods of components would produce a nearby game without equilibria, contradicting Nash's theorem.
- Generic essentiality follows from Fort's theorem that an upper hemicontinuous compact-valued correspondence is lower hemicontinuous on a residual set, at whose points every equilibrium is essential.

## Depends on

None.

## Proof depends on

None.

## Sources

- Wu, W.-T., and Jiang, J.-H. (1962). Essential equilibrium points of n-person non-cooperative games. Scientia Sinica 11, 1307-1322.
- [Kohlberg, E., and Mertens, J.-F. (1986). On the strategic stability of equilibria. Econometrica 54, 1003-1037](https://doi.org/10.2307/1912320)
