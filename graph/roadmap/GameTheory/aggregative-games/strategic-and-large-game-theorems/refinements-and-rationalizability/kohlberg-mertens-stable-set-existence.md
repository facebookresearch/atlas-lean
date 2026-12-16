# Kohlberg-Mertens existence and properties of stable sets

Kohlberg and Mertens prove that strategically stable sets exist in every finite game within a single component of equilibria, and that they satisfy invariance, iterated dominance and a forward-induction property.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. KM-stable sets are minimal closed sets of Nash equilibria with an equilibrium of every slightly strategy-perturbed game nearby. A strategy $s_i$ is an inferior response at a set $S$ of profiles if $u_i(s_i,\sigma_{-i})<u_i(\sigma)$ for every $\sigma\in S$. For a game $G'$ obtained from $G$ by deleting a pure strategy, identify profiles of $G'$ with profiles of $G$ that give the deleted strategy probability zero.

**Theorem (Kohlberg–Mertens 1986).**

1. Existence: every finite game has a KM-stable set contained in a single connected component of $\operatorname{NE}(G)$.
2. Invariance: KM-stable sets depend only on the reduced normal form; adding or deleting a pure strategy that duplicates a mixed strategy maps stable sets to stable sets.
3. Iterated dominance and forward induction: if $S$ is KM-stable in $G$ and $G'$ is obtained by deleting a weakly dominated strategy, or a strategy that is an inferior response at $S$, then

$$
S\supseteq S'\quad\text{for some KM-stable set }S'\text{ of }G'.
$$

## Expansion

- By the structure theorem the graph of the Nash correspondence over payoff space is homeomorphic to that space, so the projection has degree one; transporting this to strategy perturbations shows some component of $\operatorname{NE}(G)$ is essential for them.
- Among closed subsets of that component with the stability property, Zorn's lemma gives a minimal one, since the property passes to intersections of chains by compactness.
- Invariance follows because duplicate strategies induce the same perturbed games up to reparametrization; deleting a dominated or inferior strategy corresponds to perturbations putting minimal weight on it, which keeps equilibria near $S$.

## Depends on

- [Strategically stable set (Kohlberg-Mertens)](strategically-stable-set.md)

## Proof depends on

None.

## Sources

- [Kohlberg, E., and Mertens, J.-F. (1986). On the strategic stability of equilibria. Econometrica 54, 1003-1037](https://doi.org/10.2307/1912320)
