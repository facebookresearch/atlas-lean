# Mertens' stable sets: existence and basic properties

Mertens reformulated strategic stability using homological essentiality of the equilibrium graph over perturbations; the resulting stable sets exist in every finite game and satisfy the main normative requirements on solutions, including admissibility and backward induction.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. For small $\delta>0$ let $P_\delta$ be a closed ball of strategy perturbations $\eta$, where in the perturbed game $G_\eta$ player $i$ must play each $s_i$ with probability at least $\eta_i(s_i)$, and let $\partial P_\delta$ be its boundary sphere. Let $E_\delta$ be the graph $\{(\eta,\sigma):\eta\in P_\delta,\ \sigma\in\operatorname{NE}(G_\eta)\}$ with projection $p:E_\delta\to P_\delta$. A closed set $S\subseteq\operatorname{NE}(G)$ is Mertens-stable if it is minimal among closed sets for which, for every neighborhood $V$ of $S$ and all small $\delta$, the restriction of $p$ to $E_\delta\cap(P_\delta\times V)$, as a map of pairs over $(P_\delta,\partial P_\delta)$, is essential in Čech cohomology; see Mertens (1989) for the precise formulation.

**Theorem (Mertens 1989).** Every finite game has a Mertens-stable set, and Mertens-stable sets satisfy:

1. connectedness: each is connected, hence lies in one component of $\operatorname{NE}(G)$;
2. invariance: they depend only on the reduced normal form, so adding or deleting pure strategies that duplicate mixed strategies leaves them unchanged;
3. admissibility: no equilibrium in a stable set uses a weakly dominated strategy;
4. iterated dominance: a stable set contains a stable set of the game obtained by deleting a weakly dominated strategy;
5. backward induction: a stable set contains a proper equilibrium of $G$;
6. small worlds and decomposition: stable sets of a game embedded as an independent subgame of a larger game are projections of stable sets of the larger game, and stable sets of a product of independent games are products of stable sets.

This reformulation strengthens the program of strategically stable sets of Kohlberg and Mertens.

## Expansion

- Existence: by the Kohlberg–Mertens structure theorem the projection of the equilibrium graph over a perturbation ball has degree one; continuity of Čech cohomology and Zorn's lemma give a minimal closed set carrying an essential part.
- Invariance and small worlds hold because essentiality depends only on the equilibrium graph over perturbations, which duplicate strategies and independent embeddings do not change.
- Admissibility, iterated dominance and the proper-equilibrium property follow by restricting to special perturbation families, the last via ranked $\varepsilon$-proper perturbations, on which essentiality forces equilibria near the set.

## Depends on

- [Proper equilibrium](proper-equilibrium.md)
- [Strategically stable set (Kohlberg-Mertens)](strategically-stable-set.md)

## Proof depends on

- [Myerson's existence of proper equilibria](myerson-proper-equilibrium-existence.md)

## Sources

- [Mertens, J.-F. (1989). Stable equilibria: a reformulation. Part I. Definition and basic properties. Mathematics of Operations Research 14, 575-625](https://doi.org/10.1287/moor.14.4.575)
