# Marx-Swinkels order independence of iterated weak dominance

Marx and Swinkels show that iterated deletion of weakly dominated strategies is essentially order independent in games where indifference of the deciding player transfers to all players: all full reductions coincide up to redundant strategies and renaming.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. The game satisfies transference of decisionmaker indifference (TDI) if for every player $i$, all $s_i,s_i'\in S_i$ and every $s_{-i}$,

$$
u_i(s_i,s_{-i})=u_i(s_i',s_{-i})\ \Longrightarrow\ u_j(s_i,s_{-i})=u_j(s_i',s_{-i})\ \text{for all }j\in N.
$$

A full reduction by weak dominance is a finite sequence of games, each obtained from the previous one by deleting one or more pure strategies weakly dominated there by some mixed strategy, ending in a game with no weakly dominated strategy.

**Theorem (Marx–Swinkels 1997).** If $G$ satisfies TDI, any two full reductions of $G$ by weak dominance are the same game up to the addition or deletion of redundant strategies, those duplicating mixed strategies of the same player, and a renaming of strategies.

## Expansion

- Under TDI, a strategy weakly dominated by a mixed strategy is equivalent for all players to that mixed strategy wherever the dominance is not strict, which controls how deletions interact.
- Prove a diamond lemma: if two different deletions are available, both reductions can be continued to games equivalent up to redundant strategies.
- Since reductions terminate, a Newman-type argument extends local confluence to the uniqueness of full reductions up to equivalence.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Marx, L. M., and Swinkels, J. M. (1997). Order independence for iterated weak dominance. Games and Economic Behavior 18, 219-245](https://doi.org/10.1006/game.1997.0525)
