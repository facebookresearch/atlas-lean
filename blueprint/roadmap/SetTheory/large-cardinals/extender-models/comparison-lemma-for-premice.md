# The comparison lemma for iterable premice

Comparison is the most important use of iterability. Two sufficiently iterable premice can be iterated until one becomes an initial segment of the other, and the one that lands below is mapped elementarily, without dropping, into its final model.

Iteration trees, strategies and dropping are as on [iteration trees and iteration strategies](iteration-trees-and-iteration-strategies.md); premice and $k$-soundness as on [fine extender sequences and premice](fine-extender-sequences-and-premice.md). For a cardinal $\theta$, $\theta^+$ is its cardinal successor.

**Theorem (comparison lemma).** Let $k \le \omega$ and let $\mathcal M$ and $\mathcal N$ be $k$-sound premice of cardinality at most $\theta$. Suppose $\Sigma$ and $\Gamma$ are $(k, \theta^+ + 1)$-iteration strategies for $\mathcal M$ and $\mathcal N$ respectively. Then there are iteration trees $\mathcal T$ on $\mathcal M$ played according to $\Sigma$ and $\mathcal U$ on $\mathcal N$ played according to $\Gamma$, with last models $\mathcal M^{\mathcal T}_\alpha$ and $\mathcal M^{\mathcal U}_\eta$, such that either

1. the branch $[0, \alpha]_T$ does not drop in model or degree, and $\mathcal M^{\mathcal T}_\alpha \trianglelefteq \mathcal M^{\mathcal U}_\eta$; or
2. the branch $[0, \eta]_U$ does not drop in model or degree, and $\mathcal M^{\mathcal U}_\eta \trianglelefteq \mathcal M^{\mathcal T}_\alpha$.

In the first case $i^{\mathcal T}_{0,\alpha} : \mathcal M \to \mathcal M^{\mathcal T}_\alpha$ exists and is a $k$-embedding, so $\mathcal M$ has been compared with $\mathcal N$ and found to be no stronger.

**Idea of the proof.** One *iterates away the least disagreement*. Given the trees built so far, with last models $\mathcal P$ and $\mathcal Q$, stop if one is an initial segment of the other. Otherwise let $\lambda$ be least with $\mathcal J^{\mathcal P}_\lambda \neq \mathcal J^{\mathcal Q}_\lambda$; the top extenders of these two levels differ. On each side whose top extender at $\lambda$ is non-empty, apply that extender according to the rules of the game; at limit stages the strategies $\Sigma$ and $\Gamma$ supply branches. Agreement between models along each tree, the initial segment condition on fine extender sequences, and a reflection argument show that the process stops before stage $\theta^+$. Analysing the final stage then shows that the side ending lower does not drop.

**A consequence.** If $\mathcal M$ and $\mathcal N$ are $\omega$-sound, $(\omega, \omega_1 + 1)$-iterable, and $\rho_\omega(\mathcal M) = \rho_\omega(\mathcal N) = \omega$, then $\mathcal M \trianglelefteq \mathcal N$ or $\mathcal N \trianglelefteq \mathcal M$. Such mice are countable, so they can be compared. The side that ends lower does not move: a non-dropping branch from that mouse would apply an extender over it with critical point below $\rho_\omega = \omega$, and there is none. If the other side moved, its last model would not be $\omega$-sound, so the lower mouse is a proper initial segment of it and is countable there, and this gives the conclusion.

## Depends on

- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md)
- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md)

## Proof depends on

- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md)
- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md)

## Expansion

- Missing proof subresult: agreement of models along an iteration tree (source Lemma 3.5, proved in the source during the description of the game).
- Missing proof subresult: preservation of degree, projecta, standard parameters and cores along non-dropping branches (source Theorem 3.8; proof omitted there, referred to Mitchell–Steel 1994, 4.7), using Lemma 2.23 (Mitchell–Steel 4.5–4.6).
- Missing proof subresult: termination of the comparison process before θ⁺, which uses the initial segment condition of fine extender sequences and a reflection argument (source pp. 28–31).
- Missing definitions inherited from the premouse page: n-soundness for n > 1 (Mitchell–Steel 1994, §2).

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §3.2, Definition 3.10 and Theorem 3.11 (the Comparison Lemma) with its proof (pp. 27–31); Corollary 3.12 with its proof (p. 31); §3.2, the opening sentence on comparison as the most important use of iterability (p. 27); §2.2, the remark on p. 12 that the initial segment condition is crucial for termination; §2.4, Definition 2.20 for the k-embeddings of the theorem (p. 19); §2.3, Definition 2.17 for ρ_ω (pp. 17–18). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
