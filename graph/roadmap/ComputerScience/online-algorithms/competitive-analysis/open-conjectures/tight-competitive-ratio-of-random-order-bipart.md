# Tight Competitive Ratio of Random-Order Online Bipartite Matching

What is the optimal competitive ratio $\rho^*$ of online algorithms for unweighted bipartite matching when the online vertices arrive in a uniformly random order? Known results place $\rho^*$ between about $0.696$ and $0.823$, and its exact value is unknown.

An instance is a finite bipartite graph $G=(L,R,E)$. The offline side $L$ is known in advance, and so is the number $|R|$. The vertices of $R$ arrive one at a time in the order of a uniformly random permutation $\pi$ of $R$; when $v\in R$ arrives, its neighbours in $L$ are revealed and the algorithm must irrevocably match $v$ to an unmatched neighbour or leave $v$ unmatched. An online algorithm may be randomized and may use only the information revealed so far. Let $\nu(G)$ be the maximum matching size and $A(G,\pi)$ the matching produced. The optimal random-order competitive ratio is

$$
\rho^*=\sup_{A}\ \inf_{G:\ \nu(G)\ge1}\ \frac{\mathbb{E}_{\pi,A}\big[|A(G,\pi)|\big]}{\nu(G)},
$$

where the supremum ranges over online algorithms and the infimum over all finite bipartite graphs, chosen before $\pi$ and the algorithm's coins. The question: determine $\rho^*$. A related question asks for the exact random-order ratio of the RANKING algorithm.

## What would settle it

An algorithm $A$ and a family of instances on which every online algorithm achieves ratio at most the guarantee of $A$, up to $o(1)$, would determine $\rho^*$. Improving either the lower bound $0.696$ or the upper bound $0.823$ would be progress.

## Status

As of 2026-12-12, Mahdian and Yan pose the random-order gap after proving their bound, and later work keeps it open in the versions cited; this page does not certify its present status. Karp, Vazirani and Vazirani prove that RANKING ([the RANKING algorithm](../../ranking-and-adwords/ranking-algorithm.md)) is $(1-1/e)$-competitive in adversarial order, which is optimal there. Mahdian and Yan show via strongly factor-revealing linear programs that RANKING is at least $0.696$-competitive under random arrivals, so $\rho^*\ge0.696$. Manshadi, Oveis Gharan and Saberi prove that no online algorithm exceeds $0.823$ in a related known-distribution model that also bounds $\rho^*$. Preprints from 2025 and 2026 claim the upper bound $1-e/e^{e}\approx0.8206$ (Chierichetti, Giacchini, Panconesi and Vattani) and the lower bound $0.698$ when $|R|$ is known (Peng and Tang).

## Depends on

- [The RANKING algorithm](../../ranking-and-adwords/ranking-algorithm.md)
- [Randomized online strategies against an oblivious adversary](../randomized-online-strategies.md)

## Proof depends on

None.

## Sources

- M. Mahdian and Q. Yan, "Online bipartite matching with random arrivals: an approach based on strongly factor-revealing LPs", Proceedings of the 43rd ACM Symposium on Theory of Computing (STOC 2011), [http://www.qiqiyan.com.s3-website-us-east-1.amazonaws.com/stoc11b.pdf](http://www.qiqiyan.com.s3-website-us-east-1.amazonaws.com/stoc11b.pdf).
- R. M. Karp, U. V. Vazirani and V. V. Vazirani, "An optimal algorithm for on-line bipartite matching", Proceedings of the 22nd ACM Symposium on Theory of Computing (STOC 1990).
- V. H. Manshadi, S. Oveis Gharan and A. Saberi, "Online stochastic matching: online actions based on offline statistics", Mathematics of Operations Research 37(4) (2012).
- ORdős Problems, problem 27, "Tight competitive ratio of online bipartite matching under random arrival" (problem list, cited beside the sources above), [https://ordos-problems.github.io/problems/online-bipartite-matching-random-order.html](https://ordos-problems.github.io/problems/online-bipartite-matching-random-order.html).
