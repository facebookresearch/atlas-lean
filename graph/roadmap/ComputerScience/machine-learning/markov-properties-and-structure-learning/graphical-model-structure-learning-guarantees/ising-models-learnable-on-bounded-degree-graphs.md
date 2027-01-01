# Bresler: Ising models on bounded-degree graphs are learnable in polynomial time

Ising models on bounded-degree graphs with couplings bounded above and below and uniformly bounded external fields can be learned from logarithmically many samples by a greedy algorithm driven by average conditional influence, without incoherence or correlation-decay assumptions.

**Theorem (Bresler).** Let $X\in\{-1,+1\}^p$ follow an Ising model $P(x)\propto\exp(\sum_{i<j}\theta_{ij}x_ix_j+\sum_ih_ix_i)$ on a graph $G$ of maximum degree at most $d$, $d\ge1$, with $\alpha\le|\theta_{ij}|\le\beta$ for edges, $0<\alpha\le\beta$, $\theta_{ij}=0$ for non-edges and $|h_i|\le h$. For $u,i\in V$, $S\subseteq V\setminus\{u,i\}$ and $x_S$, let $\nu_{u|i;x_S}=P(X_u=+\mid X_i=+,X_S=x_S)-P(X_u=+\mid X_i=-,X_S=x_S)$ and define the average conditional influence $\nu^{\mathrm{avg}}_{u|i;S}=\mathbb E\big[2P(X_i=+\mid X_S)P(X_i=-\mid X_S)\,|\nu_{u|i;X_S}|\big]$. Let $\delta=\tfrac12e^{-2(\beta d+h)}$, $\tau^\ast=\alpha^2\delta^{4d+1}/(16d\beta)$, $\epsilon^\ast=\tau^\ast/2$ and $\ell^\ast=8/(\tau^\ast)^2$. (1) For every node $u$ and every $S\subseteq V\setminus\{u\}$ not containing all neighbours of $u$, some neighbour $i\notin S$ has $\nu^{\mathrm{avg}}_{u|i;S}\ge2\tau^\ast$. (2) For $0<\zeta<1$, given

$$
n\ge\frac{144(\ell^\ast+3)}{(\epsilon^\ast)^2\delta^{2\ell^\ast}}\log\frac p\zeta
$$

i.i.d. samples, with probability at least $1-\zeta$ the greedy-then-prune procedure returns the true neighbourhood of every node, with running time $C\ell^\ast pn$ per node for a numerical constant $C$; for $n$ of the displayed order this is $O(p\log(p/\zeta))$ per node and $O(p^2\log(p/\zeta))$ in total, the constants depending on $d,\alpha,\beta,h$.

## Expansion

The algorithm greedily adds to a candidate set the variable with the largest empirical average conditional influence on $X_u$ until no remaining variable has influence above $\tau^\ast$, then prunes non-neighbours. The structural statement (1) guarantees that every true neighbour is eventually added, a potential argument via conditional entropy bounds the candidate set size by $\ell^\ast$, and concentration of empirical influences over sets of size at most $\ell^\ast$ gives the sample size. A good expansion adds pages for average conditional influence, the structural proposition, the greedy-then-prune procedure and its concentration analysis.

## Depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)

## Proof depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Ravikumar-Wainwright-Lafferty: l1-regularized logistic regression recovers the Ising graph](l1-logistic-regression-recovers-the-ising-graph.md)

## Sources

- G. Bresler, *Efficiently learning Ising models on arbitrary graphs*, Proceedings of the 47th ACM Symposium on Theory of Computing (STOC 2015), pp. 771-782, 2015 (numbering as in arXiv:1411.6156v2). Section 3 (average conditional influence), Theorem 4.1 and Proposition 5.3. <https://doi.org/10.1145/2746539.2746631>
