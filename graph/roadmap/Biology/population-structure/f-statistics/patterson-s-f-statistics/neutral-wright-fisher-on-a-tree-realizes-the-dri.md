# Neutral binomial drift on a tree realizes the drift model

On a finite rooted tree, take a root frequency $p_\rho\in[0,1]$.
For each edge $e$, choose integer $M_e\ge1$ and $t_e\ge0$.
Starting at the parent's frequency, perform $t_e$ neutral binomial
updates $p\mapsto\operatorname{Binomial}(M_e,p)/M_e$, using fresh
randomness for all updates. A zero-step edge leaves the frequency
unchanged. Initial frequencies need not be on the child edge's grid.
Let $\delta_e$ be the terminal minus initial frequency on the edge.
Then the increments have mean zero and pairwise zero cross moments, and

$$p_X=p_\rho+\sum_e w(X,e)\delta_e,\qquad
 \ell_e=\mathbb E\delta_e^2
 =\tfrac12\mathbb E[H_{\operatorname{start}(e)}]
 \left(1-(1-1/M_e)^{t_e}\right),$$

where $H_{\operatorname{start}(e)}=2p(1-p)$ and $w(X,e)$ is one on
the root-to-$X$ path and zero elsewhere. This realizes the canonical
[drift model](drift-model.md), including the root-only tree.
The edge increments are not required to be mutually independent.

## Depends on

- [Canonical drift model](drift-model.md)

## Proof depends on


- [Neutral lineage second moments](martingale-orthogonality-of-drift-increments-alo.md)
- [Single-root stochastic-graph realization](../../admixture-graph-models/admixture-graphs/admixture-graphs-as-graphical-models-soraggi-wiu.md)
- [Partial drifts on distinct tree edges are orthogonal](../inner-product-geometry-and-realizability-of-f-st/tree-partial-drifts-orthogonal.md)

## Expansion

Order the edges so that each parent frequency is known before its outgoing edge is revealed. Verify that the fresh binomial draws give conditional mean zero for the edge increment given the entire previously revealed history. This includes zero-step edges and starting frequencies that are off the edge’s binomial grid. Relate the resulting orthogonality argument to the stochastic-tree lemma, whose hypotheses are stated in terms of conditional independence. The root-only case has no increments.

Condition the neutral-lineage second-moment formula on the starting frequency of each edge, then average to obtain the displayed length.

Orthogonality does not imply independence. In the chain $\rho\to U\to V$, start at $p_\rho=1/2$ and take one update with $M=2$ on each edge. Given the first increment, the second increment is zero if $P_U$ is $0$ or $1$ and has conditional variance $1/8$ if $P_U=1/2$. Independence is nevertheless possible in degenerate cases, for example if one edge takes zero steps.

As a downstream check, take the three-leaf tree with edges $\rho\to A$, $\rho\to U$, $U\to B$, and $U\to C$. Expand the contrasts $p_B-p_A$ and $p_C-p_A$ in edge increments. The edge $\rho\to A$ has coefficient $-1$ in both contrasts and $\rho\to U$ has coefficient $+1$ in both. The remaining edges each occur in only one contrast. Orthogonality eliminates all products of distinct increments, so $f_3(A;B,C)=\mathbb E[(p_B-p_A)(p_C-p_A)]=\ell_{\rho A}+\ell_{\rho U}$.

## Sources

- S. Soraggi and C. Wiuf, *General theory for stochastic admixture graphs and F-statistics* (2019), <https://doi.org/10.1016/j.tpb.2018.12.002>, <https://arxiv.org/abs/1807.07593>, Example 2 and Theorem 3. Neutrality and absence of mutation are essential to the mean-preserving update used here.
