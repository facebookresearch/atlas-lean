# Sullivant-Talaska-Draisma: trek separation characterizes vanishing minors of the covariance matrix

For generic linear Gaussian structural equation models, a submatrix of the covariance has rank at most r exactly when a set of at most r vertices separates all treks between its rows and columns on their two sides.

**Theorem (Sullivant–Talaska–Draisma).** Let $G$ be a mixed graph with acyclic directed part, and $\Sigma=(I-\Lambda)^{-\top}\Omega(I-\Lambda)^{-1}$ the covariance of its linear SEM. For $A,B\subseteq V$ and sets $C_A,C_B\subseteq V$, say $(C_A,C_B)$ t-separates $A$ from $B$ if every trek from a vertex of $A$ to a vertex of $B$ meets $C_A$ on its $A$-side or $C_B$ on its $B$-side. Then

$$
\operatorname{rank}\Sigma_{A,B}\le\min\{|C_A|+|C_B|:(C_A,C_B)\text{ t-separates }A\text{ from }B\}
$$

for every choice of parameters, with equality for generic parameters. In particular all $(r+1)$-minors of $\Sigma_{A,B}$ vanish identically on the model iff $A$ and $B$ are t-separated by some $(C_A,C_B)$ with $|C_A|+|C_B|\le r$; d-separation statements and tetrad constraints are special cases.

## Expansion

The trek rule writes $\Sigma_{ab}$ as a sum over treks of products of edge parameters, so minors of $\Sigma_{A,B}$ are signed sums over families of treks; the Lindström–Gessel–Viennot lemma identifies them with sums over non-intersecting trek systems, and Menger's theorem relates the maximal size of such systems to the minimal t-separating pair. A good expansion adds pages for the trek rule, the LGV lemma for trek systems, and the Menger-type duality.

## Depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Proof depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Sources

- S. Sullivant, K. Talaska, J. Draisma, *Trek separation for Gaussian graphical models*, The Annals of Statistics 38(3):1665-1685, 2010. Theorem 2.8. <https://doi.org/10.1214/09-AOS760>
