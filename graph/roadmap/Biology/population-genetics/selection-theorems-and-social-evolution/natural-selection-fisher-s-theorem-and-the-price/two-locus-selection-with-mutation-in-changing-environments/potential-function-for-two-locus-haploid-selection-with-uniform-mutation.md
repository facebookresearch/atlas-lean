# Potential function for two-locus haploid selection with uniform mutation

Consider a haploid population with two loci, each with the same finite set of $n$ alleles, under linkage equilibrium, so that the state is a pair $z = (\mathbf{x},\mathbf{y})$ of allele-frequency vectors, nonnegative and each summing to $1$, in the product of simplices $\Delta$. The fitness of a genotype $(i,j)$ is $W_{ij}>0$, a fixed positive matrix. One generation of selection followed by uniform mutation, in which each allele mutates to each other allele with probability $\tau$, is the map $f(\mathbf{x},\mathbf{y}) = (\mathbf{x}',\mathbf{y}')$ with

$$x'_i = (1-n\tau)\, x_i \frac{(W\mathbf{y})_i}{\mathbf{x}^{\top} W \mathbf{y}} + \tau, \qquad y'_j = (1-n\tau)\, y_j \frac{(W^{\top}\mathbf{x})_j}{\mathbf{x}^{\top} W \mathbf{y}} + \tau,$$

and the [potential](../potential.md) is

$$P(\mathbf{x},\mathbf{y}) = \bigl(\mathbf{x}^{\top} W \mathbf{y}\bigr)^{1-n\tau} \prod_{i} x_i^{\tau} \prod_{j} y_j^{\tau}.$$

These are real powers: $a^0=1$ even for $a=0$, and $0^b=0$ for $b>0$.

**Theorem.** Let $0\le\tau\le 1/n$, with a quotient by zero read as $0$ throughout. The allele set may be empty; then $\Delta$ has no profiles.

1. $f$ maps $\Delta$ into itself.
2. For every $z \in \Delta$ with $f(z) \ne z$, $P(z) < P(f(z))$.
3. For every $z \in \Delta$, the orbit $f^t(z)$ has a cluster point, every cluster point is a fixed point of $f$ in $\Delta$, and the distance from $f^t(z)$ to the set of fixed points of $f$ in $\Delta$ tends to $0$.
4. A point $(\mathbf{p},\mathbf{q}) \in \Delta$ is a fixed point of $f$ exactly when $(1-n\tau)\,p_i (W\mathbf{q})_i = \mathbf{p}^{\top} W \mathbf{q}\,(p_i - \tau)$ for every $i$ and $(1-n\tau)\,q_j (W^{\top}\mathbf{p})_j = \mathbf{p}^{\top} W \mathbf{q}\,(q_j - \tau)$ for every $j$. If moreover $0 < \tau < 1/n$, it is a fixed point exactly when $(W\mathbf{q})_i/(1-\tau/p_i) = \mathbf{p}^{\top} W \mathbf{q}/(1-n\tau)$ for every $i$ and $(W^{\top}\mathbf{p})_j/(1-\tau/q_j) = \mathbf{p}^{\top} W \mathbf{q}/(1-n\tau)$ for every $j$, with $x/0$ read as $0$.
5. For every $z = (\mathbf{x},\mathbf{y}) \in \Delta$ with $f(z) \ne z$, the mean fitness $\mathbf{x}^{\top}W\mathbf{y}$ or the product $\prod_i x_i \prod_j y_j$ of the allele frequencies strictly increases from $z$ to $f(z)$.

## Sources

- Ruta Mehta, Ioannis Panageas, Georgios Piliouras, Prasad Tetali and Vijay V. Vazirani, "Mutation, sexual reproduction and survival in dynamic environments", in *8th Innovations in Theoretical Computer Science Conference (ITCS 2017)*, LIPIcs 67 (2017), 16:1–16:29 (Theorem 20 and Corollary 21, the potential function and its corollary, and §3.1, where the dynamics maps $\Delta$ to itself). Theorem 20 states the second characterization of the fixed points in item 4 for every $\tau \le 1/n$; item 4's first characterization is derived here. <https://doi.org/10.4230/LIPIcs.ITCS.2017.16>
- Preprint version (the locators in this item follow its numbering): R. Mehta, I. Panageas, G. Piliouras, P. Tetali, V. V. Vazirani, *Mutation, sexual reproduction and survival in dynamic environments*, arXiv:1511.01409 (v3: Theorem 7.2 and Corollary 7.3, the potential function and its corollary). <https://doi.org/10.48550/arXiv.1511.01409>
- L. E. Baum, J. A. Eagon, An inequality with applications to statistical estimation for probabilistic functions of Markov processes and to a model for ecology, *Bull. Amer. Math. Soc.* 73 (1967), 360–363. <https://doi.org/10.1090/S0002-9904-1967-11751-8>
