# Haas–Miermont–Pitman–Winkel characterization

This page asks which root-split laws a Markov branching model of labelled tree shapes can have when it is sampling consistent. A model is sampling consistent when deleting a tip from one of its trees with one more tip gives a tree of the same model.

**Setting.** Let $\mathbb T_n$ be the set of rooted binary tree shapes with $n$ labelled tips. Every $\tau\in\mathbb T_n$ ($n\ge2$) splits at the root as $\tau=\tau'\oplus\tau''$, with $\tau'$ carrying $i=\lambda(\tau')$ tips. A family of probability laws $(P_n)_{n\ge1}$ on $\mathbb T_n$ is a *Markov branching model* if there are laws $q_n$ on $\{1,\dots,n-1\}$ with $q_n(i)=q_n(n-i)$ such that

$$P_n(\tau)=\frac{2\,q_n(i)}{\binom ni}\,P_i(\tau')\,P_{n-i}(\tau'').$$

Here $\tau'$ and $\tau''$ are the two subtrees descending from the root, and each is equally likely to be called $\tau'$. The number $\lambda(\tau')$ is the number of tips of $\tau'$. The value $P_i(\tau')$ is read after the tips of $\tau'$ are relabelled by $\{1,\dots,i\}$. The model is *sampling consistent* if, for every $n\ge2$, deleting the tip labelled $n+1$ (and suppressing its parent) from a $P_{n+1}$-tree yields a $P_n$-tree. In the statement, $\mathbf 1_{i=1}$ equals $1$ when $i=1$ and $0$ otherwise, and $\mu(\{0,1\})=\mu(\{0\})+\mu(\{1\})$.

**Theorem.** If $(P_n)$ is a sampling-consistent Markov branching model, there is a measure $\mu$ on $[0,1]$, invariant under $x\mapsto1-x$, with $\int_{(0,1)}x(1-x)\,\mu(dx)<\infty$, such that

$$q_n(i)=\alpha_n^{-1}\Big\{\binom ni\int_{(0,1)}x^i(1-x)^{n-i}\mu(dx)+n\mu(\{0\})\mathbf 1_{i=1}+n\mu(\{1\})\mathbf 1_{i=n-1}\Big\},$$

with $\alpha_n=\int_{(0,1)}(1-x^n-(1-x)^n)\mu(dx)+n\mu(\{0,1\})$.

## Expansion

Sampling consistency forces the root splits $(q_n)$ to be those of an exchangeable fragmentation. Dropping a uniformly placed tip from a split of $n+1$ into $(i,n+1-i)$ gives a split of $n$. The resulting consistency equations make the split frequencies a de Finetti mixture of binomial samplings of a random "interval split" $x$, plus possible dust atoms at $0$ and $1$ that peel off single tips. Interval-splitting models (split the unit interval at a point drawn from a density $f$, send uniform tips left or right) are obviously sampling consistent.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Theorem 4.11. <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
