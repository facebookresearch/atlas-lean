# PDA and ERM are Markov branching models

This page asks whether the two classical random models of labelled tree shapes, the uniform (PDA) model and the equal-rates Markov (ERM, Yule–Harding) model, have the recursive root-split structure of a Markov branching model. It also asks which root-split laws they use.

**Setting.** Let $\mathbb T_n$ be the set of rooted binary tree shapes with $n$ labelled tips. Every $\tau\in\mathbb T_n$ ($n\ge2$) splits at the root as $\tau=\tau'\oplus\tau''$, with $\tau'$ carrying $i=\lambda(\tau')$ tips. A family of probability laws $(P_n)_{n\ge1}$ on $\mathbb T_n$ is a *Markov branching model* if there are laws $q_n$ on $\{1,\dots,n-1\}$ with $q_n(i)=q_n(n-i)$ such that

$$P_n(\tau)=\frac{2\,q_n(i)}{\binom ni}\,P_i(\tau')\,P_{n-i}(\tau'').$$

Here $\tau'$ and $\tau''$ are the two subtrees descending from the root, and each is equally likely to be called $\tau'$. The number $\lambda(\tau')$ is the number of tips of $\tau'$. The value $P_i(\tau')$ is the probability of $\tau'$ once its tips are relabelled by $\{1,\dots,i\}$, because the laws $P_n$ are invariant under permutations of the labels.

**Models.** The *PDA model* is the uniform distribution on $\mathbb T_n$. A *ranked* labelled tree is a tree in $\mathbb T_n$ together with a total order on its internal vertices in which every vertex comes before its descendants. The *ERM model* is the law of a uniform ranked labelled tree with $n$ tips once its ranking is forgotten. Write $t_n=\#\mathbb T_n$ for the number of rooted binary trees with $n$ labelled tips.

**Theorem.** The uniform distribution on $\mathbb T_n$ (PDA model) and the law of a uniform *ranked* labelled tree with its ranking forgotten (ERM, or Yule–Harding model) are both Markov branching, with

$$q_n^{\rm pda}(i)=\frac12\binom ni\frac{t_i\,t_{n-i}}{t_n},\qquad q_n^{\rm erm}(i)=\frac1{n-1},$$

for $1\le i\le n-1$, where $t_n$ is the number of rooted binary trees with $n$ labelled tips.

## Expansion

The PDA rule $q_n^{\rm pda}(i)\to c_{i-1}4^{-i}$ (Catalan numbers) concentrates on very unbalanced splits, while ERM's uniform split puts more weight on balanced trees. Here the limit is taken as $n\to\infty$ with $i$ fixed, and $c_k=\frac1{k+1}\binom{2k}k$ is the $k$-th Catalan number.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Theorem 4.4. <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
