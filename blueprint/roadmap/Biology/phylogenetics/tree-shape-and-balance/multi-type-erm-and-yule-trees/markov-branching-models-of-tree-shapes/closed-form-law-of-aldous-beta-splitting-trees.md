# Closed-form law of Aldous' beta-splitting trees

This page gives the probability of a given labelled tree shape under Aldous' one-parameter beta-splitting family of Markov branching models, and it places the classical ERM and PDA models within that family.

**Setting.** Let $\mathbb T_n$ be the set of rooted binary tree shapes with $n$ labelled tips. Every $\tau\in\mathbb T_n$ ($n\ge2$) splits at the root as $\tau=\tau'\oplus\tau''$, with $\tau'$ carrying $i=\lambda(\tau')$ tips. A family of probability laws $(P_n)_{n\ge1}$ on $\mathbb T_n$ is a *Markov branching model* if there are laws $q_n$ on $\{1,\dots,n-1\}$ with $q_n(i)=q_n(n-i)$ such that

$$P_n(\tau)=\frac{2\,q_n(i)}{\binom ni}\,P_i(\tau')\,P_{n-i}(\tau'').$$

Here $\tau'$ and $\tau''$ are the two subtrees descending from the root, and each is equally likely to be called $\tau'$. The value $P_i(\tau')$ is read after the tips of $\tau'$ are relabelled by $\{1,\dots,i\}$. For a vertex $v$ of $\tau$, $\lambda(v)$ is the number of tips descending from $v$. The symbol $\Gamma$ is the Gamma function, and $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ is the Beta function. The *PDA* model is the uniform law on $\mathbb T_n$. The *ERM* model is the law of a uniform ranked labelled tree with $n$ tips once its ranking is forgotten, where a ranked tree is a tree in $\mathbb T_n$ with a total order on its internal vertices in which every vertex precedes its descendants.

**Proposition.** For $\beta>-2$, let $q_n^\beta(i)\propto\binom ni B(\beta+i+1,\beta+n-i+1)$, normalized over $i\in\{1,\dots,n-1\}$, and let $(P_n^\beta)$ be the Markov branching model with these root-split laws. Then, for $\tau\in\mathbb T_n$,

$$P_n^\beta(\tau)=\frac{\Gamma(\beta+2)^n\,2^{n-1}}{\Gamma(\beta+n+1)}\prod_{v}\frac{\Gamma(\beta+\lambda(v)+1)}{\Gamma(\lambda(v)+1)\,a_{\lambda(v)}(\beta)},$$

the product running over internal vertices $v$ with $\lambda(v)$ descendant tips and $a_m(\beta)=\frac{\Gamma(2\beta+m+2)}{\Gamma(m+1)}\int_0^1(1-x^m-(1-x)^m)x^\beta(1-x)^\beta dx$; $\beta=0$ gives ERM and $\beta=-3/2$ gives PDA.

## Expansion

Interval-splitting models split the unit interval at a point drawn from a density $f$ and send uniform tips left or right. The beta-splitting family is the case $f(x)\propto x^\beta(1-x)^\beta$.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Proposition 4.8 (beta-splitting law; the cases $\beta=0$ and $\beta=-3/2$ are in the discussion preceding it). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
