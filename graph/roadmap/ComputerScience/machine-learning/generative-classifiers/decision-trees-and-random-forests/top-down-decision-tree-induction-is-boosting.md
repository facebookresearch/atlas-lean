# Kearns-Mansour: top-down decision tree induction is boosting

Under a weak hypothesis assumption on node splits, greedy top-down decision tree growth with standard splitting criteria drives training error to $\varepsilon$ with trees of size polynomial in $1/\varepsilon$.

**Theorem (Kearns–Mansour).** Let $f:\mathcal X\to\{0,1\}$ be a target on a finite sample with a distribution $D$, and let $\mathcal H$ be a class of Boolean split functions satisfying the weak hypothesis assumption: for every distribution $D'$ over the sample there is $h\in\mathcal H$ with $\mathbb P_{D'}(h(x)\ne f(x))\le1/2-\gamma$, for some $\gamma\in(0,1/2]$. Let $G:[0,1]\to[0,1]$ be a splitting criterion that is symmetric about $1/2$, concave, with $G(0)=G(1)=0$ and $G(1/2)=1$, and let $T$ be grown top-down by repeatedly splitting the leaf and choosing the $h\in\mathcal H$ that most reduces $G$-cost $\sum_{\ell}w(\ell)G(q(\ell))$, where $w(\ell)$ is a leaf's weight and $q(\ell)$ its fraction of positives. Then a tree with training error at most $\varepsilon$ is obtained with size at most

1. $(1/\varepsilon)^{c/\gamma^2}$ for $G(q)=2\sqrt{q(1-q)}$;
2. $(1/\varepsilon)^{c\log(1/\varepsilon)/\gamma^2}$ for the binary entropy;
3. $(1/\varepsilon)^{c/(\gamma^2\varepsilon^2)}$ for the Gini criterion $4q(1-q)$,

with a universal constant $c$; in particular the criterion $2\sqrt{q(1-q)}$ gives size polynomial in $1/\varepsilon$ for fixed $\gamma$.

## Expansion

Define the $G$-cost of a tree and show that training error is at most the $G$-cost (since $G(q)\ge\min(q,1-q)$ for the normalized criteria). Show that under the weak hypothesis assumption, splitting a leaf with a weak hypothesis for the balanced reweighting of that leaf decreases its $G$-cost by a factor depending on $\gamma$ and on the curvature of $G$. Sum these decreases over the growth process, accounting for the leaf chosen at each step, to bound the number of splits needed to reach cost $\varepsilon$.

## Depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)
- [Weak PAC learnability](../../pac-learning/weak-learnability/is-weak-paclearnable.md)

## Proof depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)
- [Weak PAC learnability](../../pac-learning/weak-learnability/is-weak-paclearnable.md)

## Sources

- M. Kearns and Y. Mansour, *On the boosting ability of top-down decision tree learning algorithms*, Journal of Computer and System Sciences 58(1) (1999), main theorems for the three criteria. <https://doi.org/10.1006/jcss.1997.1543>
