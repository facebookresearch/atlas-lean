# Top-down decision-tree learning is a boosting algorithm

Kearns and Mansour showed that top-down decision tree learning algorithms such as C4.5 and CART are boosting algorithms: under a weak hypothesis assumption on node functions, their training error decays polynomially in the tree size, with rates depending on the splitting criterion.

**Theorem (Kearns–Mansour, 1999).** Let $\mathcal{F}$ be a class of Boolean node functions on a domain $X$ and $f : X \to \{0, 1\}$ a target, and assume the weak hypothesis assumption with advantage $\gamma \in (0, 1/2]$: for every probability distribution $P$ on $X$ there is $h \in \mathcal{F}$ with $\Pr_P[h(x) \ne f(x)] \le 1/2 - \gamma$. Consider the top-down algorithm that, starting from a single leaf, repeatedly selects the leaf $\ell$ and node function $h \in \mathcal{F}$ whose split maximizes the decrease of a splitting criterion $G(T) = \sum_{\ell}w(\ell)\,g(q(\ell))$, where $w(\ell)$ is the weight of leaf $\ell$ under the training distribution, $q(\ell)$ is the fraction of positive examples at $\ell$, and leaves are labeled by majority; $G(T)$ upper bounds the training error for the criteria below. Then the training error of the tree is at most $\varepsilon$, for $\varepsilon \in (0, 1/2)$, once its number $t$ of leaves satisfies

1. $t \ge (1/\varepsilon)^{c/(\gamma^2\varepsilon^2)}$ for the Gini criterion $g(q) = 4q(1-q)$ (as in CART);
2. $t \ge (1/\varepsilon)^{c\log(1/\varepsilon)/\gamma^2}$ for the entropy criterion $g(q) = H_2(q)$ (as in C4.5);
3. $t \ge (1/\varepsilon)^{c/\gamma^2}$ for the criterion $g(q) = 2\sqrt{q(1-q)}$ proposed by Kearns and Mansour,

for an absolute constant $c$. No such guarantee is claimed for the error criterion $g(q) = \min(q, 1 - q)$, which is not strictly concave: a split whose two children keep the same majority label does not decrease it.

## Expansion

Applying the weak hypothesis assumption at a leaf $\ell$ to the *balanced* distribution at $\ell$ (the conditional distribution at $\ell$ reweighted so that positive and negative examples each have total weight $1/2$) gives a node function $h$ whose split separates the positive fractions of the two children: if the children receive weights $\tau$ and $1 - \tau$ of the leaf and positive fractions $p$ and $r$, then $|p - r|$ is bounded below by a quantity of order $\gamma\,q(1-q)/(\tau(1-\tau))$ (the Kearns–Mansour splitting lemma). The decrease of the leaf's contribution, $w(\ell)\bigl(g(q) - \tau g(p) - (1-\tau)g(r)\bigr)$, is then bounded below through the strong concavity of $g$ on the interval between $p$ and $r$; this has to be done separately for each criterion. For $g = 2\sqrt{q(1-q)}$ the contribution drops by a factor $1 - \Omega(\gamma^2)$; for Gini and entropy the curvature degrades as $q \to 0$ or $1$, so the bound depends on the current potential. Splitting the leaf of largest contribution, which is at least $G(T)/t$, gives a recurrence $G_{t+1} \le G_t\bigl(1 - c\gamma^2\,\psi(G_t)/t\bigr)$ with a criterion-dependent $\psi$ (constant for the new criterion, of order $G_t^2$ for Gini and of order $1/\log(1/G_t)$ for entropy), and solving these recurrences until $G_t \le \varepsilon$ gives the three sizes.

Key unstated prerequisites needed before this node is ready for formalization:

- The weak hypothesis assumption applied to balanced leaf distributions, and the splitting lemma bounding the separation of the children's positive fractions.
- Strong-concavity estimates for the Gini, entropy and $2\sqrt{q(1-q)}$ criteria, and the fact that each upper bounds the training error.
- Solution of the potential recurrences for each criterion.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [Information gain of a split](../../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Sources

- M. Kearns and Y. Mansour, "On the boosting ability of top-down decision tree learning algorithms", Journal of Computer and System Sciences 58(1) (1999), 109–128, [doi:10.1006/jcss.1997.1543](https://doi.org/10.1006/jcss.1997.1543) (main theorems for the error, Gini and entropy criteria).
