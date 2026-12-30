# Banach principle for almost everywhere convergence

Let $(X, \mu)$ be a measure space, with $\mu$ applied to arbitrary subsets of $X$ through its outer measure, since the sets below need not be measurable, and let $\Bbbk$ be a semiring. Let $E$ be a seminormed additive group and $F$ a complete normed additive group, both modules over $\Bbbk$; no compatibility between the norms and the scalar multiplications is assumed. For $i$ in an index set $I$, let $T_i$ map each $f \in E$ to a function $T_i f : X \to F$; no measurability is assumed. Suppose that:

- the family is linear almost everywhere: for all $f, g \in E$ and $c \in \Bbbk$, for $\mu$-almost every $x$, the identities $T_i(f + g)(x) = T_i f(x) + T_i g(x)$ and $T_i(c f)(x) = c\,T_i f(x)$ hold for every $i$ simultaneously;
- for some real constants $C \ge 0$ and $q > 0$, the maximal function satisfies the weak type bound

    $$\mu\{x \in X : \sup_{i \in I} \|T_i f(x)\| > s\} \le \left(\frac{C \|f\|}{s}\right)^q$$

  for every $f \in E$ and every real $s > 0$, with the norms, the supremum and the inequality taken in $[0, \infty]$; the right-hand side is $0$ when $C \|f\| = 0$, and the supremum is $0$ if $I$ is empty.

Then, for every filter $\mathcal{L}$ on $I$ (along the trivial filter, which contains the empty set, every family converges), the set of those $f \in E$ for which $T_i f(x)$ converges along $\mathcal{L}$ for $\mu$-almost every $x$ is closed in $E$. In particular, if this convergence holds for every $f$ in a dense subset of $E$, it holds for every $f \in E$.

## Background

- [Dyadic maximal function](dyadic-maximal-function/README.md): a maximal operator with a weak type $(1, 1)$ bound.

## Sources

- A. M. Garsia, *Topics in Almost Everywhere Convergence*, Markham, 1970 (not read; unverified).
