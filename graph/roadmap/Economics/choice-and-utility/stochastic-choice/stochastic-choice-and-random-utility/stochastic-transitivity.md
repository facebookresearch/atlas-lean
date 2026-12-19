# Weak, moderate and strong stochastic transitivity

Stochastic transitivity conditions are probabilistic versions of transitivity for binary choice: when $x$ beats $y$ and $y$ beats $z$ at least half the time, they bound how often $x$ beats $z$.

**Setting.** $X$ is a set with at least three elements and $p(x,y)\in[0,1]$, for distinct $x,y\in X$, are binary choice probabilities with $p(x,y)+p(y,x)=1$.

**Definition (Stochastic transitivity).** Consider all distinct $x,y,z\in X$ with $p(x,y)\ge\tfrac12$ and $p(y,z)\ge\tfrac12$. The probabilities satisfy weak stochastic transitivity (WST) if always $p(x,z)\ge\tfrac12$. They satisfy moderate stochastic transitivity (MST) if always

$$
p(x,z)\ge\min\{p(x,y),p(y,z)\},
$$

and strong stochastic transitivity (SST) if always

$$
p(x,z)\ge\max\{p(x,y),p(y,z)\}.
$$

**Conventions.** Since both premises are at least $\tfrac12$, SST implies MST and MST implies WST. Under WST the relation $x\succsim y\iff p(x,y)\ge\tfrac12$ (with $x\succsim x$) is a complete and transitive relation.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Sources

- [Binary choice probabilities: on the varieties of stochastic transitivity](https://doi.org/10.1016/0022-2496(73)90021-7) — Fishburn, P. C. (1973), Journal of Mathematical Psychology 10, 327–352.
