# Survival regimes for uniform birth rates

This page applies the survival conditions of the mutating birth–death virus model to birth rates sampled uniformly from $[0,a]$. It asks how survival or extinction depends on the range $a$ and on the mutation probability $r$.

Fix $a > 0$ and $r \in [0,1]$, and let $\mu$ be a probability distribution on $[0,\infty)$. Start with one individual whose birth rate $\lambda$ is sampled from $\mu$. Each individual gives birth at its rate $\lambda$ and dies at rate $1$. At each birth the newborn keeps its parent's birth rate with probability $1-r$, and with probability $r$ (mutation) receives a new birth rate sampled independently from $\mu$. Let $Z(t)$ be the number of individuals alive; the process **survives** if $Z(t) > 0$ for all $t$, and otherwise it dies out. Write (I) and (II) for the survival conditions

$$
\text{(I)}\quad \mu\big(\{\lambda : \lambda(1-r) > 1\}\big) > 0, \qquad\qquad
\text{(II)}\quad \int_{\{\lambda(1-r) \le 1\}} \frac{\lambda r}{1 - \lambda(1-r)}\,d\mu(\lambda) > 1 .
$$

Condition (I) says some genotype is supercritical on its own; condition (II) says that, when every genotype is subcritical, a single genotype nevertheless produces on average more than one mutant founder.

**Theorem.** Let $\mu$ be uniform on $[0,a]$.

- If $0 < a \le 1$, the process dies out almost surely for every $r$.
- If $a > 2$, it survives with positive probability for every $r$.
- If $a = 2$, it dies out for $r = 1$ and survives for every $r < 1$.
- If $1 < a < 2$, there is $r_c \in (1 - \tfrac1a, 1)$ such that the process survives by (I) for $r < 1 - \tfrac1a$, survives by (II) for $1 - \tfrac1a \le r < r_c$, and dies out for $r \ge r_c$.

So a high mutation probability can make a virus population go extinct even though some mutants are fit, and an intermediate mutation probability can rescue a population made only of unfit genotypes.

## Depends on

- [Survival criterion for virus branching process](survival-criterion-for-virus-branching-process.md)

## Proof depends on

- [Survival criterion for virus branching process](survival-criterion-for-virus-branching-process.md)

## Sources

- J. Theodore Cox, Rinaldo B. Schinazi, "A Branching Process for Virus Survival", arXiv (2011); Journal of Applied Probability (2012). Section 1, Corollary 1. <https://doi.org/10.48550/arXiv.1109.5124>. Published version: Journal of Applied Probability 49(3) (2012), 888–894, <https://doi.org/10.1239/jap/1346955342>; locators above refer to the arXiv version.
