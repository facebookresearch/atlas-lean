# UCB-V

Let $K > 2$ and $b > 0$. Consider $K$ arms whose rewards are almost surely in $[0, b]$: for $1 \le k \le K$ the rewards
$X_{k,1}, X_{k,2}, \dots$ of arm $k$ are i.i.d. with a distribution $\nu_k$ over the reals with support in $[0, b]$, the
rewards of different arms are independent, and the $s$-th play of arm $k$ yields $X_{k,s}$. For $t \in \mathbb{N}$ let

$$
\bar X_{k,t} = \frac1t \sum_{i=1}^t X_{k,i} \qquad\text{and}\qquad V_{k,t} = \frac1t \sum_{i=1}^t \big(X_{k,i} - \bar X_{k,t}\big)^2
$$

be the empirical mean and the empirical variance of the first $t$ rewards of arm $k$, with $\bar X_{k,0} = V_{k,0} = 0$.
Let $c \ge 0$, and let $E = (E_{s,t})_{s \ge 0, t \ge 0}$, the exploration function, be nonnegative real numbers such that
$t \mapsto E_{s,t}$ is nondecreasing for every $s \ge 0$. For an arm $k$, an integer $s \ge 1$ and an integer $t \ge 0$, let

$$
B_{k,s,t} = \bar X_{k,s} + \sqrt{\frac{2 V_{k,s} E_{s,t}}{s}} + c\,\frac{3 b E_{s,t}}{s},
$$

and let $B_{k,0,t} = +\infty$: the bound of an arm that has never been chosen is infinite. The UCB-V policy
plays at time $t \ge 1$ an arm maximizing $B_{k, T_k(t-1), t}$, where $T_k(t)$ is the number of times arm $k$ is chosen
during the first $t$ plays; the source fixes no rule among arms with equal bounds.

## Depends on

- [Reward-stack model of a stochastic bandit](../reward-stack-model-of-a-stochastic-bandit.md)
- [History of a bandit interaction](../canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. This page is a definition.

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; the version read is the authors' copy, whose numbering and pages are used here, <https://imagine.enpc.fr/publications/papers/TCS08.pdf>: Section 3, Assumption A1, the definitions of $\bar X_{k,t}$ and $V_{k,t}$, Eq. (6) and the UCB-V policy (pp. 6–7), and the sentence "As long as an arm is never chosen its bound is infinite" (p. 7). The source writes Eq. (6) for every $s$ with the convention $1/0 = +\infty$; this page sets $B_{k,0,t} = +\infty$ directly, as that sentence says, since the products $0 \cdot \infty$ that Eq. (6) gives at $s = 0$ when $c = 0$ or $E_{0,t} = 0$ are not defined by the convention.
