# Learning in the presence of malicious errors

Kearns and Li showed that no learner, however powerful, can reach accuracy epsilon when a malicious adversary corrupts each example with probability beta above epsilon/(1+epsilon), for any nontrivial concept class.

**Theorem (Kearns–Li, 1993).** In the malicious error model with rate $\beta \in [0, 1)$, each example given to the learner is, independently with probability $1 - \beta$, a correctly labeled example $(x, c(x))$ with $x$ drawn from the target distribution $D$, and with probability $\beta$ an arbitrary labeled pair chosen by an adversary that knows $c$, $D$, the learner and all previous examples. Let $C$ be a concept class over $X$ containing concepts $c_1, c_2$ and points $u, v \in X$ with $c_1(u) = c_2(u)$ and $c_1(v) \ne c_2(v)$. Then for every $0 < \varepsilon < 1/2$ and every $\beta > \varepsilon/(1 + \varepsilon)$, no learning algorithm (with any number of examples and unbounded computation) outputs, for every target $c \in \{c_1, c_2\}$ and every distribution $D$ on $\{u, v\}$, a hypothesis of error at most $\varepsilon$ with probability greater than $1/2$.

## Expansion

Choose $\varepsilon'$ with $\varepsilon < \varepsilon'$ and $\beta \ge \varepsilon'/(1 + \varepsilon')$, and let $D$ put mass $\varepsilon'$ on $v$ and $1 - \varepsilon'$ on $u$. Under target $c_1$, the clean examples show $v$ with label $c_1(v)$ with overall probability $(1 - \beta)\varepsilon'$; the adversary uses its corruption budget to show $v$ with label $c_2(v)$ with probability $(1 - \beta)\varepsilon'$ and pads the rest of its budget with correctly labeled copies of $u$. Since $\beta \ge (1 - \beta)\varepsilon'$, this is feasible, and symmetrically under $c_2$. The two example distributions are then identical, so the learner's output distribution is the same for both targets; any hypothesis labels $v$ wrongly for one of them, giving error $\varepsilon' > \varepsilon$ with probability at least $1/2$ for that target.

Key unstated prerequisites needed before this node is ready for formalization:

- The malicious error model and the adversary's corruption budget.
- Indistinguishability of the example distributions under two targets.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Sources

- M. Kearns and M. Li, "Learning in the presence of malicious errors", SIAM Journal on Computing 22(4) (1993), 807–837, [doi:10.1137/0222052](https://doi.org/10.1137/0222052) (upper bound $\varepsilon/(1+\varepsilon)$ on the tolerable malicious error rate).
