# Kearns-Li bound on the tolerable malicious error rate

In the two-oracle malicious error model, no learner for a distinct concept class succeeds with probability above one half in reaching both conditional errors strictly below $\varepsilon$ once the malicious rate is at least $\varepsilon/(1+\varepsilon)$.

Let $C$ be a class of concepts $c : X \to \{0,1\}$. In the two-oracle malicious error model with rate $\beta \in [0,1)$, the learner has oracles $\mathrm{POS}$ and $\mathrm{NEG}$; on each call, independently, with probability $1 - \beta$ the oracle returns a point drawn from $D^+$ (a distribution on $\{c^\star = 1\}$) or $D^-$ (on $\{c^\star = 0\}$) respectively, and with probability $\beta$ it returns an arbitrary point chosen by an adversary that knows $c^\star$, $D^\pm$, the learner and the history. For $\varepsilon \in (0,1)$ and $\delta \in (0, 1/2]$, an algorithm learns $C$ with accuracy $\varepsilon$ and confidence $1 - \delta$ if for every $c^\star \in C$, all $D^\pm$ and every adversary, with probability strictly greater than $1 - \delta$ its hypothesis $h$ satisfies both $D^+(h = 0) < \varepsilon$ and $D^-(h = 1) < \varepsilon$. $C$ is distinct if there are $c_1, c_2 \in C$ and points $u, v, w, x \in X$ with $(c_1, c_2)$ equal to $(1,1)$ at $u$, $(1,0)$ at $v$, $(0,1)$ at $w$ and $(0,0)$ at $x$.

**Theorem (Kearns-Li).** If $C$ is distinct, $\varepsilon \in (0,1)$, $\delta \in (0, 1/2]$ and $\beta \ge \varepsilon/(1+\varepsilon)$, then no algorithm (with any number of oracle calls and any running time) learns $C$ with accuracy $\varepsilon$ and confidence $1 - \delta$ in the two-oracle malicious model with rate $\beta$.

## Expansion

World 1 has target $c_1$, $D_1^+ = (1-\varepsilon)\mathbf{1}_u + \varepsilon\mathbf{1}_v$ and $D_1^- = (1-\varepsilon)\mathbf{1}_x + \varepsilon\mathbf{1}_w$; world 2 has target $c_2$, $D_2^+ = (1-\varepsilon)\mathbf{1}_u + \varepsilon\mathbf{1}_w$ and $D_2^- = (1-\varepsilon)\mathbf{1}_x + \varepsilon\mathbf{1}_v$. Since $\beta \ge (1-\beta)\varepsilon$, in world 1 the adversary of $\mathrm{POS}$ outputs $w$ with probability $(1-\beta)\varepsilon/\beta$ and $u$ otherwise, and symmetrically in world 2 it outputs $v$; then both $\mathrm{POS}$ oracles emit $(1-\beta)(1-\varepsilon)+\beta-(1-\beta)\varepsilon$ mass on $u$ and $(1-\beta)\varepsilon$ on each of $v, w$, and likewise for $\mathrm{NEG}$, so the learner's output law is identical in both worlds. Any hypothesis fails one world: if $h(v) = 0$ then $D_1^+(h = 0) \ge \varepsilon$, and if $h(v) = 1$ then $D_2^-(h = 1) \ge \varepsilon$. Hence the two success events are disjoint under one output law, so their probabilities sum to at most $1$ and one of them is at most $1/2 \le 1 - \delta$, contradicting success with probability strictly above $1 - \delta$. A good expansion adds a page for the two-oracle malicious model.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Sources

- Michael Kearns, Ming Li, *Learning in the presence of malicious errors*, SIAM Journal on Computing 22(4) (1993), Section 2 (two-oracle model with strict accuracy and confidence requirements) and Section 3, Theorem 1. <https://doi.org/10.1137/0222052>
