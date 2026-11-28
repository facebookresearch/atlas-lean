# Approximate value iteration policy loss

Consider an infinite-horizon discounted Markov decision process with a finite
nonempty state set $S$, a finite nonempty action set $A$, real one-step rewards
$r(s,a)$, and transition probabilities $P(s,a,s')\ge 0$ satisfying
$\sum_{s'\in S}P(s,a,s')=1$ for every $(s,a)$. Let $0\le\gamma<1$. Write $T$
for the Bellman optimality operator, $T_\pi$ for the Bellman operator of a
deterministic stationary policy $\pi:S\to A$, $V^*$ for the optimal value and
$V^\pi$ for the value of $\pi$, and let
$\|U\|_\infty=\max_{s\in S}|U(s)|$ for $U:S\to\mathbb R$.

Let $(V_n)_{n\ge 0}$ be any sequence in $\mathbb R^S$, and let $\varepsilon$
be a real number such that the step errors $\varepsilon_n=TV_n-V_{n+1}$
satisfy $\|\varepsilon_n\|_\infty\le\varepsilon$ for every $n\ge 0$.
For each $n$, let $\pi_n:S\to A$ be any deterministic stationary policy
that is greedy with respect to $V_n$, i.e. $T_{\pi_n}V_n=TV_n$. This means
it chooses a maximizing action in each state, with no fixed tie-breaking rule.
Then

$$
\limsup_{n\to\infty}\|V^*-V^{\pi_n}\|_\infty
    \le \frac{2\gamma}{(1-\gamma)^2}\,\varepsilon.
$$

## Proof

Set $d_n=\|V^*-V_n\|_\infty$. Since $TV^*=V^*$, the triangle inequality,
the $\gamma$-contraction of $T$, and the step error bound give
$d_{n+1}\le\gamma d_n+\varepsilon$. Set $b=\varepsilon/(1-\gamma)$, which is
nonnegative as $\varepsilon\ge\|\varepsilon_0\|_\infty\ge 0$, so that
$\gamma b+\varepsilon=b$. Induction gives $d_n\le \gamma^n d_0+b$.
Applying the greedy-policy loss estimate (2.3) with $W=V_n$ and $\pi=\pi_n$
then bounds the nonnegative policy loss by
$\frac{2\gamma}{1-\gamma}(\gamma^n d_0+b)$. This upper bound tends to
$\frac{2\gamma}{1-\gamma}b$, giving (2.2) without assuming the iterates converge.

## Remarks

Munos's approximate value iteration fixes an approximation operator
$\mathcal A:\mathbb R^S\to\mathbb R^S$ and an arbitrary $V_0\in\mathbb R^S$,
and its iterates satisfy $V_{n+1}=\mathcal A(TV_n)$ for every $n\ge 0$. They
are one such sequence: the bound uses $\mathcal A$ only through the step
errors, so it holds as well for a sequence that comes from no fixed
$\mathcal A$. A process with transition rewards $r(s,a,s')$ is the case of
the one-step rewards $r(s,a)=\sum_{s'\in S}P(s,a,s')\,r(s,a,s')$, which is
how such rewards enter $T$ and $T_\pi$.

## Sources

- R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561 (2007), [DOI 10.1137/040614384](https://doi.org/10.1137/040614384). [Author manuscript, HAL inria-00124685 v1](https://www.cs.berkeley.edu/~pabbeel/cs287-fa09/readings/Munos-avi-siam.pdf), §1, equation (1.1); Preliminaries; §2, equations (2.1)–(2.3).
