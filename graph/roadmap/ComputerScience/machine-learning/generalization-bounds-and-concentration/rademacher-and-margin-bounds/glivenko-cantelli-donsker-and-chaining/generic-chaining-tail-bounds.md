# Generic chaining tail bounds for mixed-tail processes

For processes with mixed sub-Gaussian and sub-exponential increments, generic chaining gives high-probability bounds on the supremum in terms of Talagrand's $\gamma_2$ and $\gamma_1$ functionals plus diameter terms.

Let $T$ be a nonempty countable set, $(X_t)_{t \in T}$ a real process, and $d_1, d_2$ pseudometrics on $T$ such that for all $s, t \in T$ and $u \ge 0$,

$$
\Pr\big( |X_s - X_t| > \sqrt{u}\, d_2(s,t) + u\, d_1(s,t) \big) \le 2 e^{-u}
$$

(the strict inequality makes the condition automatic when $s = t$). For $\alpha \in \{1, 2\}$ let $\gamma_\alpha(T, d_\alpha) = \inf\sup_{t}\sum_{k \ge 0}2^{k/\alpha}d_\alpha(t, T_k)$, the infimum over admissible sequences $T_0 \subseteq T_1 \subseteq \dots \subseteq T$ with $|T_0| = 1$ and $|T_k| \le 2^{2^k}$, and let $\Delta_\alpha$ be the $d_\alpha$-diameter of $T$.

**Theorem (Dirksen).** There is an absolute constant $C$ such that for every $t_0 \in T$ and $u \ge 1$, with probability at least $1 - e^{-u}$,

$$
\sup_{t \in T}|X_t - X_{t_0}| \le C\big( \gamma_2(T, d_2) + \gamma_1(T, d_1) + \sqrt{u}\,\Delta_2 + u\,\Delta_1 \big),
$$

and for every $1 \le p < \infty$, $\big(\mathbb{E}\sup_t |X_t - X_{t_0}|^p\big)^{1/p} \le C(\gamma_2(T,d_2) + \gamma_1(T,d_1) + \sqrt{p}\,\Delta_2 + p\,\Delta_1)$.

## Expansion

Choose admissible sequences nearly optimal for each metric, combine them into a single chain, start it at the level $l$ with $2^{l}$ comparable to $u$, and bound each link $X_{\pi_{k+1}(t)} - X_{\pi_k(t)}$ at the finer levels $k \ge l$ by the mixed tail at level $C\,2^{k}$ with a sufficiently large constant $C$; the factor $e^{-C2^k}$ then pays for a union bound over the at most $2^{2^{k+2}}$ links at step $k$, which $e^{-2^k}$ would not. Summing over $k \ge l$ yields the $\gamma$ terms, while the first step, from $t_0$ to level $l$, gives the diameter terms in $u$. A good expansion adds pages for admissible sequences, the $\gamma_\alpha$ functionals and the chain-combination lemma; the Bernstein-type increment condition covers sums of independent sub-exponential variables.

## Depends on

- [Talagrand's $\gamma_\alpha$ functional](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/gamma-functional.md)

## Proof depends on

- [Talagrand's $\gamma_\alpha$ functional](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/gamma-functional.md)
- [Generic chaining bound for Gaussian processes](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/integral-i-sup-le-gamma-two-of-is-gaussi.md)

## Sources

- Sjoerd Dirksen, *Tail bounds via generic chaining*, Electronic Journal of Probability 20 (2015), Theorem 3.5 and Section 3 (tail and moment bounds via generic chaining for mixed tails). <https://doi.org/10.1214/ejp.v20-3760>
