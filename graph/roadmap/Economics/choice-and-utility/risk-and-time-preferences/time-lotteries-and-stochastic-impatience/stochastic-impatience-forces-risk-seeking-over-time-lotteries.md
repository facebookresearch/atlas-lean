# Stochastic impatience forces risk seeking over time lotteries

*Setting.* Let $[w, b] \subset \mathbb R_{++}$ be an interval of prizes and $T \subseteq \mathbb R_+$ a set of dates with $0 \in T$ that is either a set of consecutive nonnegative integers or an interval. $\Delta$ is the set of simple lotteries on $[w, b] \times T$ with the topology of weak convergence, mixed pointwise, and $\delta_{(x,t)}$ is the lottery paying $x$ at date $t$ for sure. Let $\succsim$ be a complete and transitive relation on $\Delta$; when $T$ is discrete, assume $T$ has at least three elements and $\delta_{(b, t+1)} \succ \delta_{(w, t-1)}$ for every $t$ that is neither the least nor the greatest element of $T$. A *time lottery with prize $x$* is a lottery all of whose support points have prize $x$. The relation is *risk seeking over time lotteries* (RSTL) if $\delta_{(x, \bar t)} \precsim p_x$ for every prize $x$ and every time lottery $p_x$ with prize $x$ and mean date $\bar t = \sum_\tau p_x(x, \tau)\, \tau$. It satisfies *stochastic impatience* if

$$\tfrac12 \delta_{(x_1,t_1)} + \tfrac12 \delta_{(x_2,t_2)} \succsim \tfrac12 \delta_{(x_1,t_2)} + \tfrac12 \delta_{(x_2,t_1)}$$

whenever $t_1 < t_2$ in $T$ and $x_1 > x_2$ in $[w, b]$.

The axioms:

1. Outcome monotonicity: $x > y$ implies $\delta_{(x,s)} \succ \delta_{(y,s)}$ for every $s \in T$.
2. Impatience: $t < s$ implies $\delta_{(x,t)} \succ \delta_{(x,s)}$ for every prize $x$.
3. No future bias: for prizes $x, y$, dates $t < s$ and $\tau > 0$ with $t + \tau, s + \tau \in T$, $\delta_{(x,t)} \sim \delta_{(y,s)}$ implies $\delta_{(x,t+\tau)} \precsim \delta_{(y,s+\tau)}$.
4. Independence: $p \succsim q$ iff $\lambda p + (1-\lambda) r \succsim \lambda q + (1-\lambda) r$, for all $p, q, r \in \Delta$ and $\lambda \in (0,1)$.
5. Continuity: $\{q : p \succsim q\}$ and $\{q : q \succsim p\}$ are closed for every $p \in \Delta$.

**Theorem.** If $\succsim$ satisfies Axioms 1–5 and stochastic impatience, then it is risk seeking over time lotteries.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (appendix) starts from the expected-utility representation of Axioms 1–5 on simple lotteries over the infinite outcome set $[w, b] \times T$.

## Sources

- P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, "Time lotteries and stochastic impatience", *Econometrica* 88(2) (2020), 619–656, <https://doi.org/10.3982/ECTA16427>, Section 2 (setting, time lotteries, Definition 1) and Section 3 (Definition 2, Axioms 1–5, Theorem 1). Read in the authors' accepted version deposited in a university repository, which identifies itself as the accepted version of this article. The page writes the conclusion of No Future Bias as $\delta_{(x,t+\tau)} \precsim \delta_{(y,s+\tau)}$, the form the source uses in the representation that follows ($U(x,t) = U(y,s)$ implies $U(x,t+\tau) \le U(y,s+\tau)$) and in its gloss of the axiom.
