# Choosing between two treatments from the observed history

Let $a$ and $b$ be the arms of
an experiment with rewards in $[0,1]$ almost surely and means $\mu_a\lt \mu_b$. For $0\lt \delta<1$
and $D=\mu_b-\mu_a$, set $B=2\lceil128\log(16/(\delta D))/D^2\rceil$. At any fixed horizon
$n\ge B$, under the canonical law of successive elimination with confidence parameter $\delta$,
the probability that the procedure has stopped, recommends $b$, and has used at most $B$ samples
is at least $1-\delta$. The radius after each surviving arm has been sampled $t\ge1$ times is
$\sqrt{\log(10t^2/\delta)/t}$; any rounds replayed after stopping do not count as samples.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3, p. 1086, and Theorem 8, pp. 1086–1087, specialized to two arms. The source does not specify this numerical budget. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
