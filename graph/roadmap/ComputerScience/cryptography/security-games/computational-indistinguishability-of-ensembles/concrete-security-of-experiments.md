# Concrete (resource-bounded) security of experiments

A pair of experiments is $(t, q, \varepsilon)$-secure if every adversary that runs in time at most $t$ in a fixed machine model and makes at most $q$ oracle calls of each kind has advantage at most $\varepsilon$ in telling the two experiments apart.

Fix a set of adversaries and, for each adversary $a$:

- two experiments $G_0(a)$ and $G_1(a)$, probability distributions on $\{\mathsf{true}, \mathsf{false}\}$;
- a predicate $\mathrm{runsWithin}(a, t)$ of the fixed machine model, read as "$a$ runs in time at most $t$";
- the adversary's code $\mathrm{code}(a)$, a program that makes oracle calls and [private random draws](../monadic-adversaries-sampling-as-an-operation/with-sample.md);
- a labelling $\mathrm{kind}$ of the oracle calls by kinds.

For $t, q \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$, the experiments are *$(t, q, \varepsilon)$-concretely secure* if every adversary $a$ satisfies

$$
\mathrm{Adv}(a) = \bigl|\Pr[G_0(a) = \mathsf{true}] - \Pr[G_1(a) = \mathsf{true}]\bigr| \le \varepsilon
$$

whenever two conditions hold: $\mathrm{runsWithin}(a, t)$, and for every kind $k$, $\mathrm{code}(a)$ makes at most $q$ oracle calls of kind $k$ along every path. This is the [distinguishing advantage](../games-and-advantages/advantage.md), and the second condition is the [query budget for one oracle kind](../oracle-algorithms/query-kind-bounded.md).

Private draws do not count against the query budget. The bound holds vacuously if no adversary meets both caps.

## Remarks

Two pages state how concrete bounds are used. [Concrete security by reduction](of-reduction.md) transfers a bound along a reduction with explicit resources and loss. [Passing from concrete to asymptotic security](asymptotically-secure.md) obtains asymptotic security from concrete bounds at polynomial budgets with negligible errors.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- M. Bellare, A. Desai, E. Jokipii and P. Rogaway, "A Concrete Security Treatment of Symmetric Encryption", Proceedings of the 38th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 1997.
