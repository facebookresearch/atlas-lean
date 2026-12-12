# Probabilistic oracle program and its semantics against a stateful handler

Fix an *oracle interface*: a set $Q$ of queries and, for each $q \in Q$, a set $R(q)$ of possible responses. Fix also a *sampling family*: a set $I$ of sampling operations and, for each $i \in I$, a set $B(i)$ of outcomes with a discrete probability distribution (probability mass function) $\mu_i$ on $B(i)$. A *probabilistic oracle program* returning values in $X$ is a well-founded tree built from three constructors:

- $\mathsf{return}(x)$, for $x \in X$;
- $\mathsf{query}(q, k)$, which asks $q \in Q$ and continues with the program $k(r)$ on response $r \in R(q)$;
- $\mathsf{sample}(i, k)$, which draws a private outcome $b \in B(i)$ and continues with the program $k(b)$.

These are the programs of the free monad on the operations $I \sqcup Q$, with sequential composition as its bind.

Let $\Sigma$ be a set of states. A *stateful probabilistic handler* $h$ assigns to each state $\sigma \in \Sigma$ and query $q \in Q$ a discrete distribution $h(\sigma, q)$ on $R(q) \times \Sigma$. The **run** of a program from a state is the discrete distribution on $X \times \Sigma$ defined by recursion on the program:

- the run of $\mathsf{return}(x)$ from $\sigma$ is the point mass at $(x, \sigma)$;
- the run of $\mathsf{sample}(i, k)$ from $\sigma$ draws $b$ from $\mu_i$ and then runs $k(b)$ from $\sigma$, the state being unchanged;
- the run of $\mathsf{query}(q, k)$ from $\sigma$ draws $(r, \sigma')$ from $h(\sigma, q)$ and then runs $k(r)$ from $\sigma'$.

## Expansion

The programs of the sources draw their private coins uniformly from finite sets, and have finitely many branches at every node; these are the case of a sampling family whose operations are uniform draws from nonempty finite sets, and of trees whose response sets at their nodes are finite. A stateless oracle is the case of a singleton state space.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 2.3.3 (interactive state) and Section 4.4.1, Attack Game 4.2 (adaptive oracle calls).
- M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs", Advances in Cryptology (EUROCRYPT 2006), LNCS 4004, 2006, Sections 3.1–3.2 (sample-then-assign and game oracles).
