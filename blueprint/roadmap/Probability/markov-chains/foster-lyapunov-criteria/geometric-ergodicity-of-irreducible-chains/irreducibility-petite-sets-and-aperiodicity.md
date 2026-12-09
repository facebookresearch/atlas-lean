
# Irreducibility, petite sets and aperiodicity

Let $\Phi = (\Phi_n)_{n \ge 0}$ be a time-homogeneous Markov chain on a measurable space $(\mathsf X, \mathcal B(\mathsf X))$ with transition kernel $P$, and let $L(x, A) = \mathbb P_x(\Phi_n \in A \text{ for some } n \ge 1)$.

- **$\varphi$-irreducible.** For a nonzero measure $\varphi$ on $\mathcal B(\mathsf X)$, the chain is *$\varphi$-irreducible* if $L(x, A) > 0$ for all $x \in \mathsf X$ whenever $\varphi(A) > 0$.
- **$\psi$-irreducible.** A probability measure $\psi$ is a *maximal irreducibility measure* if the chain is $\psi$-irreducible and, for every nonzero measure $\varphi'$, the chain is $\varphi'$-irreducible if and only if $\varphi'$ is absolutely continuous with respect to $\psi$. The chain is *$\psi$-irreducible* if it is $\varphi$-irreducible for some $\varphi$ and $\psi$ is a maximal irreducibility measure; then $\mathcal B^+(\mathsf X) = \{A : \psi(A) > 0\}$.
- **Small and petite sets.** A set $C$ is *$\nu_m$-small* if $P^m(x, \cdot) \ge \nu_m(\cdot)$ for all $x \in C$, for some $m \ge 1$ and a nontrivial measure $\nu_m$. It is *$\nu_a$-petite* if $\sum_{n \ge 0} a(n)\, P^n(x, \cdot) \ge \nu_a(\cdot)$ for all $x \in C$, for some probability distribution $a$ on $\{0, 1, 2, \dots\}$ and a nontrivial measure $\nu_a$.
- **Aperiodic.** For a $\psi$-irreducible chain, a *$d$-cycle* is a collection of disjoint sets $D_1, \dots, D_d$ with $P(x, D_{i+1}) = 1$ for $x \in D_i$ (indices modulo $d$) and $\psi\bigl((\bigcup_i D_i)^c\bigr) = 0$. The *period* is the largest $d$ for which a $d$-cycle exists, and the chain is *aperiodic* if its period is $1$.
- **Invariance and drift.** A probability measure $\pi$ is *invariant* if $\pi(A) = \int \pi(dx)\, P(x, A)$ for all $A$. A $\psi$-irreducible chain with an invariant probability measure is *positive recurrent*. For $V \colon \mathsf X \to [1, \infty]$, the *drift* is $\Delta V(x) = \int P(x, dy)\, V(y) - V(x)$. For $C \in \mathcal B(\mathsf X)$, $\tau_C = \inf\{n \ge 1 : \Phi_n \in C\}$ is the return time to $C$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of a Markov chain on a measurable space; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag, London, 1993, <https://doi.org/10.1007/978-1-4471-3267-7> (version read: the authors' online edition compiled September 2005, <http://probability.ca/MT>; the second edition, Cambridge University Press, 2009, was not read): Section 4.2 ($\varphi$-irreducibility and the notation for $\psi$-irreducibility), Sections 5.2 and 5.5.2 (small and petite sets), Section 5.4.3 (cycles, period and aperiodicity), Chapters 10 and 14–15 (invariant measures, positivity and the drift operator). The definition of the period through the maximal cycle uses the source's Theorem 5.4.4, which shows that the maximal cycle exists.
