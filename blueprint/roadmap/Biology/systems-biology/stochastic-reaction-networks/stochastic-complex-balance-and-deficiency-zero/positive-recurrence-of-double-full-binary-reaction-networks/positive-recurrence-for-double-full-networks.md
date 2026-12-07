# Positive recurrence for double-full networks

This page concerns stochastic mass-action models of binary reaction networks that contain every double complex $2S_i$. It asks which path condition in the reaction graph makes the Markov chain positive recurrent on its closed irreducible components, and makes it reach them in finite expected time, for every choice of rate constants.

**Setting.** A reaction network $(\mathcal S,\mathcal C,\mathcal R)$ has species $\mathcal S=\{S_1,\dots,S_d\}$, complexes $\mathcal C\subset\mathbb Z^d_{\ge0}$ and reactions $\mathcal R\subset\mathcal C\times\mathcal C$. A reaction $(y,y')$ is written $y\to y'$, and $y_i$ is the $i$th coordinate of the complex $y$. The *reaction graph* is the directed graph whose nodes are the complexes and whose edges are the reactions. The stochastic mass-action model of the network is the continuous-time Markov chain $X(t)$ on $\mathbb Z^d_{\ge0}$. Its state $x=(x_1,\dots,x_d)$ gives the counts of the species, and it jumps from $x$ by $y'-y$ at rate

$$\lambda_{y\to y'}(x)=\kappa_{y\to y'}\prod_{i=1}^d\frac{x_i!}{(x_i-y_i)!}\mathbf 1_{\{x_i\ge y_i\}}.$$

Here the rate constant $\kappa_{y\to y'}$ is a positive constant attached to the reaction $y\to y'$, and $\mathbf 1_{\{x_i\ge y_i\}}$ equals $1$ when $x_i\ge y_i$ and $0$ otherwise.

The network is *binary* if every complex has total molecularity at most $2$. A *double complex* is one of the form $2S_i$, a *unary complex* one of the form $S_i$, and the *zero complex* $\emptyset$ is the zero vector. The network is *double-full* if $2S_i\in\mathcal C$ for every $i$.

A *closed irreducible component* of the state space is a set of states in which each state can be reached from each other state and which the chain cannot leave. For an initial state $x_0\in\mathbb Z^d_{\ge0}$, that is $X(0)=x_0$, the time $\tau_{x_0}$ is the time the process started at $x_0$ needs to enter the union of the closed irreducible components, and $\mathbb E$ denotes expectation.

**Theorem.** Let $(\mathcal S,\mathcal C,\mathcal R)$ be a binary, double-full network in which, for every double complex $2S_i$, the reaction graph contains a directed path from $2S_i$ to a unary complex or to the zero complex $\emptyset$. Then, for every choice of rate constants, every state in a closed irreducible component of the state space is positive recurrent, and from every initial state $x_0$ the time $\tau_{x_0}$ to enter the union of the closed irreducible components has $\mathbb E[\tau_{x_0}]<\infty$.

## Expansion

The proof is a Foster–Lyapunov argument with $V(x)=\sum_{i=1}^d\bigl(x_i(\ln x_i-1)+1\bigr)$ (convention $0\ln0=0$), controlled along *tier sequences*: sequences of states going to infinity, along which the complexes are partitioned into tiers by the growth rate of their mass-action monomials. Double-fullness forces the fastest-growing tier along every tier sequence to consist of binary complexes, and the path hypothesis provides a descending reaction from that top tier to a unary or zero complex, which yields negative drift of $V$ outside a finite set.

## Sources

- David F. Anderson and Jinsu Kim, "Some Network Conditions for Positive Recurrence of Stochastically Modeled Reaction Networks", SIAM Journal on Applied Mathematics 78 (2018), 2692–2713, <https://doi.org/10.1137/17m1161427>; numbering as in arXiv:1710.11263: Theorem 2.2.
