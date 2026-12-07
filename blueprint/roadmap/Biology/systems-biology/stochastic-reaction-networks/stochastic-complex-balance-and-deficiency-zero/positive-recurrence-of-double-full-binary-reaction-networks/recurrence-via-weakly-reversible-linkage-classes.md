# Recurrence via weakly reversible linkage classes

This page concerns stochastic mass-action models of double-full binary reaction networks in which some double complex has no directed path to a unary or the zero complex. It asks how weakly reversible linkage classes made of binary complexes can take the place of that path condition for positive recurrence, for every choice of rate constants.

**Setting.** A reaction network $(\mathcal S,\mathcal C,\mathcal R)$ has species $\mathcal S=\{S_1,\dots,S_d\}$, complexes $\mathcal C\subset\mathbb Z^d_{\ge0}$ and reactions $\mathcal R\subset\mathcal C\times\mathcal C$. A reaction $(y,y')$ is written $y\to y'$, and $y_i$ is the $i$th coordinate of the complex $y$. The *reaction graph* is the directed graph whose nodes are the complexes and whose edges are the reactions. The stochastic mass-action model of the network is the continuous-time Markov chain $X(t)$ on $\mathbb Z^d_{\ge0}$. Its state $x=(x_1,\dots,x_d)$ gives the counts of the species, and it jumps from $x$ by $y'-y$ at rate

$$\lambda_{y\to y'}(x)=\kappa_{y\to y'}\prod_{i=1}^d\frac{x_i!}{(x_i-y_i)!}\mathbf 1_{\{x_i\ge y_i\}}.$$

Here the rate constant $\kappa_{y\to y'}$ is a positive constant attached to the reaction $y\to y'$, and $\mathbf 1_{\{x_i\ge y_i\}}$ equals $1$ when $x_i\ge y_i$ and $0$ otherwise.

The network is *binary* if every complex has total molecularity at most $2$. A *binary complex* is one of the form $S+\widetilde S$ with species $S,\widetilde S$. A *double complex* is one of the form $2S$ with $S$ a species, a *unary complex* one of the form $S$, and the *zero complex* $\emptyset$ is the zero vector. The network is *double-full* if $2S_i\in\mathcal C$ for every $i$.

The *linkage classes* are the connected components of the reaction graph. They are numbered $\mathcal L_1,\dots,\mathcal L_\ell$, where $\ell$ is their number. A linkage class is *weakly reversible* if it is strongly connected. A linkage class contains a species $S$ if $S$ appears in one of its complexes.

A *closed irreducible component* of the state space is a set of states in which each state can be reached from each other state and which the chain cannot leave. For an initial state $x_0\in\mathbb Z^d_{\ge0}$, that is $X(0)=x_0$, the time $\tau_{x_0}$ is the time the process started at $x_0$ needs to enter the union of the closed irreducible components, and $\mathbb E$ denotes expectation.

**Theorem.** Let $(\mathcal S,\mathcal C,\mathcal R)$ be a double-full binary network with linkage classes $\mathcal L_1,\dots,\mathcal L_\ell$, and let $m$ be an integer with $1\le m<\ell$. Suppose that, for $i\le m$, $\mathcal L_i$ is weakly reversible with only binary complexes and contains species $S,\widetilde S$ (possibly equal) with $S+\widetilde S\in\mathcal C$ and a directed path from $S+\widetilde S$ to a unary or the zero complex. Suppose also that every double complex $2S$ either lies in some $\mathcal L_i$ with $i\le m$ or has a directed path to a unary or the zero complex. Then, for every choice of rate constants, every state in a closed irreducible component of the state space is positive recurrent, and from every initial state $x_0$ the time $\tau_{x_0}$ to enter the union of the closed irreducible components has $\mathbb E[\tau_{x_0}]<\infty$.

## Sources

- David F. Anderson and Jinsu Kim, "Some Network Conditions for Positive Recurrence of Stochastically Modeled Reaction Networks", SIAM Journal on Applied Mathematics 78 (2018), 2692–2713, <https://doi.org/10.1137/17m1161427>; numbering as in arXiv:1710.11263: Theorem 5.4.
