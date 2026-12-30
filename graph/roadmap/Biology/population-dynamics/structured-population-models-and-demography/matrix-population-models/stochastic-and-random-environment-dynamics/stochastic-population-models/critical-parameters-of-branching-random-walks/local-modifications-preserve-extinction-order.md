# Local modifications preserve extinction order

This page compares two branching random walks on the same countable set whose reproduction laws coincide outside a fixed set $A$. It asks which relations between their extinction probabilities in $A$ and in another set $B$ carry over from one walk to the other.

**Setting.** A branching random walk (BRW) $(X,\mu)$ on a countable set $X$ is given by a family $\mu = \{\mu_x\}_{x \in X}$ of probability measures on $S_X := \{f\colon X \to \mathbb N : \sum_y f(y) < \infty\}$, its reproduction laws. Each particle at $x$ lives one unit of time and is then replaced by $f(y)$ particles at each $y \in X$, where $f$ is chosen according to $\mu_x$, independently for all particles. The first-moment matrix has entries $m_{xy} = \sum_{f \in S_X} f(y)\,\mu_x(f)$, the expected number of children at $y$ of a particle at $x$, and $\sup_{x \in X} \sum_{y \in X} m_{xy} < \infty$. Write $x \to y$ if $x = y$ or there are $x = x_0, x_1, \dots, x_n = y$ with $m_{x_i x_{i+1}} > 0$ for all $i$, and $x \rightleftharpoons y$ if $x \to y$ and $y \to x$. Every BRW here also satisfies: for every $x \in X$ some $y \rightleftharpoons x$ has $\mu_y\big(f : \sum_{w \rightleftharpoons y} f(w) = 1\big) < 1$, that is, in every class of $\rightleftharpoons$ some vertex has, with positive probability, a number of children inside the class other than $1$. A continuous-time BRW $(X, K)$, whose particles die at rate $1$ and where each particle at $x$ places offspring at $y$ at rate $\lambda k_{xy}$, is treated through its discrete-time counterpart, which records the number and positions of all offspring of a particle before it dies. Two BRWs $(X,\mu)$ and $(X,\nu)$ have the same reproduction laws outside $A \subseteq X$ when $\mu_x = \nu_x$ for all $x \notin A$. Starting from one particle at $x$, let $\mathbf q(x, A)$ be the probability of extinction in $A$ (eventually no particles in $A$), and let $\mathbf q_0(x,A)$ be the probability of extinction before visiting $A$ (no progeny ever in $A$). Let $\mathbf q(A)$ be the vector $(\mathbf q(x,A))_{x \in X}$. Vectors are compared componentwise, and a superscript $\mu$ or $\nu$ marks the walk.

**Theorem.** If two BRWs $\mu, \nu$ on $X$ have the same reproduction laws outside $A$, then the probabilities of extinction before visiting $A$ coincide, $\mathbf q_0^\mu(x,A) = \mathbf q_0^\nu(x,A)$ for all $x \in X$, and for every $B \subseteq X$, $\mathbf q^\mu(A) \le \mathbf q^\mu(B) \iff \mathbf q^\nu(A) \le \mathbf q^\nu(B)$; equality is preserved too when the laws also agree outside $B$.

## Depends on

- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- Theorem 3.1 of the source (Section 3), which the source cites as Theorem 4.1 of D. Bertacchi, P. Braunsteins, S. Hautphenne and F. Zucca, "Extinction probabilities in branching processes with countably many types: a general framework", *ALEA* 19 (2022), 311–338: a BRW has, from some starting point, a positive probability of survival in a set $B$ and extinction in a set $A$ if and only if, from some starting point outside $A$, it has a positive probability of survival in $B$ without ever visiting $A$.

## Sources

- Daniela Bertacchi and Fabio Zucca, "On the Critical Parameters of Branching Random Walks", *Mathematics* 13 (2025), 2962, <https://doi.org/10.3390/math13182962>. Preprint version: arXiv:2507.14676 (2025; version of 30 August 2025), Section 2, Theorem 3.2 (Section 3), <https://doi.org/10.48550/arXiv.2507.14676>.
