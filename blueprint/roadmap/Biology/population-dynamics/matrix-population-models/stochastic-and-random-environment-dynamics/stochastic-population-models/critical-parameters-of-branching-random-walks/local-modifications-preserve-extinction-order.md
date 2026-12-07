# Local modifications preserve extinction order

This page compares two branching random walks on the same countable set whose reproduction laws coincide outside a fixed set $A$. It asks which relations between their extinction probabilities in $A$ and in another set $B$ carry over from one walk to the other.

**Setting.** A branching random walk (BRW) $(X,\mu)$ on a countable set $X$ is given by a family $\mu = \{\mu_x\}_{x \in X}$ of probability measures on $S_X := \{f\colon X \to \mathbb N : \sum_y f(y) < \infty\}$, its reproduction laws. Each particle at $x$ lives one unit of time and is then replaced by $f(y)$ particles at each $y \in X$, where $f$ is chosen according to $\mu_x$, independently for all particles. A continuous-time BRW $(X, K)$, whose particles die at rate $1$ and where each particle at $x$ places offspring at $y$ at rate $\lambda k_{xy}$, is treated through its discrete-time counterpart, which records the number and positions of all offspring of a particle before it dies. Two BRWs $(X,\mu)$ and $(X,\nu)$ have the same reproduction laws outside $A \subseteq X$ when $\mu_x = \nu_x$ for all $x \notin A$. Starting from one particle at $x$, let $\mathbf q(x, A)$ be the probability of extinction in $A$ (eventually no particles in $A$), and let $\mathbf q_0(x,A)$ be the probability of extinction before visiting $A$ (no progeny ever in $A$). Let $\mathbf q(A)$ be the vector $(\mathbf q(x,A))_{x \in X}$. Vectors are compared componentwise, and a superscript $\mu$ or $\nu$ marks the walk.

**Theorem.** If two BRWs $\mu, \nu$ on $X$ have the same reproduction laws outside $A$, then the probabilities of extinction before visiting $A$ coincide, $\mathbf q_0^\mu(x,A) = \mathbf q_0^\nu(x,A)$ for all $x \in X$, and for every $B \subseteq X$, $\mathbf q^\mu(A) \le \mathbf q^\mu(B) \iff \mathbf q^\nu(A) \le \mathbf q^\nu(B)$; equality is preserved too when the laws also agree outside $B$.

## Proof sketch

Extinction in $A$ versus elsewhere is decided by what the process does outside $A$, because a finite modification only changes how particles reproduce while inside $A$; this is why order relations between extinction probability vectors survive local modifications.

## Sources

- Daniela Bertacchi and Fabio Zucca, "On the Critical Parameters of Branching Random Walks", *Mathematics* 13 (2025), 2962, <https://doi.org/10.3390/math13182962>. Preprint version: arXiv:2507.14676 (2025), Theorem 3.2 (Section 3), <https://doi.org/10.48550/arXiv.2507.14676>.
