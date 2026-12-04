# Linear Markov decision process with a feature map

Consider a decision process with a
measurable state space $S$, a measurable action space $A$ and stages $h = 0, \dots, H - 1$ (the
source's $1, \dots, H$), given for each stage $h$ by a transition kernel $\mathbb{P}_h$ from
$S \times A$ to $S$, that is, a measurable map $(x, a) \mapsto \mathbb{P}_h(\cdot \mid x, a)$ into
the measures on $S$, where $S \times A$ carries the product σ-algebra, and by a reward
$r_h : S \times A \to \mathbb{R}$. Let $\phi : S \times A \to \mathbb{R}^d$ be a feature map, where
$\mathbb{R}^d$ is the Euclidean space $\mathbb{R}^\iota$ of a finite type $\iota$ with $d$
elements. The process is a *linear MDP with feature map* $\phi$ if it is an episodic Markov
decision process, that is, every $\mathbb{P}_h(\cdot \mid x, a)$ is a probability measure and every
$r_h$ is measurable with values in $[0, 1]$, if $\lVert \phi(x, a) \rVert_2 \le 1$ for all
$(x, a)$, and if, for every stage $h$, there are $d$ signed measures
$\mu_h = (\mu_h^{(i)})_{i \in \iota}$ on $S$ and a vector $\theta_h \in \mathbb{R}^d$ such that

$$
\mathbb{P}_h(B \mid x, a) = \langle \phi(x, a), \mu_h(B) \rangle
  = \sum_{i \in \iota} \phi(x, a)_i \, \mu_h^{(i)}(B), \qquad
r_h(x, a) = \langle \phi(x, a), \theta_h \rangle
$$

for all $(x, a)$ and every measurable $B \subseteq S$, and
$\max \{\lVert \mu_h(S) \rVert_2, \lVert \theta_h \rVert_2\} \le \sqrt d$, where
$\mu_h(S) = (\mu_h^{(i)}(S))_{i \in \iota}$ is the vector of total masses. The feature map is a
parameter, while $\mu_h$ and $\theta_h$ are only asserted to exist; no measurability of $\phi$ is
asked. Signed measures take real values, so they are finite. The source takes $A$ finite and
$H \ge 1$, which the definition does not use.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the episodic setting, with the transition kernels $\mathbb{P}_h$) and Assumption A; the source does not state that the rewards are measurable.
