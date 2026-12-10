# Features in the probability simplex give linear MDPs

Let $S$ and $A$ be measurable spaces,
$\iota$ a finite type with $d$ elements and $\phi : S \times A \to \mathbb{R}^\iota$ a measurable
feature map whose values lie in the probability simplex
$\{\psi : \psi_i \ge 0, \ \sum_i \psi_i = 1\}$. For each stage $h = 0, \dots, H - 1$ let
$\nu_h^{(i)}$, $i \in \iota$, be arbitrary probability measures on $S$ and let
$\theta_h \in \mathbb{R}^d$ satisfy $\lVert \theta_h \rVert_2 \le \sqrt d$ and
$0 \le \langle \phi(x, a), \theta_h \rangle \le 1$ for all $(x, a)$. Then the maps
$(x, a) \mapsto \sum_i \phi(x, a)_i \, \nu_h^{(i)}$ are transition kernels $\mathbb{P}_h$, and
with the rewards $r_h(x, a) = \langle \phi(x, a), \theta_h \rangle$ they make an episodic Markov
decision process that is a linear MDP with feature map $\phi$, with the signed measures
$\mu_h^{(i)} = \nu_h^{(i)}$ and the vectors $\theta_h$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Example 2.2, which takes any $\theta_h$ with $\lVert \theta_h \rVert_\infty \le 1$, a bound that gives $\lVert \theta_h \rVert_2 \le \sqrt d$; the setting of its Section 2 asks the rewards to lie in $[0, 1]$. The source does not state that $\phi$ is measurable, which makes the maps kernels.
