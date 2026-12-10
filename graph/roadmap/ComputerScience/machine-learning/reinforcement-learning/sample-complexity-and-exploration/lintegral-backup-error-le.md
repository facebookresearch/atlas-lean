# Accurate low-rank models make Bellman backups approximately linear

Consider an episodic
Markov decision process with a measurable state space $S$, a measurable action space $A$, Markov
transition kernels $T_h$ for the stages $h = 0, \dots, H - 1$, a fixed starting state $x_0$ and a
single action $a_0$ at time $0$, and a uniformly $\varepsilon$-accurate model with embeddings
$\hat\phi_h : S \times A \to \mathbb{R}^\iota$ and $\hat\mu_h$, vectors of signed measures on $S$
(`IsUniformlyAccurateModel`). Then for every stage $h$ and every measurable $V : S \to [0, 1]$,
the vector $\theta_h = \int_S V \, d\hat\mu_h \in \mathbb{R}^\iota$, whose coordinates are the
integrals $\int_S V \, d\hat\mu^{(i)}_h$, satisfies, for every policy $\pi$, a Markov kernel from
$S$ to $A$,

$$
\int \Big\lvert \langle \theta_h, \hat\phi_h(x, a) \rangle
  - \int_S V(x') \, T_h(dx' \mid x, a) \Big\rvert \, d^\pi_h(dx, da) \le \varepsilon ,
$$

where $d^\pi_h$ is the state-action distribution of $\pi$ at stage $h$ (`stateActionLaw`),
$\int_S V(x') \, T_h(dx' \mid x, a)$ is the Bellman backup $\mathbb{E}[V(x_{h+1}) \mid x_h = x,
a_h = a]$ of $V$, and the outer integral is the lower Lebesgue integral of a function with values in
$[0, \infty]$, with $\varepsilon$ read as $\max(\varepsilon, 0)$, as in `IsUniformlyAccurateModel`.
The vector $\theta_h$ does not depend on $\pi$, so the bound holds uniformly over the policies, for
their supremum, which is Lemma 1, written there with a maximum, with this $\theta_h$.

Proof idea: $\langle \theta_h, \hat\phi_h(x, a) \rangle$ is the integral of $V$ against the model's
transition $\sum_i \hat\phi_h(x, a)_i \, \hat\mu^{(i)}_h$, and $\lvert \int V \, d\nu \rvert \le
\sup_B \lvert \nu(B) \rvert$ for every finite signed measure $\nu$, by a Hahn decomposition of
$\nu$, since $V$ takes values in $[0, 1]$; so the error at $(x, a)$ is at most the total variation
distance between the model's transition and $T_h(\cdot \mid x, a)$
(`SignedMeasure.eNorm_inner_sub_integral_le`),
whose integral is at most $\varepsilon$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Lemma 1 and its proof in Appendix A.1, which takes this $\theta_h$.
