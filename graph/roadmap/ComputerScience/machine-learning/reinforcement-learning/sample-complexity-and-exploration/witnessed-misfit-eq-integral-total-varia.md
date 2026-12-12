# Witnessed model misfit for all test functions bounded by one

Let $M^\star$ (the true
model) and $M'$ be models of a contextual decision process on a countable set of contexts
$\mathcal{X}$ with measurable singletons and a countable set of actions $\mathcal{A}$ with
measurable singletons, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$
be deterministic policies and $h \in \mathbb{N}$. For the class $\mathcal{F}$ of all measurable
functions $f : \mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to
\mathbb{R}$ with $|f| \le 1$, the witnessed model misfit and the average over $x_h \sim \pi$ of
the per-context suprema
$\sup_{f \in \mathcal{F}} \big(\mathbb{E}_{M'_{x_h, a_h}} f - \mathbb{E}_{M^\star_{x_h, a_h}}
f\big)$ coincide, and both equal

$$
\mathbb{E}_{x_h \sim \pi} \big\lVert R'_{x_h, a_h} \circ P'_{x_h, a_h} - R^\star_{x_h, a_h}
\circ P^\star_{x_h, a_h} \big\rVert_{\mathrm{TV}}, \qquad a_h = \pi'(x_h),
$$

where $R_{x,a} \circ P_{x,a}$ is the law of $(r, x')$ with $r \sim R(x, a)$ and
$x' \sim P_{x,a}$ independent, and
$\lVert P_1 - P_2 \rVert_{\mathrm{TV}} = 2 \sup_B |P_1(B) - P_2(B)|$ over measurable sets
$B \subseteq \mathbb{R} \times \mathcal{X}$. Moreover a single $f \in \mathcal{F}$ attains the
per-context bound at every context $x$ at once:

$$
\mathbb{E}_{M'_{x, a}} f - \mathbb{E}_{M^\star_{x, a}} f = \big\lVert R'_{x, a} \circ P'_{x, a} -
R^\star_{x, a} \circ P^\star_{x, a} \big\rVert_{\mathrm{TV}}, \qquad a = \pi'(x).
$$

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Eq. (3), which states that $\mathcal{W}$ is the average total variation, and footnote 7, which writes the total variation of discrete laws as $\sum_x |P_1(x) - P_2(x)|$; the equality with the average of the per-context suprema and the form $2 \sup_B |P_1(B) - P_2(B)|$ are derived here.
