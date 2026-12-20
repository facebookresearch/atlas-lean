# Linear MDPs with the integrated normalization are low-rank MDPs

Let $(P, r)$ be a linear
MDP with feature map $\phi : S \times A \to \mathbb{R}^\iota$ (`IsLinearMDP`), on a measurable state
space $S$ and a measurable action space $A$ with stages $h = 0, \dots, H - 1$, where $\iota$ is a
finite type with $d$ elements, and suppose that at every stage $h$ the signed measures $\mu_h$ and
the vector $\theta_h$ that represent the transitions and the rewards
(`IsLinearMDPStage`) can be chosen so that $\mu_h$ satisfies the integrated normalization
$\lVert \int_S g \, d\mu_h \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$
(`IntegratedNormalization`). Then the process is a low-rank MDP of dimension $d$
(`IsLowRankMDP`), and at every stage $(\phi, \mu_h)$ is a low-rank decomposition of $P_h$
(`IsLowRankDecomposition`): the feature map of the linear MDP is the first embedding of every stage.
`isLinearMDPStage_and_integratedNormalization_iff` relates the stages of the two notions.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 and Section 3, which notes that the low-rank transition structure has been called the linear MDP by Jin et al., who assume the feature maps known; C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Assumption A.
