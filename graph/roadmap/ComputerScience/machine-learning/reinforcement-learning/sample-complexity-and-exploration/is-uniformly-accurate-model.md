# Uniformly accurate model of an episodic MDP

Consider an episodic Markov decision process
with a measurable state space $S$, a measurable action space $A$, transition kernels $T_h$ for the
stages $h = 0, \dots, H - 1$, a fixed starting state $x_0$ and a single action $a_0$ at time $0$,
and a model given at every stage $h$ by embeddings $\hat\phi_h : S \times A \to \mathbb{R}^\iota$,
for a finite type $\iota$, and $\hat\mu_h = (\hat\mu^{(i)}_h)_{i \in \iota}$, signed measures on
$S$; its transition from $(x, a)$ is the signed measure
$\langle \hat\phi_h(x, a), \hat\mu_h(\cdot) \rangle = \sum_i \hat\phi_h(x, a)_i \, \hat\mu^{(i)}_h$.
The model is *uniformly $\varepsilon$-accurate* if

$$
\int \big\lVert \langle \hat\phi_h(x, a), \hat\mu_h(\cdot) \rangle - T_h(\cdot \mid x, a)
  \big\rVert_{\mathrm{TV}} \, d^\pi_h(dx, da) \le \varepsilon
$$

for every policy $\pi$, a Markov kernel from $S$ to $A$, and every stage $h$, where $d^\pi_h$ is the
state-action distribution of $\pi$ at stage $h$ (`stateActionLaw`) and
$\lVert \sigma - P \rVert_{\mathrm{TV}} = \sup_B \lvert \sigma(B) - P(B) \rvert$ is the total
variation distance, the supremum over the measurable sets $B \subseteq S$, with $P(B)$ the real
value of the measure ($0$ if it is infinite). The integral is the lower Lebesgue integral of a
function with values in $[0, \infty]$, and $\varepsilon$ enters through $\max(\varepsilon, 0)$, its
image in $[0, \infty]$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2, Eq. (1), the performance criterion for a learned model $\hat{\mathcal{M}} = (\hat\phi_{0:H-1}, \hat\mu_{0:H-1})$, which does not say how the total variation norm is normalized.
