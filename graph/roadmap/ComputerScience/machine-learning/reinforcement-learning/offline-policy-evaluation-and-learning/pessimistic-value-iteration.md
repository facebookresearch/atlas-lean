# Run of pessimistic value iteration

Let $S$ be a set of states and $A$ a finite set of
actions, either of which may be empty, and let $H \in \mathbb{N}$ be a horizon, $H = 0$ included.
For each stage $h = 1, \ldots, H$, let $\widehat{\mathbb{B}}_h$ send every function
$f : S \to \mathbb{R}$ to an estimated Bellman backup
$\widehat{\mathbb{B}}_h f : S \times A \to \mathbb{R}$ and $\Gamma_h$ send it to a penalty
$\Gamma_h(f) : S \times A \to \mathbb{R}$, both built from the dataset $\mathcal{D}$, which enters
only through them; a penalty built from the dataset alone is a constant map. Functions
$\widehat V_h : S \to \mathbb{R}$ for $h = 1, \ldots, H + 1$, functions
$\widehat Q_h : S \times A \to \mathbb{R}$ and stochastic policies $\hat\pi_h$ for
$h = 1, \ldots, H$ form a run of pessimistic value iteration if $\widehat V_{H+1} = 0$ and, for
$h = H, H - 1, \ldots, 1$, with
$\overline Q_h = \widehat{\mathbb{B}}_h \widehat V_{h+1} - \Gamma_h(\widehat V_{h+1})$:
$\widehat Q_h(x, a) = \min\{\overline Q_h(x, a), H - h + 1\}^+$, where $y^+ = \max(y, 0)$; at
every state $x$, the distribution $\hat\pi_h(\cdot \mid x)$ maximizes
$\langle \widehat Q_h(x, \cdot), \pi_h(\cdot \mid x) \rangle_A
= \sum_{a \in A} \pi_h(a \mid x)\, \widehat Q_h(x, a)$ over all stochastic policies $\pi_h$; and
$\widehat V_h(x) = \langle \widehat Q_h(x, \cdot), \hat\pi_h(\cdot \mid x) \rangle_A$. The output
of the run is $\mathrm{Pess}(\mathcal{D}) = (\hat\pi_h)_{h=1}^{H}$. When $S$ is nonempty, $A$ is
empty and $H \ge 1$, there is no stochastic policy, so there is no run.

In Lean the stages are numbered from $0$: the stage `h : Fin H` is the stage $h + 1$, whose cap
$H - (h + 1) + 1$ is $H - h$, and `Fin.last H` is the stage $H + 1$.

## Remarks

The source's claims beyond the statement above. Jin, Yang and Wang present PEVI as a meta-algorithm that builds, from the dataset
$\mathcal{D}$, an estimated Bellman operator $\widehat{\mathbb{B}}_h$ for which
$\widehat{\mathbb{B}}_h \widehat V_{h+1}$ approximates $\mathbb{B}_h \widehat V_{h+1}$, where
$\widehat V_{h+1}$ is the value estimate that the meta-algorithm computes from $\mathcal{D}$; the
operator may stay implicit, as only $\widehat{\mathbb{B}}_h \widehat V_{h+1}$ is used (Section 4.1,
p. 9). Their setting is an episodic Markov decision process
$(\mathcal{S}, \mathcal{A}, H, \mathcal{P}, r)$ with transition kernels $\mathcal{P}_h$ and
rewards $r_h \in [0, 1]$ (Section 2.1, p. 4). They describe the penalty as the exploration bonus of
online reinforcement learning with its sign reversed, and say that this makes the method easy to
implement and compatible with general function approximation (Abstract, p. 1). The source states
this without proof.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1 (PEVI), which constructs $\widehat{\mathbb{B}}_h \widehat V_{h+1}$ and $\Gamma_h$ from the dataset of an episodic Markov decision process with rewards in $[0, 1]$ (Section 2.1) at each step.
