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

The source's claims beyond the statement above. Jin, Yang and Wang write: "We consider a meta-algorithm, namely PEVI, which
constructs an estimated Bellman operator $\widehat{\mathbb{B}}_h$ based on the dataset
$\mathcal{D}$ so that
$\widehat{\mathbb{B}}_h \widehat V_{h+1} : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$
approximates $\mathbb{B}_h \widehat V_{h+1} : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$. Here
$\widehat V_{h+1} : \mathcal{S} \to \mathbb{R}$ is an estimated value function constructed by the
meta-algorithm based on $\mathcal{D}$. Note that such a construction of $\widehat{\mathbb{B}}_h$ can
be implicit in the sense that the meta-algorithm only relies on
$\widehat{\mathbb{B}}_h \widehat V_{h+1}$ instead of $\widehat{\mathbb{B}}_h$ itself." (Section 4.1,
p. 9), for an episodic Markov decision process: "We consider an episodic MDP
$(\mathcal{S}, \mathcal{A}, H, \mathcal{P}, r)$ with the state space $\mathcal{S}$, action space
$\mathcal{A}$, horizon $H$, transition kernel $\mathcal{P} = \{\mathcal{P}_h\}_{h=1}^H$, and reward
function $r = \{r_h\}_{h=1}^H$. We assume the reward function is bounded, that is,
$r_h \in [0, 1]$ for all $h \in [H]$." (Section 2.1, p. 4). Of the penalty they write: "Such a
penalty function simply flips the sign of the bonus function for promoting exploration in online
RL, which makes it easily implementable and compatible with general function approximators."
(Abstract, p. 1). The source states this without proof.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1 (PEVI), which constructs $\widehat{\mathbb{B}}_h \widehat V_{h+1}$ and $\Gamma_h$ from the dataset of an episodic Markov decision process with rewards in $[0, 1]$ (Section 2.1) at each step.
