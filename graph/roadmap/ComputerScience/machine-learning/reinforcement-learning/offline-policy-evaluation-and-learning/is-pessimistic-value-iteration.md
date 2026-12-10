# Run of pessimistic value iteration

Let $S$ be a set of states, $A$ a finite set of
actions and $H \in \mathbb{N}$ a horizon. For each stage $h = 1, \ldots, H$, let
$\widehat{\mathbb{B}}_h$ send every function $f : S \to \mathbb{R}$ to an estimated Bellman backup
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
of the run is $\mathrm{Pess}(\mathcal{D}) = (\hat\pi_h)_{h=1}^{H}$. The stages are numbered from
$0$: the stage `h : Fin H` is the stage $h + 1$, where the cap $H - (h + 1) + 1$ is `H - h`, and
`Fin.last H` is the stage $H + 1$.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1 (PEVI), which constructs $\widehat{\mathbb{B}}_h \widehat V_{h+1}$ and $\Gamma_h$ from the dataset at each step.
