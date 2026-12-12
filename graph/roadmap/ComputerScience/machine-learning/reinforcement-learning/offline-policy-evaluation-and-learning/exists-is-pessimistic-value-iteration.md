# Point masses on maximizing actions give a run of pessimistic value iteration

Let $S$ be a
set of states, $A$ a finite nonempty set of actions and $H \in \mathbb{N}$, and for each stage
$h = 1, \ldots, H$ let $\widehat{\mathbb{B}}_h$ and $\Gamma_h$ send every function
$f : S \to \mathbb{R}$ to an estimated backup and a penalty $S \times A \to \mathbb{R}$, as in a
run of pessimistic value iteration (`IsPessimisticValueIteration`). Then there are estimates
$\widehat V_h$, functions $\widehat Q_h$ and actions $g_h(x) \in A$ maximizing
$\widehat Q_h(x, \cdot)$, so that $\widehat Q_h(x, b) \le \widehat Q_h(x, g_h(x))$ for every stage
$h$, state $x$ and action $b$, such that $\widehat V$, $\widehat Q$ and the policies whose
$\hat\pi_h(\cdot \mid x)$ is the point mass at $g_h(x)$ form a run of pessimistic value iteration.
So the maximization in the algorithm has a solution at every stage and state, a point mass on an
action maximizing $\widehat Q_h(x, \cdot)$, and the algorithm is defined.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1, which writes the maximization without discussing whether it has a solution; no source read here states this result.
