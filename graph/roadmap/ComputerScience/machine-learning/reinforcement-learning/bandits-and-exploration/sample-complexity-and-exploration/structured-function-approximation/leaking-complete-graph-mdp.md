# Leaking complete graph MDP

Let $d,m,H$ be positive integers, put $\gamma=1/6$, and write $[m]=\{1,\ldots,m\}$. Take Euclidean unit vectors $v_1,\ldots,v_m\in\mathbb R^d$ such that $|\langle v_i,v_j\rangle|\le\gamma$ for distinct $i,j\in[m]$. Here and below, $\langle\cdot,\cdot\rangle$ is the Euclidean inner product in the indicated dimension. Define $p_{ij}=\langle v_i,v_j\rangle+2\gamma$ for $i\ne j$, so $p_{ij}\in[\gamma,3\gamma]$.

For each hidden action $a^\star\in[m]$, define $M_{a^\star}$ to have $H$ stages, action set $[m]$, and distinct states $s_1,\ldots,s_m,f$. Each episode starts uniformly among $s_1,\ldots,s_m$. The transition rule is the same at all stages: from $s_i$, action $j$ leads to $f$ with certainty if $j\in\{i,a^\star\}$; otherwise it leads to $s_j$ with probability $p_{ij}$ and to $f$ with probability $1-p_{ij}$. Every action at $f$ leaves the process at $f$. Actions and rewards are still defined at $f$ through stage $H$.

The feature map $\phi$ takes values in $\mathbb R^{d+1}$ and does not depend on $a^\star$. With $0_d$ the zero vector in $\mathbb R^d$, set $\phi(s_i,j)=(0,p_{ij}v_j)$ for $j\ne i$ and $\phi(s_i,i)=(3\gamma/4,0_d)$ for each $i\in[m]$. Set $\phi(f,1)=(0,0_d)$ and $\phi(f,j)=(-1,0_d)$ for $j\in[m]\setminus\{1\}$.

For $1\le h<H$, the deterministic reward at $s_i$ for action $j$ is

$$
r_h(s_i,j)=\begin{cases}
3\gamma/4 & j=i,\\
p_{ij} & j=a^\star,\ j\ne i,\\
-2\gamma p_{ij} & j\notin\{i,a^\star\}.
\end{cases}
$$

At those stages the reward at $f$ is $0$ for action $1$ and $-1$ otherwise. At stage $H$ set $r_H(s,j)=\langle\phi(s,j),(1,v_{a^\star})\rangle$ for every state $s$ and action $j\in[m]$. Write $Q_h^\star(s,j)$ for the maximum expected sum of rewards from stage $h$ through stage $H$ when starting at $s$ at stage $h$, taking $j$ there, and choosing the subsequent actions optimally.

The source chooses $m=\lfloor\exp(\gamma^2d/8)\rfloor$ for its lower bound. The definition itself only requires the stated conditions on the vectors.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- Yuanhao Wang, Ruosong Wang, and Sham M. Kakade, "An Exponential Lower Bound for Linearly-Realizable MDPs with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2103.12690v2, Section 3.1, pp. 3–4 (action-value convention), and Section 4.1, pp. 5–6 (construction and choice of m following Lemma 1).
