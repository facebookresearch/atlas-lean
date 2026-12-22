# The triangle relaxation is tightest among independent convex neuron relaxations

Fix a triangle verification program, including its input set, affine equations, hidden pre-activation bounds, and minimization objective. For each hidden coordinate $1\le i<L$, $1\le j\le n_i$, let $C_{ij}\subseteq\mathbb R^2$ be any convex set containing the graph $G_{ij}=\{(t,\max(0,t)):\ell_{ij}\le t\le u_{ij}\}$. Form another relaxation by imposing $(z_{ij},a_{ij})\in C_{ij}$ in place of the triangle program's activation constraint at each hidden coordinate, without changing any other constraint. Each $C_{ij}$ contains the convex hull of $G_{ij}$, so every feasible point of the triangle program is feasible in the new relaxation. If $v_C$ is the infimum of its objective, taken as $-\infty$ when it is unbounded below, then $v_C\le v_\triangle$.

## Depends on

- [Triangle relaxation of a ReLU verification objective](relu-triangle-verification-program.md)

## Proof depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Sources

- H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier to tight robustness verification of neural networks, NeurIPS 2019, proceedings version https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf, Section 3, problem (C), equations (4) and (6), and the discussion of optimal layer-wise convex relaxation.
