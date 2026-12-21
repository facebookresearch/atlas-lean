# Triangle relaxation of a ReLU verification objective

Let $L\ge 2$ and let $n_0,\ldots,n_L$ be positive integers. For $1\le i\le L$, take $W_i\in\mathbb R^{n_i\times n_{i-1}}$ and $b_i\in\mathbb R^{n_i}$. The network on input $a_0=x$ has pre-activations $z_i=W_i a_{i-1}+b_i$, hidden activations $a_{ij}=\max(0,z_{ij})$ for $1\le i<L$ and $1\le j\le n_i$, and output $f(x)=z_L$. Let $K\subseteq\mathbb R^{n_0}$ be nonempty, compact, and convex, and fix $c\in\mathbb R^{n_L}$. For each hidden coordinate $(i,j)$, let $\ell_{ij}\le u_{ij}$ be finite real bounds on $z_{ij}$ for every exact network evaluation on $K$.

The triangle relaxation minimizes $c^\top z_L$ over the real layer vectors $a_0,\ldots,a_{L-1}$ and $z_1,\ldots,z_L$ of the indicated dimensions, keeping $a_0\in K$, all affine equations, and all hidden pre-activation bounds. For each hidden coordinate, write $(t,s)=(z_{ij},a_{ij})$ and $(\ell,u)=(\ell_{ij},u_{ij})$. Impose $s=0$ if $u\le 0$, and $s=t$ if $u>0$ and $\ell\ge 0$. If $\ell<0<u$, impose

$$
s\ge 0,\qquad s\ge t,\qquad s\le \frac{u}{u-\ell}(t-\ell).
$$

Write $v_\triangle$ for the minimum of this program. If $K$ is given by finitely many linear inequalities, as for a closed box, this is a linear program.

## Depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Proof depends on

None.

## Sources

- H. Salman, G. Yang, H. Zhang, C.-J. Hsieh, and P. Zhang, A convex relaxation barrier to tight robustness verification of neural networks, NeurIPS 2019, proceedings version https://proceedings.neurips.cc/paper_files/paper/2019/file/246a3c5544feb054f3ea718f61adfa16-Paper.pdf, Section 3, problem (C) and equations (3), (4), and (6).
