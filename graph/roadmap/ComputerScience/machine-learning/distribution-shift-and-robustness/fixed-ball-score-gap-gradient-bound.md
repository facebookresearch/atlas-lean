# A fixed-ball gradient bound for a competing score

Let $d\ge 1$ and $K\ge 2$ be integers. Let $1<p\le\infty$ and let $q\in[1,\infty)$ satisfy $1/p+1/q=1$, with $1/\infty=0$. For $1\le r<\infty$ and $v\in\mathbb R^d$, write $\|v\|_r=(\sum_{i=1}^d |v_i|^r)^{1/r}$, and write $\|v\|_\infty=\max_{1\le i\le d}|v_i|$. Let $f_1,\ldots,f_K:\mathbb R^d\to\mathbb R$ be continuously differentiable scores, and fix $x\in\mathbb R^d$ and $R>0$. Suppose $c\in\{1,\ldots,K\}$ uniquely maximizes the scores at $x$. Set $B=\{u\in\mathbb R^d:\|u-x\|_p\le R\}$. For any $j\in\{1,\ldots,K\}\setminus\{c\}$ and any $z\in B$ such that $f_j(z)\ge f_c(z)$, one has

$$
f_c(x)-f_j(x)\le\|z-x\|_p\max_{u\in B}\|\nabla f_c(u)-\nabla f_j(u)\|_q.
$$

The maximum exists because the gradient difference is continuous and $B$ is nonempty and compact.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Hein and M. Andriushchenko, “Formal guarantees on the robustness of a classifier against adversarial manipulation,” NeurIPS (2017), arXiv:1705.08475v2, Section 2.1, proof of Theorem 2.1, p. 3.
