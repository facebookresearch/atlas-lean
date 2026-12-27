# Online Newton Step for exp-concave losses

Let $K \subseteq \mathbb{R}^n$ be nonempty, bounded and convex, with diameter at most $D$. The dimension $n$ may be zero. Fix real numbers $\alpha,G,D>0$ and set

$$
\gamma = \frac12\min\left\{\frac{1}{GD},\alpha\right\},
\qquad \varepsilon = \frac{1}{\gamma^2 D^2}.
$$

For each $t=0,1,\ldots$, let $f_t:\mathbb{R}^n\to\mathbb{R}$ be $\alpha$-exp-concave on $K$, meaning that $z\mapsto e^{-\alpha f_t(z)}$ is concave on $K$. Let $x_t\in K$ and $g_t\in\mathbb{R}^n$ satisfy $\|g_t\|_2\le G$ and

$$
f_t(x_t)+\langle g_t,z-x_t\rangle\le f_t(z)\qquad(z\in K).
$$

Suppose the plays and directions form an Online Newton Step run ([Is ONSRun](is-onsrun.md)). Starting with $A_0=\varepsilon I_n$, where $I_n$ is the identity matrix, the update for every $t\ge 0$ is

$$
A_{t+1}=A_t+g_tg_t^{\mathsf T},\qquad
y_{t+1}=x_t-\gamma^{-1}A_{t+1}^{-1}g_t,
$$

$$
x_{t+1}\in\operatorname*{arg\,min}_{z\in K}
(z-y_{t+1})^{\mathsf T}A_{t+1}(z-y_{t+1}).
$$

For every comparator $u\in K$ and every integer $T\ge 4$, the regret satisfies

$$
\sum_{t=0}^{T-1}\bigl(f_t(x_t)-f_t(u)\bigr)
\le 2\left(\frac{1}{\alpha}+GD\right)n\log T,
$$

where $\log$ is the natural logarithm.

## Remarks

The source's claims beyond the statement above. Hazan's Theorem 4.5 gives the same bound for Algorithm 12, starting at any $x_1\in K$ and using $g_t=\nabla f_t(x_t)$ in rounds $1$ through $T$ (§4.4, pp. 62 to 63). There $K$ is also closed and $G$ bounds the norm of the chosen (sub)gradients throughout $K$ (§2.1, pp. 17 to 18). Regret compares with the best fixed decision in hindsight and takes the supremum over sequences from a bounded family of convex losses (§1.1, pp. 2 to 3, equation (1.1)). The statement above assumes a run and bounds the directions only at the plays.

## Related topics

- [Online convex optimization protocol and projected online gradient descent](online-convex-optimization-and-projected-ogd.md)
- [Zinkevich's regret bound for projected online gradient descent](zinkevich-ogd-regret-bound.md)

## Sources

- Elad Hazan, [*Introduction to Online Convex Optimization*, second edition, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §1.1, equation (1.1) (regret); §2.1, pp. 17 to 18 (diameter and subgradients); §4.2, Definition 4.1 (exp-concavity); §4.4, Algorithm 12 and Theorem 4.5, pp. 62 to 63 (update, parameters and bound).
