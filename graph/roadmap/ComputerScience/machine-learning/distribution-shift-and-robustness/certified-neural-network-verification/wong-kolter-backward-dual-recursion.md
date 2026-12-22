# Wong–Kolter backward dual recursion

Use the layer numbering, weights, hidden pre-activation bounds, and objective vector $c$ of the triangle verification program. For every hidden coordinate with $\ell_{ij}<0<u_{ij}$, choose $\alpha_{ij}\in[0,1]$. For $r\in\mathbb R$, write $[r]_+=\max(r,0)$ and $[r]_- =\max(-r,0)$. Initialize $\nu_L=-c$. In descending order $i=L,L-1,\ldots,1$, compute $\widehat\nu_{i-1}=W_i^\top\nu_i$. Whenever $i-1\ge 1$, form the next vector $\nu_{i-1}$ by applying the following rule at layer $h=i-1$ for each $1\le j\le n_h$:

$$
\nu_{hj}=\begin{cases}
0 & u_{hj}\le 0,\\
\widehat\nu_{hj} & u_{hj}>0\text{ and }\ell_{hj}\ge 0,\\
\dfrac{u_{hj}}{u_{hj}-\ell_{hj}}[\widehat\nu_{hj}]_+-\alpha_{hj}[\widehat\nu_{hj}]_- & \ell_{hj}<0<u_{hj}.
\end{cases}
$$

The fixed choice $\alpha_{hj}=u_{hj}/(u_{hj}-\ell_{hj})$ in the last case makes that update multiplication by $\alpha_{hj}$, so the backward recursion is linear in $c$ for that choice.

## Depends on

- [Triangle relaxation of a ReLU verification objective](relu-triangle-verification-program.md)

## Proof depends on

None.

## Sources

- E. Wong and J. Z. Kolter, Provable defenses against adversarial examples via the convex outer adversarial polytope, ICML 2018, PMLR 80, 5286–5295, proceedings version https://proceedings.mlr.press/v80/wong18a.html, Section 3.2, Theorem 1, equations (7) and (8).
