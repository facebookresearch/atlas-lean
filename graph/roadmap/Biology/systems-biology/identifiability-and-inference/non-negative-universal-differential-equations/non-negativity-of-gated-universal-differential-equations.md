# Non-negativity of gated universal differential equations

**Setting.** A universal differential equation (UDE) augments a mechanistic ordinary differential equation with a trainable universal approximator. The field $f(t,y)$ describes the known dynamics at time $t$ and state $y$, and the learned map $U(y)$ describes unknown processes, possibly using features of $y$. Both maps are taken at fixed parameter values. A plain UDE need not keep quantities such as concentrations non-negative even when the mechanistic equation does. A non-negative UDE gates the learned term using a state-dependent map $N$:

$$\dot x(t)=f(t,x(t))+N(x(t))\odot U(x(t)),$$

where $\odot$ is coordinatewise multiplication.

**Theorem.** Let $J$ be a finite set of coordinates and $I\subseteq\mathbb R$ be order-connected: if $s,u\in I$ and $s\le u$, then $[s,u]\subseteq I$. Take $f:\mathbb R\times\mathbb R^J\to\mathbb R^J$ and $N,U:\mathbb R^J\to\mathbb R^J$. Use the sup norm on $\mathbb R^J$, and write $y\ge0$ for coordinatewise non-negativity. Assume:

- For each closed interval $[s,u]$ with $s,u\in I$ and $s\le u$, there is a single $L\ge0$ such that $f(t,\cdot)$ is $L$-Lipschitz on $\mathbb R^J$ for every $t\in[s,u]$. No continuity in time is assumed.
- For every $t\in I$, $y\ge0$ and $i\in J$, if $y_i=0$, then $f_i(t,y)\ge0$.
- The maps $N$ and $U$ are globally Lipschitz. For each $y\in\mathbb R^J$ and $i\in J$, let $y^{(i,r)}$ be $y$ with its $i$-th coordinate replaced by $r\in\mathbb R$. Then $N_i(y^{(i,r)})\to0$ as $r\to0$ through nonzero values.

Let $x:\mathbb R\to\mathbb R^J$ have the derivative given by the gated equation above at every $t\in I$, with derivatives taken within $I$. If $a\in I$ and $x(a)\ge0$, then $x_i(b)\ge0$ for every $b\in I$ with $b\ge a$ and every $i\in J$. This applies to every learned map $U$ satisfying the hypotheses, and the coordinatewise conclusion is vacuous if $J$ is empty.

## Remarks

The source's claims beyond the statement above.

- Philipps et al. describe the gate as a constraint built into the model rather than a penalty in the fitting objective (Section 3.3) (not read; unverified).

## Sources

- Maren Philipps, Antonia Korner, Jakob Vanhoefer, Dilan Pathirana, Jan Hasenauer, "Non-Negative Universal Differential Equations With Applications in Systems Biology", *IFAC-PapersOnLine* 58(23) (2024), 25–30, Theorem 1 and Section 3.3 (non-negative UDEs), <https://doi.org/10.1016/j.ifacol.2024.10.005> (preprint arXiv:2406.14246).
