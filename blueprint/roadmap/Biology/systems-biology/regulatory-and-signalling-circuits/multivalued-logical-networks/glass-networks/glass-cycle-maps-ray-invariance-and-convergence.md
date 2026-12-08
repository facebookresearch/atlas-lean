# Glass cycle maps: ray invariance and convergence

This page concerns how the cycle map of a Glass network acts on rays through the origin of an orthant boundary, and how network trajectories that start on one such ray behave over time.

**Setting.** A Glass network is the piecewise-linear system

$$\dot y_i = -y_i + F_i(\tilde y_1,\dots,\tilde y_n), \qquad \tilde y_i = \begin{cases} 0 & y_i < 0 \\ 1 & y_i > 0\end{cases}, \qquad i = 1,\dots,n,$$

the hard-switching limit of sigmoidal gene-regulatory or neural networks with all thresholds at $0$. Here $y_1,\dots,y_n$ are real variables, $\tilde y_i$ records the sign of $y_i$, $\tilde{\mathbf y} = (\tilde y_1,\dots,\tilde y_n)$, and $\mathbf F = (F_1,\dots,F_n)$ gives a real value for each sign pattern. Assume $F_i \neq 0$ (Condition 1) and that $F_i$ does not depend on $\tilde y_i$, i.e. no self-input (Condition 2). In the orthant with sign pattern $\tilde{\mathbf y}$, $\mathbf y(t) = \mathbf f + (\mathbf y(0) - \mathbf f)e^{-t}$ moves straight toward the focal point $\mathbf f = \mathbf F(\tilde{\mathbf y})$. If $\mathbf f$ lies outside the orthant, the trajectory crosses a boundary $y_j = 0$, and the map from the $k$-th boundary crossing $\mathbf y^{(k)}$ to the next is the fractional-linear map

$$M^{(k)}\mathbf y = \frac{B^{(k)}\mathbf y}{1 + \langle\psi^{(k)},\mathbf y\rangle}, \qquad B^{(k)} = I - \frac{\mathbf f^{(k)}\mathbf e_j^{\top}}{f_j^{(k)}}, \qquad \psi^{(k)} = -\frac{\mathbf e_j}{f_j^{(k)}} ,$$

where $\mathbf f^{(k)}$ is the focal point of the orthant entered at the $k$-th crossing, $f_j^{(k)}$ is its $j$-th component, $j$ is the variable that switches at that step, $\mathbf e_j$ is the $j$-th standard basis vector of $\mathbb R^n$, $I$ is the identity matrix, ${}^{\top}$ denotes transposition and $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. Composing along a cycle of orthants in the state-transition diagram (a directed graph on the $n$-cube whose vertices are the sign patterns and whose edges are the boundary crossings), from an orthant boundary $\mathcal O$ back to $\mathcal O$, and dropping the coordinate that is zero on the return boundary gives a **cycle map** $M\mathbf y = A\mathbf y/(1 + \langle\phi,\mathbf y\rangle)$ with $A \in \mathbb{R}^{(n-1)\times(n-1)}$ and $\phi \in \mathbb R^{n-1}$.

A ray through the origin is a set $\{c\mathbf v : c > 0\}$ with $\mathbf v \neq 0$.

**Proposition.** $M$ maps rays through the origin to rays: trajectories starting at different points of a ray through the origin remain on a common ray under iteration of $M$. Under Condition 2, trajectories starting on a common ray converge together as $t \to \infty$.

## Proof sketch

Projectively, a fractional-linear map acts on rays as the linear map $A$.

## Sources

- Roderick Edwards, "Chaos in a continuous-time Boolean network", in G. S. Ladde, N. G. Medhin and M. Sambandham (eds.), *Proceedings of Dynamic Systems and Applications*, vol. 3, Dynamic Publishers, 2001. Preprint version: arXiv:1905.03407 (2019), Proposition 1, <https://doi.org/10.48550/arXiv.1905.03407>.
