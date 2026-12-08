# Returning cone of a Glass network cycle

This page answers which initial points on an orthant boundary of a Glass network give trajectories that follow a given cycle of orthants and come back to that boundary.

**Setting.** A Glass network is the piecewise-linear system

$$\dot y_i = -y_i + F_i(\tilde y_1,\dots,\tilde y_n), \qquad \tilde y_i = \begin{cases} 0 & y_i < 0 \\ 1 & y_i > 0\end{cases}, \qquad i = 1,\dots,n,$$

the hard-switching limit of sigmoidal gene-regulatory or neural networks with all thresholds at $0$. Here $y_1,\dots,y_n$ are real variables, $\tilde y_i$ records the sign of $y_i$, $\tilde{\mathbf y} = (\tilde y_1,\dots,\tilde y_n)$, and $\mathbf F = (F_1,\dots,F_n)$ gives a real value for each sign pattern. Assume $F_i \neq 0$ (Condition 1) and that $F_i$ does not depend on $\tilde y_i$, i.e. no self-input (Condition 2). In the orthant with sign pattern $\tilde{\mathbf y}$, $\mathbf y(t) = \mathbf f + (\mathbf y(0) - \mathbf f)e^{-t}$ moves straight toward the focal point $\mathbf f = \mathbf F(\tilde{\mathbf y})$. If $\mathbf f$ lies outside the orthant, the trajectory crosses a boundary $y_j = 0$, and the map from the $k$-th boundary crossing $\mathbf y^{(k)}$ to the next is the fractional-linear map

$$M^{(k)}\mathbf y = \frac{B^{(k)}\mathbf y}{1 + \langle\psi^{(k)},\mathbf y\rangle}, \qquad B^{(k)} = I - \frac{\mathbf f^{(k)}\mathbf e_j^{\top}}{f_j^{(k)}}, \qquad \psi^{(k)} = -\frac{\mathbf e_j}{f_j^{(k)}} ,$$

where $\mathbf f^{(k)}$ is the focal point of the orthant entered at the $k$-th crossing, $f_j^{(k)}$ is its $j$-th component, $j$ is the variable that switches at that step, $\mathbf e_j$ is the $j$-th standard basis vector of $\mathbb R^n$, $I$ is the identity matrix, ${}^{\top}$ denotes transposition and $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. A cycle of orthants is a directed cycle in the state-transition diagram, a directed graph on the $n$-cube whose vertices are the sign patterns and whose edges are the boundary crossings. The first crossing, numbered $0$, leaves the initial orthant boundary $\mathcal O$.

An orthant on the cycle may be branching: trajectories can leave it through more than one boundary, depending on which variable reaches zero first. An alternative exit variable $y_i^{(k)}$ is a variable $y_i$, other than the one the cycle switches next, through which trajectories could leave the orthant entered at the $k$-th crossing. Here $f_i^{(k)}$ is the $i$-th component of $\mathbf f^{(k)}$, $\mathbf e_i$ is the $i$-th standard basis vector, $R_{i,\cdot}$ is the row of $R$ for $y_i^{(k)}$, and $R\mathbf y \ge 0$ holds componentwise.

**Proposition.** Fix a cycle of orthants and an initial orthant boundary $\mathcal O$ on it. The cone of initial points on the boundary $\mathcal{O}$ that follow the cycle and return to $\mathcal{O}$ is $C = \{\mathbf y \in \mathcal{O} : R\mathbf y \ge 0\}$, with one row of $R$ for each alternative exit variable $y_i^{(k)}$ along the cycle: $R_{i,\cdot} = -\mathbf e_i^{\top}B^{(k)}B^{(k-1)}\cdots B^{(0)}/f_i^{(k)}$.

## Sources

- Roderick Edwards, "Chaos in a continuous-time Boolean network", in G. S. Ladde, N. G. Medhin and M. Sambandham (eds.), *Proceedings of Dynamic Systems and Applications*, vol. 3, Dynamic Publishers, 2001. Preprint version: arXiv:1905.03407 (2019), Proposition 3, <https://doi.org/10.48550/arXiv.1905.03407>.
