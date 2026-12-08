# Chaos in a four-variable Boolean Glass network

This page asks whether a Boolean Glass network with only four variables can have aperiodic dynamics, and studies one such network through the return maps of two cycles of orthants on one orthant boundary.

**Setting.** A Glass network is the piecewise-linear system

$$\dot y_i = -y_i + F_i(\tilde y_1,\dots,\tilde y_n), \qquad \tilde y_i = \begin{cases} 0 & y_i < 0 \\ 1 & y_i > 0\end{cases}, \qquad i = 1,\dots,n,$$

the hard-switching limit of sigmoidal gene-regulatory or neural networks with all thresholds at $0$. Here $y_1,\dots,y_n$ are real variables, $\tilde y_i$ records the sign of $y_i$, $\tilde{\mathbf y} = (\tilde y_1,\dots,\tilde y_n)$, and $\mathbf F = (F_1,\dots,F_n)$ gives a real value for each sign pattern. It is **Boolean** if every $F_i(\tilde{\mathbf y}) = \pm 1$. Assume $F_i \neq 0$ (Condition 1) and that $F_i$ does not depend on $\tilde y_i$, i.e. no self-input (Condition 2). In the orthant with sign pattern $\tilde{\mathbf y}$, $\mathbf y(t) = \mathbf f + (\mathbf y(0) - \mathbf f)e^{-t}$ moves straight toward the focal point $\mathbf f = \mathbf F(\tilde{\mathbf y})$. If $\mathbf f$ lies outside the orthant, the trajectory crosses a boundary $y_j = 0$, and the map from the $k$-th boundary crossing $\mathbf y^{(k)}$ to the next is the fractional-linear map

$$M^{(k)}\mathbf y = \frac{B^{(k)}\mathbf y}{1 + \langle\psi^{(k)},\mathbf y\rangle}, \qquad B^{(k)} = I - \frac{\mathbf f^{(k)}\mathbf e_j^{\top}}{f_j^{(k)}}, \qquad \psi^{(k)} = -\frac{\mathbf e_j}{f_j^{(k)}} ,$$

where $\mathbf f^{(k)}$ is the focal point of the orthant entered at the $k$-th crossing, $f_j^{(k)}$ is its $j$-th component, $j$ is the variable that switches at that step, $\mathbf e_j$ is the $j$-th standard basis vector of $\mathbb R^n$, $I$ is the identity matrix, ${}^{\top}$ denotes transposition and $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. Composing along a cycle of orthants in the state-transition diagram (a directed graph on the $n$-cube whose vertices are the sign patterns and whose edges are the boundary crossings), from an orthant boundary $\mathcal O$ back to $\mathcal O$, and dropping the coordinate that is zero on the return boundary gives a **cycle map** $M\mathbf y = A\mathbf y/(1 + \langle\phi,\mathbf y\rangle)$ with $A \in \mathbb{R}^{(n-1)\times(n-1)}$ and $\phi \in \mathbb R^{n-1}$. The **returning cone** of a cycle is the cone of initial points on $\mathcal O$ that follow the cycle and return to $\mathcal O$, on which its cycle map is defined.

Consider the 4-variable Boolean Glass network

$$\begin{aligned}
\dot y_1 &= -y_1 + 2\tilde y_3 - 1, &\dot y_2 &= -y_2 + 2(1 - \tilde y_3 + \tilde y_1\tilde y_3 - \tilde y_1\tilde y_3\tilde y_4) - 1,\\
\dot y_3 &= -y_3 + 2\big((1-\tilde y_1)(1-\tilde y_4) + \tilde y_2\tilde y_4\big) - 1, &\dot y_4 &= -y_4 + 2\big((1-\tilde y_1)(1-\tilde y_3) + \tilde y_1\tilde y_2\big) - 1.
\end{aligned}$$

Writing each orthant by its sign pattern $\tilde y_1\tilde y_2\tilde y_3\tilde y_4$, the two competing cycles start on the boundary $\mathcal O$ between the orthants $1101$ and $0101$. They are $0101\to0111\to1111\to1011\to1001\to1000\to1100\to1101$ and $0101\to0111\to1111\to1011\to1010\to1000\to1100\to1101$, with cycle maps $M_0$ and $M_1$.

**Theorem.** For this 4-variable Boolean Glass network, the returning cones of two competing cycles and their images under the cycle maps form a Smale horseshoe-like structure, which yields an invariant set $\Lambda$ on which the dynamics are aperiodic and sensitively dependent on initial conditions.

That orbits in $\Lambda$ attract nearby trajectories is not proved, and the absence of a stable fixed point or periodic orbit is observed numerically only.

## Proof sketch

With four or more variables, branching orthants let one cycle cone stretch across another, which yields the horseshoe.

## Sources

- Roderick Edwards, "Chaos in a continuous-time Boolean network", in G. S. Ladde, N. G. Medhin and M. Sambandham (eds.), *Proceedings of Dynamic Systems and Applications*, vol. 3, Dynamic Publishers, 2001. Preprint version: arXiv:1905.03407 (2019), Section 4, <https://doi.org/10.48550/arXiv.1905.03407>.
