# Stability of Glass cycle-map fixed points

This page asks when a fixed point of the cycle map of a Glass network, attached to an eigenvalue of the map's matrix, is asymptotically stable, neutrally stable or unstable.

**Setting.** A Glass network is the piecewise-linear system

$$\dot y_i = -y_i + F_i(\tilde y_1,\dots,\tilde y_n), \qquad \tilde y_i = \begin{cases} 0 & y_i < 0 \\ 1 & y_i > 0\end{cases}, \qquad i = 1,\dots,n,$$

the hard-switching limit of sigmoidal gene-regulatory or neural networks with all thresholds at $0$. Here $y_1,\dots,y_n$ are real variables, $\tilde y_i$ records the sign of $y_i$, $\tilde{\mathbf y} = (\tilde y_1,\dots,\tilde y_n)$, and $\mathbf F = (F_1,\dots,F_n)$ gives a real value for each sign pattern. Assume $F_i \neq 0$ (Condition 1) and that $F_i$ does not depend on $\tilde y_i$, i.e. no self-input (Condition 2). In the orthant with sign pattern $\tilde{\mathbf y}$, $\mathbf y(t) = \mathbf f + (\mathbf y(0) - \mathbf f)e^{-t}$ moves straight toward the focal point $\mathbf f = \mathbf F(\tilde{\mathbf y})$. If $\mathbf f$ lies outside the orthant, the trajectory crosses a boundary $y_j = 0$, and the map from the $k$-th boundary crossing $\mathbf y^{(k)}$ to the next is the fractional-linear map

$$M^{(k)}\mathbf y = \frac{B^{(k)}\mathbf y}{1 + \langle\psi^{(k)},\mathbf y\rangle}, \qquad B^{(k)} = I - \frac{\mathbf f^{(k)}\mathbf e_j^{\top}}{f_j^{(k)}}, \qquad \psi^{(k)} = -\frac{\mathbf e_j}{f_j^{(k)}} ,$$

where $\mathbf f^{(k)}$ is the focal point of the orthant entered at the $k$-th crossing, $f_j^{(k)}$ is its $j$-th component, $j$ is the variable that switches at that step, $\mathbf e_j$ is the $j$-th standard basis vector of $\mathbb R^n$, $I$ is the identity matrix, ${}^{\top}$ denotes transposition and $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. Composing along a cycle of orthants in the state-transition diagram (a directed graph on the $n$-cube whose vertices are the sign patterns and whose edges are the boundary crossings), from an orthant boundary $\mathcal O$ back to $\mathcal O$, and dropping the coordinate that is zero on the return boundary gives a **cycle map** $M\mathbf y = A\mathbf y/(1 + \langle\phi,\mathbf y\rangle)$ with $A \in \mathbb{R}^{(n-1)\times(n-1)}$ and $\phi \in \mathbb R^{n-1}$.

Let $C \subseteq \mathcal O$ be the cone of initial points on $\mathcal O$ that follow the cycle and return to $\mathcal O$. Let $\lambda_1,\lambda_2,\dots$ be the eigenvalues of $A$, and $|\cdot|$ the modulus. For a real eigenvalue $\lambda_i$ with a real eigenvector $\mathbf v_i \in C$, the fixed point attached to $\lambda_i$ is the nonzero fixed point $\mathbf y^*_i$ of $M$ on the span of $\mathbf v_i$. Stability is that of $\mathbf y^*_i$ as a fixed point of the map $M$.

**Proposition.** The fixed point attached to eigenvalue $\lambda_i$ is asymptotically stable if $\lambda_i > |\lambda_j|$ for all $j \neq i$, neutrally stable if $\lambda_i \ge |\lambda_j|$ with equality for some $j$, and unstable otherwise.

## Proof sketch

Projectively, a fractional-linear map acts on rays as the linear map $A$, and stability on the projective space is decided by the dominance of $\lambda_i$, as in the power method.

## Sources

- Roderick Edwards, "Chaos in a continuous-time Boolean network", in G. S. Ladde, N. G. Medhin and M. Sambandham (eds.), *Proceedings of Dynamic Systems and Applications*, vol. 3, Dynamic Publishers, 2001. Preprint version: arXiv:1905.03407 (2019), Proposition 5, <https://doi.org/10.48550/arXiv.1905.03407>.
