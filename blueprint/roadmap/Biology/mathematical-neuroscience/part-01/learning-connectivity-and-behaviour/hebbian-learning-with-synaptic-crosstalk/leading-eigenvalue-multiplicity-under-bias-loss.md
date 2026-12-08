# Leading eigenvalue multiplicity under bias loss

This page concerns the leading eigenvalue of the crosstalk-modified input matrix $\mathbf E\mathbf C$ of the inspecific Oja model, for negative uniform background correlations and small crosstalk error, when several of the largest input biases coincide. It asks whether the learned direction stays unique.

**Model.** A linear neuron with weight vector $\mathbf w \in \mathbb R^n$ receives $n$ zero-mean inputs with covariance matrix $\mathbf C$ and learns by Oja's normalized Hebbian rule. Synaptic crosstalk spreads each Hebbian update: a fraction $q$ stays at the intended synapse and $\epsilon$ leaks to each other synapse, through the error matrix

$$\mathbf E = \begin{pmatrix} q & \epsilon & \cdots & \epsilon\\ \epsilon & q & \cdots & \epsilon\\ \vdots & & \ddots & \vdots\\ \epsilon & \epsilon & \cdots & q\end{pmatrix}, \qquad q + (n-1)\epsilon = 1, \quad 0 < \epsilon < \tfrac1n < q < 1.$$

With a learning rate $\gamma > 0$, the inspecific Oja equations are

$$\frac{d\mathbf w}{dt} = \gamma\big[\mathbf E\mathbf C\mathbf w - (\mathbf w^\top\mathbf C\mathbf w)\,\mathbf w\big].$$

Inputs are taken with covariance

$$\mathbf C = \begin{pmatrix} v+\delta_1 & c & \cdots & c\\ c & v+\delta_2 & \cdots & c\\ \vdots & & \ddots & \vdots\\ c & c & \cdots & v+\delta_n\end{pmatrix}, \qquad c < 0, \quad \delta_1 \ge \delta_2 \ge \dots \ge \delta_n \ge 0,$$

where $v$ is the baseline variance shared by all inputs, the $\delta_j$ are input biases (some inputs more variable than others) and $c$ the common background correlation. For $2 \le k \le n$ the input has *bias loss of order $k$* if exactly the $k$ leading biases coincide, $\delta_1 = \dots = \delta_k > \delta_{k+1}$ (or $\delta_1 = \dots = \delta_n$ when $k = n$).

**Equilibria.** $\mathbf w$ is an equilibrium iff $\mathbf E\mathbf C\mathbf w = (\mathbf w^\top\mathbf C\mathbf w)\mathbf w$, i.e. $\mathbf w$ is an eigenvector of $\mathbf E\mathbf C$ normalized in the $\mathbf C$-norm $\|\mathbf w\|_{\mathbf C} = \sqrt{\mathbf w^\top\mathbf C\mathbf w}$, with eigenvalue $\lambda_{\mathbf w} = \|\mathbf w\|_{\mathbf C}^2$. Without crosstalk ($q = 1$) these are the principal components of the input, and learning extracts the leading one. The multiplicity of an eigenvalue of $\mathbf E\mathbf C$ is its multiplicity as a root of $\det(\mathbf E\mathbf C - \lambda\mathbf I)$.

**Proposition.** When all off-diagonal covariances equal a common value $c < 0$, $\epsilon < \epsilon_1^* = -c/(v + \delta_1 - c)$ and $2 \le k \le n$, a bias loss of order $k$ ($\delta_1 = \dots = \delta_k > \delta_{k+1}$, or $k = n$) makes $(q-\epsilon)(v + \delta_1 - c)$ the leading eigenvalue of $\mathbf E\mathbf C$, with multiplicity $k-1$. For $k = 2$ this eigenvalue is simple, so the learned direction stays unique; for $3 \le k \le n$ its multiplicity is at least $2$, so the learned direction is no longer unique.

**Remark.** The strict inequality $\delta_k > \delta_{k+1}$ matters: for $n = 3$, $c = -0.2$, $v = 1$, $\delta = (\delta_1, \delta_2, \delta_3) = (0, 0, 0)$ and $\epsilon = 0.05$, the leading eigenvalue $1.02$ is double, as for a bias loss of order $3$.

## Sources

- Anca Rădulescu, "Input Statistics and Hebbian Cross-Talk Effects", *Neural Computation* 26 (2014), 654–692, <https://doi.org/10.1162/neco_a_00565>. Preprint version: arXiv:1208.2100 (2012), Section 3 and Appendix 2, Proposition 3.2, and the theorem closing Appendix 2, <https://doi.org/10.48550/arXiv.1208.2100>.
