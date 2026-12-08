# Distinct eigenvalues of EC for distinct biases

This page concerns the spectrum of the crosstalk-modified input matrix $\mathbf E\mathbf C$ of the inspecific Oja model when all off-diagonal input covariances share one common value and the input biases are all different. It asks whether learning still singles out a well-defined principal direction.

**Model.** A linear neuron with weight vector $\mathbf w \in \mathbb R^n$ receives $n$ zero-mean inputs with covariance matrix $\mathbf C$ and learns by Oja's normalized Hebbian rule. Synaptic crosstalk spreads each Hebbian update: a fraction $q$ stays at the intended synapse and $\epsilon$ leaks to each other synapse, through the error matrix

$$\mathbf E = \begin{pmatrix} q & \epsilon & \cdots & \epsilon\\ \epsilon & q & \cdots & \epsilon\\ \vdots & & \ddots & \vdots\\ \epsilon & \epsilon & \cdots & q\end{pmatrix}, \qquad q + (n-1)\epsilon = 1, \quad 0 < \epsilon < \tfrac1n < q < 1.$$

With a learning rate $\gamma > 0$, the inspecific Oja equations are

$$\frac{d\mathbf w}{dt} = \gamma\big[\mathbf E\mathbf C\mathbf w - (\mathbf w^\top\mathbf C\mathbf w)\,\mathbf w\big].$$

Inputs are taken with covariance

$$\mathbf C = \begin{pmatrix} v+\delta_1 & \pm c & \cdots & \pm c\\ \pm c & v+\delta_2 & \cdots & \pm c\\ \vdots & & \ddots & \vdots\\ \pm c & \pm c & \cdots & v+\delta_n\end{pmatrix}, \qquad \delta_1 \ge \delta_2 \ge \dots \ge \delta_n \ge 0,$$

where $v$ is the baseline variance shared by all inputs, the $\delta_j$ are input biases (some inputs more variable than others) and $\pm c$ the background correlations.

**Equilibria.** $\mathbf w$ is an equilibrium iff $\mathbf E\mathbf C\mathbf w = (\mathbf w^\top\mathbf C\mathbf w)\mathbf w$, i.e. $\mathbf w$ is an eigenvector of $\mathbf E\mathbf C$ normalized in the $\mathbf C$-norm $\|\mathbf w\|_{\mathbf C} = \sqrt{\mathbf w^\top\mathbf C\mathbf w}$, with eigenvalue $\lambda_{\mathbf w} = \|\mathbf w\|_{\mathbf C}^2$. Without crosstalk ($q = 1$) these are the principal components of the input, and learning extracts the leading one. Denote by $\xi_1, \dots, \xi_n$ the $n$ eigenvalues of $\mathbf E\mathbf C$, that is, the roots of its characteristic polynomial $\det(\mathbf E\mathbf C - \lambda\mathbf I)$ counted with multiplicity, numbered in decreasing order when they are real.

**Proposition.** When all off-diagonal covariances equal a common value $c$ and the biases are distinct, $\delta_1 > \delta_2 > \dots > \delta_n$, $\mathbf E\mathbf C$ has $n$ real, distinct eigenvalues $\xi_1 > \xi_2 > \dots > \xi_n$, so the learning outcome remains a well-defined (crosstalk-distorted) principal direction.

**Remark.** Mixed signs can break this: for $n = 3$, $v = 1$, $\mathbf C_{12} = c$, $\mathbf C_{13} = \mathbf C_{23} = -c$ (where $\mathbf C_{ij}$ is the entry of $\mathbf C$ in row $i$ and column $j$) with $c \approx 0.112185$, $\delta = (\delta_1, \delta_2, \delta_3) \approx (1.7032, 1.0574, 0.9871)$ and $\epsilon \approx 0.0534396$, $\mathbf E\mathbf C$ has a double eigenvalue near $1.76273$.

## Sources

- Anca Rădulescu, "Input Statistics and Hebbian Cross-Talk Effects", *Neural Computation* 26 (2014), 654–692, <https://doi.org/10.1162/neco_a_00565>. Preprint version: arXiv:1208.2100 (2012), Section 3, Proposition 3.1 (proved in Appendix 2), <https://doi.org/10.48550/arXiv.1208.2100>.
