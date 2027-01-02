# Equilibria of the inspecific Oja model and their dependence on input bias

**Model.** A linear neuron with weight vector $\mathbf w \in \mathbb R^n$ receives zero-mean inputs with covariance matrix $\mathbf C$ and learns by Oja's normalized Hebbian rule. Synaptic crosstalk spreads each Hebbian update: a fraction $q$ stays at the intended synapse and $\epsilon$ leaks to each other synapse, through the error matrix

$$\mathbf E = \begin{pmatrix} q & \epsilon & \cdots & \epsilon\\ \epsilon & q & \cdots & \epsilon\\ \vdots & & \ddots & \vdots\\ \epsilon & \epsilon & \cdots & q\end{pmatrix}, \qquad q + (n-1)\epsilon = 1, \quad 0 < \epsilon < \tfrac1n < q < 1.$$

The inspecific Oja equations are

$$\frac{d\mathbf w}{dt} = \gamma\big[\mathbf E\mathbf C\mathbf w - (\mathbf w^\top\mathbf C\mathbf w)\,\mathbf w\big].$$

Inputs are taken with covariance

$$\mathbf C = \begin{pmatrix} v+\delta_1 & \pm c & \cdots & \pm c\\ \pm c & v+\delta_2 & \cdots & \pm c\\ \vdots & & \ddots & \vdots\\ \pm c & \pm c & \cdots & v+\delta_n\end{pmatrix}, \qquad \delta_1 \ge \delta_2 \ge \dots \ge \delta_n \ge 0,$$

where the $\delta_j$ are input biases (some inputs more variable than others) and $\pm c$ the background correlations; for $2 \le k \le n$ the input has *bias loss of order $k$* if exactly the $k$ leading biases coincide, $\delta_1 = \dots = \delta_k > \delta_{k+1}$ (or $\delta_1 = \dots = \delta_n$ when $k = n$).

**Equilibria and reduction without crosstalk (derived here).** At $\gamma = 0$ every weight is stationary. For $\gamma \ne 0$, $\mathbf w$ is an equilibrium iff $\mathbf E\mathbf C\mathbf w = (\mathbf w^\top\mathbf C\mathbf w)\mathbf w$. These equilibria are the origin and the eigenvectors of $\mathbf E\mathbf C$ normalized by $\lambda_{\mathbf w} = \|\mathbf w\|_{\mathbf C}^2$, where $\|\mathbf w\|_{\mathbf C} = \sqrt{\mathbf w^\top\mathbf C\mathbf w}$. Without crosstalk ($q = 1$, $\epsilon = 0$), $\mathbf E\mathbf C = \mathbf C$ and the field per unit learning rate is the ordinary Oja field.

**[Convergence of the averaged Oja rule](../../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md) (Oja, 1982).** For $q = 1$, if $\mathbf C$ has a simple positive largest eigenvalue with unit eigenvector $\mathbf u$, a unit-rate solution on $[0,\infty)$ converges to $\mathbf u$ or $-\mathbf u$ according as its initial projection on $\mathbf u$ is positive or negative.

**Propositions.**
1. Rădulescu states that, for $c < 0$, if all off-diagonal covariances equal $c$ and $\delta_1 > \delta_2 > \dots > \delta_n$, then $\mathbf E\mathbf C$ has $n$ real, distinct eigenvalues $\xi_1 > \xi_2 > \dots > \xi_n$ (Proposition 3.1) (not read; unverified). The same conclusion for a common value $c \ge 0$ is derived here. **Mixed-sign example (derived here).** Distinctness can fail: for $n = 3$, $v = 1$, $\mathbf C_{12} = c$, $\mathbf C_{13} = \mathbf C_{23} = -c$ with $c \approx 0.112185$, $\delta \approx (1.7032, 1.0574, 0.9871)$ and $\epsilon \approx 0.0534396$, $\mathbf E\mathbf C$ has a double eigenvalue near $1.76273$.
2. For common off-diagonal covariance $c < 0$ and distinct biases, Rădulescu gives the following critical values, column entries and determinant (Appendix 2, (10)–(11)) (not read; unverified). The critical error levels

$$\epsilon_j^* = \frac{-c}{v + \delta_j - c}, \qquad 0 < \epsilon_1^* < \epsilon_2^* < \dots < \epsilon_n^*,$$

are where the auxiliary functions $f_j(\epsilon) = \epsilon(v + \delta_j - c) + c$ change sign ($f_j > 0$ iff $\epsilon > \epsilon_j^*$); in $\mathbf E\mathbf C - \lambda\mathbf I$ every off-diagonal entry of column $j$ equals $f_j$ and the $j$-th diagonal entry is $q(v + \delta_j - c) + c - \lambda$. Put $\lambda_j = (q-\epsilon)(v + \delta_j - c)$, so that $\lambda_1 > \dots > \lambda_n$ and $\det(\mathbf E\mathbf C - \lambda_j\mathbf I) = f_j(q-\epsilon)^{n-1}\prod_{i\ne j}(\delta_i - \delta_j)$. Rădulescu states that $v > (n-1)|c|$ puts all thresholds below $1/n$ and gives the following interlacing cases (Appendix 2, (11) and cases (I)–(III)) (not read; unverified).

**Weaker condition (derived here).** It suffices that $v + \delta_n > (n-1)|c|$ for $\epsilon_n^* < 1/n$ and the same interlacing to hold:

$$\begin{aligned}
&0 \le \epsilon < \epsilon_1^*: && \xi_n < \lambda_n < \xi_{n-1} < \lambda_{n-1} < \dots < \lambda_2 < \xi_1 < \lambda_1,\\
&\epsilon_p^* < \epsilon < \epsilon_{p+1}^*\ (1 \le p \le n-1): && \xi_n < \lambda_n < \dots < \xi_{p+1} < \lambda_{p+1} < \lambda_p < \xi_p < \dots < \lambda_1 < \xi_1,\\
&\epsilon_n^* < \epsilon < 1/n: && \lambda_n < \xi_n < \lambda_{n-1} < \xi_{n-1} < \dots < \lambda_1 < \xi_1.
\end{aligned}$$

**Individual crossings (derived here).** Even without the sufficient condition, as $\epsilon$ increases from $0$ to $1/n$ it crosses the thresholds below $1/n$ in order. For each such $\epsilon_j^*$, the root $\xi_j$ lies below $\lambda_j$ before the crossing, equals it at the crossing and lies above it afterwards. In particular, at $\epsilon_1^*$ the leading root passes through the largest diagonal value. The source's display of this covariance matrix prints the off-diagonal entries as $-c$, but its Appendix 2 writes $\mathbf C = c\mathbf M + (v-c)\mathbf I + \sum_j\delta_j\mathbf A_j$ ($\mathbf M$ the all-ones matrix, $\mathbf A_j$ the $j$-th diagonal unit matrix) and its numerical example takes $c = -0.2$, so the off-diagonal entries are $c < 0$, as used here.
3. Rădulescu states that when all off-diagonal covariances equal a common value $c < 0$, $\epsilon < \epsilon_1^* = -c/(v + \delta_1 - c)$ and $2 \le k \le n$, a bias loss of order $k$ ($\delta_1 = \dots = \delta_k > \delta_{k+1}$, or $k = n$) makes $(q-\epsilon)(v + \delta_1 - c)$ the leading eigenvalue of $\mathbf E\mathbf C$, with multiplicity $k-1$ (Proposition 3.2 and the theorem closing Appendix 2) (not read; unverified). **Eigenspace dimensions (derived here).** For $k = 2$ the leading eigenspace is a line; for $3 \le k \le n$ its dimension is at least $2$. **Zero-bias example (derived here).** The strict inequality $\delta_k > \delta_{k+1}$ matters: for $n = 3$, $c = -0.2$, $v = 1$, $\delta = (0, 0, 0)$ and $\epsilon = 0.05$, the leading eigenvalue $1.02$ is double, as for a bias loss of order $3$.

## Remarks

The source's claims beyond the statement above. Rădulescu claims that under the hypotheses of Proposition 1 above with $c < 0$, learning selects a well-defined principal direction distorted by crosstalk, and that under the hypotheses of Proposition 3 above, the learned direction is unique for $k = 2$ but not for $3 \le k \le n$ (Proposition 3.2 and Appendix 2) (not read; unverified).

## Sources

- Anca Rădulescu, "Input Statistics and Hebbian Cross-Talk Effects", *Neural Computation* 26 (2014), 654–692, <https://doi.org/10.1162/neco_a_00565>. Preprint version: arXiv:1208.2100 (2012), inspecific Oja model and error matrix, covariance family, and the propositions on eigenvalues of $\mathbf E\mathbf C$ under bias and bias loss (not read; unverified), <https://doi.org/10.48550/arXiv.1208.2100>.
