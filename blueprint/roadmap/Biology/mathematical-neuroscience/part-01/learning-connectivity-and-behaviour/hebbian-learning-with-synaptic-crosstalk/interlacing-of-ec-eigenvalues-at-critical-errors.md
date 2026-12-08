# Interlacing of EC eigenvalues at critical errors

This page concerns where the eigenvalues of the crosstalk-modified input matrix $\mathbf E\mathbf C$ of the inspecific Oja model lie relative to a set of shifted diagonal values, for negative uniform background correlations and distinct input biases, and how this order changes as the crosstalk error grows.

**Model.** A linear neuron with weight vector $\mathbf w \in \mathbb R^n$ receives $n$ zero-mean inputs with covariance matrix $\mathbf C$ and learns by Oja's normalized Hebbian rule. Synaptic crosstalk spreads each Hebbian update: a fraction $q$ stays at the intended synapse and $\epsilon$ leaks to each other synapse, through the error matrix

$$\mathbf E = \begin{pmatrix} q & \epsilon & \cdots & \epsilon\\ \epsilon & q & \cdots & \epsilon\\ \vdots & & \ddots & \vdots\\ \epsilon & \epsilon & \cdots & q\end{pmatrix}, \qquad q + (n-1)\epsilon = 1, \quad 0 < \epsilon < \tfrac1n < q < 1.$$

With a learning rate $\gamma > 0$, the inspecific Oja equations are

$$\frac{d\mathbf w}{dt} = \gamma\big[\mathbf E\mathbf C\mathbf w - (\mathbf w^\top\mathbf C\mathbf w)\,\mathbf w\big],$$

and their equilibria are the eigenvectors of $\mathbf E\mathbf C$ normalized in the $\mathbf C$-norm $\|\mathbf w\|_{\mathbf C} = \sqrt{\mathbf w^\top\mathbf C\mathbf w}$. Inputs are taken with covariance

$$\mathbf C = \begin{pmatrix} v+\delta_1 & c & \cdots & c\\ c & v+\delta_2 & \cdots & c\\ \vdots & & \ddots & \vdots\\ c & c & \cdots & v+\delta_n\end{pmatrix}, \qquad c < 0, \quad \delta_1 > \delta_2 > \dots > \delta_n \ge 0,$$

where $v$ is the baseline variance shared by all inputs, the $\delta_j$ are distinct input biases and $c$ the common background correlation. Denote by $\xi_1 > \xi_2 > \dots > \xi_n$ the eigenvalues of $\mathbf E\mathbf C$, that is, the roots of $\det(\mathbf E\mathbf C - \lambda\mathbf I)$; they are real and distinct by [Distinct eigenvalues of EC for distinct biases](distinct-eigenvalues-of-ec-for-distinct-biases.md).

**Proposition.** When all off-diagonal covariances equal a common value $c < 0$ and the biases are distinct, the critical error levels

$$\epsilon_j^* = \frac{-c}{v + \delta_j - c}, \qquad 0 < \epsilon_1^* < \epsilon_2^* < \dots < \epsilon_n^*,$$

are where the auxiliary functions $f_j(\epsilon) = \epsilon(v + \delta_j - c) + c$ change sign ($f_j > 0$ iff $\epsilon > \epsilon_j^*$); in $\mathbf E\mathbf C - \lambda\mathbf I$ every off-diagonal entry of column $j$ equals $f_j$ and the $j$-th diagonal entry is $q(v + \delta_j - c) + c - \lambda$. Put $\lambda_j = (q-\epsilon)(v + \delta_j - c)$, so that $\lambda_1 > \dots > \lambda_n$ and $\det(\mathbf E\mathbf C - \lambda_j\mathbf I) = f_j(q-\epsilon)^{n-1}\prod_{i\ne j}(\delta_i - \delta_j)$. If moreover $v + \delta_n > (n-1)|c|$, so that $\epsilon_n^* < 1/n$, then as $\epsilon$ increases from $0$ to $1/n$ it crosses all of them in order (without this condition it crosses, in order, those $\epsilon_j^*$ that lie below $1/n$), and the eigenvalues interlace with the $\lambda_j$ as follows (the three cases of the source's Appendix 2):

$$\begin{aligned}
&0 \le \epsilon < \epsilon_1^*: && \xi_n < \lambda_n < \xi_{n-1} < \lambda_{n-1} < \dots < \lambda_2 < \xi_1 < \lambda_1,\\
&\epsilon_p^* < \epsilon < \epsilon_{p+1}^*\ (1 \le p \le n-1): && \xi_n < \lambda_n < \dots < \xi_{p+1} < \lambda_{p+1} < \lambda_p < \xi_p < \dots < \lambda_1 < \xi_1,\\
&\epsilon_n^* < \epsilon < 1/n: && \lambda_n < \xi_n < \lambda_{n-1} < \xi_{n-1} < \dots < \lambda_1 < \xi_1.
\end{aligned}$$

So at each $\epsilon_j^*$ the root $\xi_j$ passes through $\lambda_j$; at $\epsilon_1^*$ the leading root moves above the largest diagonal value.

**Remark.** The source's display of this covariance matrix prints the off-diagonal entries as $-c$, but its Appendix 2 writes $\mathbf C = c\mathbf M + (v-c)\mathbf I + \sum_j\delta_j\mathbf A_j$ ($\mathbf M$ the all-ones matrix, $\mathbf A_j$ the $j$-th diagonal unit matrix) and its numerical example takes $c = -0.2$, so the off-diagonal entries are $c < 0$, as used here.

## Sources

- Anca Rădulescu, "Input Statistics and Hebbian Cross-Talk Effects", *Neural Computation* 26 (2014), 654–692, <https://doi.org/10.1162/neco_a_00565>. Preprint version: arXiv:1208.2100 (2012), Appendix 2, cases (I.)–(III.), summarized in Section 3, <https://doi.org/10.48550/arXiv.1208.2100>.
