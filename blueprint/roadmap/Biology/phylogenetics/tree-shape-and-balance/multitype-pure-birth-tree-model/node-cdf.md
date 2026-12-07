# Node CDF

The value $\sum_i \sum_j u_i P_{ij}(t_0) F_j(t_1) F_j(t_2)$ for the rates $\lambda$, a matrix
$S$, a vector $u$ and times $t_0, t_1, t_2 \ge 0$, where $U = S - \operatorname{diag}(\lambda)$,
$P(t_0) = (\exp(t_0 U) - I)\, U^{-1} \operatorname{diag}(\lambda)$ with $U^{-1}$ taken as $0$ when
$U$ is singular, and $F_j(t) = (1 - \exp(tU)\mathbf 1)_j$ is the edge-length CDF.
For $\lambda_i > 0$, positive off-diagonal switching rates with zero row sums, and $u$ the
positive normalized leading left eigenvector of $S + \operatorname{diag}(\lambda)$, this is the
limiting joint CDF of the residual parental lifetime and the two daughter lifetimes (edge chosen
uniformly at depth $T/2$, daughters untruncated at depth $T$, $T \to \infty$); Dragomir, Allman
and Rhodes, Lemma 5.3.
