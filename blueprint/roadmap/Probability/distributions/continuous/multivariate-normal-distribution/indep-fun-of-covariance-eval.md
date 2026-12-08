# Uncorrelated jointly Gaussian random vectors are independent

Let $P$ be a measure on a measurable space $\Omega$, let $\iota$ and $\kappa$ be finite index sets, and let $X_i, Y_j \colon \Omega \to \mathbb{R}$ for $i \in \iota$ and
$j \in \kappa$. Suppose that the family $((X_i)_{i \in \iota}, (Y_j)_{j \in \kappa})$ has a Gaussian law under $P$: the map $\omega \mapsto ((X_i(\omega))_i, (Y_j(\omega))_j)$ into
$\mathbb{R}^\iota \times \mathbb{R}^\kappa$ is almost everywhere measurable, and its image measure $\mu$ is Gaussian, meaning that for every continuous linear functional $L$
the image of $\mu$ under $L$ is the normal distribution with mean $\int L\,d\mu$ and variance $\operatorname{Var}_\mu(L)$ (the point mass at the mean when this variance is $0$).
If $\operatorname{Cov}_P(X_i, Y_j) = 0$ for all $i \in \iota$ and $j \in \kappa$, then the random vectors $(X_i)_{i \in \iota}$ and $(Y_j)_{j \in \kappa}$ are independent under $P$.
