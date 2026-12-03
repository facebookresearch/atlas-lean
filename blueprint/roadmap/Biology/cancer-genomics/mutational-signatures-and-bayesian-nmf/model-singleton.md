# The likelihood is the model's probability of the counts

For finite index types $J$, $K$
and $I$, a parameter of the Poisson NMF model with loadings $L$ and signatures $R$ and a count
matrix $X \in \mathbb{N}^{J \times I}$, the probability of $\{X\}$ under the Poisson NMF model
of $(L, R)$, which makes the counts independent and Poisson with means $(LR)_{ji}$, is the
likelihood
$p(X \mid L, R) = \prod_{j \in J} \prod_{i \in I} \mathrm{Poisson}(X_{ji} \mid (LR)_{ji})$.
