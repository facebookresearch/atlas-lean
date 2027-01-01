# Joint consistency of finitely many sample means under summable autocovariances

Fix an integer $d\ge 0$ and a vector $m\in\mathbb R^d$. Let $Z_0,Z_1,\ldots$ be random
vectors in $\mathbb R^d$ on a probability space with measure $P$. Measurability and
probabilities are understood in the completion. For each coordinate $0\le j<d$,
assume the real variables $Z_{i,j}$ are square-integrable with mean $m_j$ and that a
real sequence $\gamma_j$ satisfies

$$
\operatorname{Cov}(Z_{i,j},Z_{i+h,j})=\gamma_j(h)\quad(i,h\ge 0),
\qquad \sum_{h=0}^{\infty}|\gamma_j(h)|<\infty.
$$

No condition on covariances between different coordinates is required. Set $A_0=0$ and
$A_L=L^{-1}\sum_{i=0}^{L-1} Z_i$ for positive integers $L$. Then $A_L$ converges to $m$
in probability as a vector: for every real $\varepsilon>0$,

$$
\lim_{L\to\infty} P\left(\max_{0\le j<d}|A_{L,j}-m_j|\ge\varepsilon\right)=0.
$$

For $d=0$ the hypotheses on coordinates are vacuous and the maximum of the empty family
of nonnegative errors is taken to be zero.
