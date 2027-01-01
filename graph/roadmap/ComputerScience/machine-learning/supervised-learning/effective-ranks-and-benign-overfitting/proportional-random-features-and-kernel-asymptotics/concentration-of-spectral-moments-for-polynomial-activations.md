# Concentration of spectral moments of nonlinear random-feature matrices

In the setting of the [expected spectral moments](expected-spectral-moments-for-polynomial-activations.md), let
$f(x) = \sum_{k \le K} a_k x^k$ be a fixed polynomial activation, not depending on $n_1$, and $m_q = \frac{1}{n_1} \sum_{i=1}^{n_1} \lambda_i^q =
\frac{1}{n_1} \operatorname{Tr} M^q$ the $q$-th moment of the empirical eigenvalue distribution of $M$. There is a
constant $C$, depending on $f$ and on the laws of the entries, such that

$$\operatorname{Var} m_q = O\Bigl(\frac{(q^2 K^2 + q^4)\, C^q}{n_1^2}\Bigr),$$

and, for every $\varepsilon > 0$, $\mathbb P(|m_q - \mathbb E m_q| > \varepsilon) \to 0$ as $n_1 \to \infty$.

## Depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)

## Proof depends on

None.

## Expansion

A good expansion writes $\operatorname{Var} m_q$ as a sum over pairs of coincidence graphs, keeps every
pair that shares a random input, an entry of $W$ or of $X$, and not only the pairs sharing an edge, and bounds those contributions by $O(n_1^{-2})$ with the factor
$(q^2 K^2 + q^4) C^q$, as in the proof of Lemma 3.10.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Lemma 3.10 and its proof (pp. 21–23).
