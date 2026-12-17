# Discretization remainder for self-normalized value sums

Let $d\ge 1$ and $k\ge 0$ be integers and let $\lambda,\varepsilon>0$. For each $1\le\tau\le k$, let $\phi_\tau\in\mathbb R^d$ have Euclidean norm at most one, let $x_\tau$ be a point of a nonempty measurable space $(\mathcal S,\Sigma)$, and let $\nu_\tau$ be a probability measure on that space. Define $\Lambda_k=\lambda I_d+\sum_{\tau=1}^k\phi_\tau\phi_\tau^{\mathsf T}$, where $I_d$ is the identity matrix and $\mathsf T$ denotes transpose. For every measurable $W:\mathcal S\to\mathbb R$ with $\sup_{x\in\mathcal S}|W(x)|\le\varepsilon$, put

$$
R_k(W)=\sum_{\tau=1}^k\phi_\tau\left(W(x_\tau)-\int_{\mathcal S}W(y)\,\nu_\tau(dy)\right).
$$

With empty sums equal to zero, the following bound holds:

$$
2R_k(W)^{\mathsf T}\Lambda_k^{-1}R_k(W)\le \frac{8k^2\varepsilon^2}{\lambda}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", COLT 2020, PMLR 125; Mathematics of Operations Research 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. arXiv:1907.05388v2, Section D.2, final estimate in the proof of Lemma D.4, p. 27.
