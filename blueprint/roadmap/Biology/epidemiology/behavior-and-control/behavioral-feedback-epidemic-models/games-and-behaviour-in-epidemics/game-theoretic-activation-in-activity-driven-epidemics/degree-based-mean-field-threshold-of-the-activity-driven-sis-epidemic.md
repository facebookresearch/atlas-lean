# Degree-based mean-field threshold of the activity-driven SIS epidemic

In the discrete-time **activity-driven SIS (A-SIS) epidemic** on $n$ nodes, let $\mathcal{D} \subset \{1, 2, \dots, d_{max}\}$ be the set of the degrees of the nodes, with maximum degree $d_{max}$, let $m_d$ be the fraction of nodes of degree $d \in \mathcal{D}$, so that $m_d > 0$ and $\sum_{d \in \mathcal{D}} m_d = 1$, and let $d_{avg} = \sum_{d \in \mathcal{D}} d\, m_d$ be the average degree. At each step every node activates with a probability that depends on its degree class $d$ and on its state: $\pi_{d,S}$ when susceptible, $\pi_{d,X}$ when infected. An active node of degree $d$ connects to $d$ uniformly chosen other nodes, so $d \le n - 1$. Infection passes along each such edge with probability $\beta$, and an infected node recovers with probability $\delta$. Let $\bar d = d/(n-1)$, and let $x_d(k)$ be the infected fraction in class $d$. The degree-based mean-field (DBMF) approximation is

$$
x_d(k+1) = (1-\delta) x_d(k) + (1 - x_d(k)) \sum_{t \in \mathcal{D}} n m_t \beta \big[ 1 - (1 - \pi_{d,S}\bar d)(1 - \pi_{t,X}\bar t) \big] x_t(k).
$$

**Proposition.** Let $\delta, \beta \in (0,1]$, let the activation probabilities $\pi_{d,S}, \pi_{d,X} \in (0,1]$ be constant in time, and assume $\beta n(d_{avg} + d_{max})/(n-1) \le 1$. Define $F \in \mathbb{R}^{|\mathcal{D}| \times |\mathcal{D}|}$ by

$$
F_{d,t} = \delta_{dt}(1 - \delta) + n m_t \beta \big[ 1 - (1 - \pi_{d,S}\bar d)(1 - \pi_{t,X}\bar t) \big],
$$

where $\delta_{dt}$ is the Kronecker delta. Then $[0,1]^{|\mathcal{D}|}$ is invariant, and:

1. if $\rho(F) \le 1$, the disease-free state $x = 0$ is the unique equilibrium in $[0,1]^{|\mathcal{D}|}$ and is asymptotically stable relative to $[0,1]^{|\mathcal{D}|}$, with domain of attraction $[0,1]^{|\mathcal{D}|}$;
2. if $\rho(F) > 1$, there are exactly two equilibria in $[0,1]^{|\mathcal{D}|}$, $0$ and an endemic $x^*$ with $x^*_d > 0$ for all $d$. If moreover $\delta + \beta n(d_{avg} + d_{max})/(n-1) \le 1$, then $x^*$ is asymptotically stable relative to $[0,1]^{|\mathcal{D}|}$, with domain of attraction $[0,1]^{|\mathcal{D}|} \setminus \{0\}$.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Collatz–Wielandt lower bound](../../../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/collatz-wielandt-bound/le-spectral-radius-of-smul-le-mul-vec.md)

## Remarks

Hota, Sneh and Gupta define $\mathcal{D} \subset \{1, 2, \dots, d_{\max}\}$ as "the set of all degrees of the nodes", with $d_{\max}$ "the maximum degree", $\sum_{d \in \mathcal{D}} m_d = 1$ and $d_{\text{avg}} := \sum_{d \in \mathcal{D}} d m_d$ (Section 2, p. 4), so every $m_d$ is positive. An active node "chooses $d_i$ other nodes randomly and uniformly among all nodes" (Definition 2.2), so $d \le n - 1$, which the source leaves implicit.

The source states that, if $\rho(F) \le 1$, "$x = \mathbf{0} \in \mathbb{R}^{|\mathcal{D}|}$ is the unique (disease free) equilibrium of (4.3)", and that, if $\rho(F) > 1$, "there are two equilibria" (Proposition 4.4); the page restricts both to $[0,1]^{|\mathcal{D}|}$; read in $\mathbb{R}^{|\mathcal D|}$ the uniqueness fails, see the Expansion. Its $x_d$ are proportions of nodes (Definition 4.3), and the theorem on the discrete-time networked SIS epidemic that its proof applies takes the initial state in $[0,1]^N$ (Appendix A.1, from its references [42, 43]; proof of Proposition 4.4, Appendix A.2.2), so it leaves the restriction to $[0,1]^{|\mathcal{D}|}$ implicit.

The source's Proposition 4.4 assumes $\beta(d_{avg} + d_{max}) \le 1$, and $\delta + \beta(d_{avg} + d_{max}) \le 1$ for the stability of $x^*$. Its proof bounds each row sum of $F - (1-\delta) I$ by $\beta(d + d_{avg})$, "where we assume $n \simeq n-1$ (which is accurate when the number of nodes is sufficiently large)" (Appendix A.2.2). With these conditions the invariance of $[0,1]^{|\mathcal{D}|}$ fails; see the Expansion.

## Expansion

The individual-based mean-field equations come from the exact Markov chain: assume the states of distinct nodes are independent, and linearize the probability of escaping infection with the Weierstrass product inequality. Aggregating identical nodes by degree gives the DBMF map, which has the same form as the discrete-time networked SIS model $x(k+1) = x + h[(I-X)Bx - Dx]$ with an effective infection matrix. The known threshold theorem for that model (Paré et al.; Liu et al.) then applies, and $F$ is its Jacobian at the disease-free state.

Derived here, not stated in the source: with $n = 3$, one class $d = 1$, $\pi_{1,S} = \pi_{1,X} = 1$, $\beta = 1/2$ and $\delta = 10^{-4}$, the source's condition $\beta(d_{avg} + d_{max}) \le 1$ holds with equality, while the map sends $x = 0.9$ to $1.00116$, outside $[0,1]$. The row sums of $F - (1-\delta) I$ carry the factor $n/(n-1)$, which the conditions of the Proposition include, and which restores the bound. Read in $\mathbb{R}^{|\mathcal{D}|}$, the uniqueness of the disease-free equilibrium fails: with $n = 3$, one class $d = 1$, $\pi_{1,S} = \pi_{1,X} = 1$, $\beta = 1/9$ and $\delta = 1/2$, every condition of the Proposition holds and $F = (3/4)$, yet the map $x \mapsto \tfrac34 x - \tfrac14 x^2$ fixes $-1$ as well as $0$.

## Sources

- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", SIAM Journal on Control and Optimization 60 (2022), S92–S118, <https://doi.org/10.1137/20m1376923>. Published version of arXiv:2011.00445, cited next; locators there refer to the arXiv version.
- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", arXiv (2020), version 2. Section 2 (the degree classes $\mathcal{D}$, the fractions $m_d$, $d_{avg}$ and $d_{max}$, p. 4; Definition 2.2); Section "A-SIS Epidemic under Game-Theoretic Activation" (Theorem 4.2, Definition 4.3 and Proposition 4.4); Appendix A.1 (the theorem on the discrete-time networked SIS epidemic) and A.2.2 (the proof of Proposition 4.4). <https://doi.org/10.48550/arXiv.2011.00445>
