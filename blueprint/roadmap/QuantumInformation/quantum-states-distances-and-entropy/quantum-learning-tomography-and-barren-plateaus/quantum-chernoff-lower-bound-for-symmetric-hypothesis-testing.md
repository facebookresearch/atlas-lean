# Quantum Chernoff lower bound for symmetric hypothesis testing

For two quantum states on a finite-dimensional space, the equal-prior error probability of any sequence of tests between $n$ copies decays no faster than at rate $-\inf_{0 \le s \le 1} \log \operatorname{Tr}[\rho_0^{1-s}\rho_1^{s}]$.

Let $\rho_0, \rho_1$ be density operators on a finite-dimensional complex Hilbert space $\mathcal{H}$. For a test projection $\Pi_n$ on $\mathcal{H}^{\otimes n}$, let

$$
\operatorname{Err}(\Pi_n) = \tfrac{1}{2}\operatorname{Tr}\bigl[\Pi_n \rho_0^{\otimes n} + (1 - \Pi_n)\rho_1^{\otimes n}\bigr].
$$

(Nussbaum–Szkoła 2009, Theorem 2.2) Every sequence of test projections $\Pi_n$, $n \in \mathbb{N}$, satisfies

$$
\liminf_{n \to \infty} \frac{1}{n}\log \operatorname{Err}(\Pi_n) \ge \inf_{0 \le s \le 1} \log \operatorname{Tr}\bigl[\rho_0^{1-s}\rho_1^{s}\bigr].
$$

## Remarks

The source's claims beyond the statement above. Nussbaum and Szkoła write that this bound "turns out to be achievable", crediting Audenaert et al. (Section 2, after Theorem 2.2).

## Proof sketch

Nussbaum and Szkoła map the eigenbases $\{(\lambda_i, |u_i\rangle)\}$ of $\rho_0$ and $\{(\mu_j, |v_j\rangle)\}$ of $\rho_1$ to classical distributions $P(i, j) = \lambda_i |\langle u_i | v_j \rangle|^2$ and $Q(i, j) = \mu_j |\langle u_i | v_j \rangle|^2$ on $[d]^2$ whose classical Chernoff exponent is $\inf_{0 \le s \le 1} \log \operatorname{Tr}[\rho^{1-s}\sigma^{s}]$, and bound $\operatorname{Err}(\Pi_n)$ below to the classical testing error of $(P^{\otimes n}, Q^{\otimes n})$ via a projector lower bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis testing*, Ann. Stat. 37 (2009), 1040–1057, Section 2, Eq. (9), Theorem 2.2. <https://doi.org/10.1214/08-AOS593>
