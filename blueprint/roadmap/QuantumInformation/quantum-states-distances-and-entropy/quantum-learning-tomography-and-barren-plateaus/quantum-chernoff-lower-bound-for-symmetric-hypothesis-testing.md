# Quantum Chernoff lower bound for symmetric hypothesis testing

For two quantum states on a finite-dimensional space, the equal-prior error probability of any sequence of tests between $n$ copies decays no faster than at rate $-\inf_{0 \le s \le 1} \log \operatorname{Re}\operatorname{Tr}[\rho_0^{1-s}\rho_1^{s}]$.

Let $\rho_0, \rho_1$ be density operators on a finite-dimensional nonzero complex Hilbert space $\mathcal{H}$, represented by positive-semidefinite, trace-one complex matrices in a finite nonempty orthonormal basis $d$. Represent the tensor basis by functions $i : \operatorname{Fin}(n) \to d$, with
$(\rho^{\otimes n})_{i,j} = \prod_{k \in \operatorname{Fin}(n)} \rho_{i(k),j(k)}$; the empty tensor product is the one-dimensional identity. For a test projection $\Pi_n$ on $\mathcal{H}^{\otimes n}$, represented by a Hermitian idempotent matrix, let

$$
\operatorname{Err}(\Pi_n) = \tfrac{1}{2}\operatorname{Re}\operatorname{Tr}\bigl[\Pi_n \rho_0^{\otimes n} + (1 - \Pi_n)\rho_1^{\otimes n}\bigr].
$$

The matrix powers are defined by real continuous functional calculus, with scalar $0^0=1$ at the endpoints. Logarithms use `ENNReal.log` after `ENNReal.ofReal`, with $\log 0=-\infty$; the infimum and liminf take values in the extended reals. The normalized rate at $n=0$ uses the totalized reciprocal $1/0=0$, which does not affect the liminf.

(Nussbaum–Szkoła 2009, Theorem 2.2) Every sequence of test projections $\Pi_n$, $n \in \mathbb{N}$, satisfies

$$
\liminf_{n \to \infty} \frac{1}{n}\log \operatorname{Err}(\Pi_n) \ge \inf_{0 \le s \le 1} \log \operatorname{Re}\operatorname{Tr}\bigl[\rho_0^{1-s}\rho_1^{s}\bigr].
$$

## Remarks

The source's claims beyond the statement above. Nussbaum and Szkoła, Section 1: "Recently, Audenaert et al. have shown in [1] that in accordance with our conjecture stated in a previous version of the present work, [17], the lower bound is indeed achievable." Section 2, after Theorem 2.2: "As already noted in the Introduction, and as conjectured in [17], it turns out to be achievable (see [1])."

## Sources

- M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis testing*, Ann. Stat. 37 (2009), 1040–1057, Section 2, Eq. (9), Theorem 2.2. <https://doi.org/10.1214/08-AOS593>
