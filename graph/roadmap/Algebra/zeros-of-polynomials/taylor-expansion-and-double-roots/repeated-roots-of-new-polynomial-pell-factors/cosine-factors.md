# Primitive cosine factors of the polynomial Pell sequence

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. For each integer $m>1$, let $\varphi$ be Euler’s totient function and define

$$\Psi_m(U)=2^{\varphi(m)}\prod_{\substack{1\le r<m\\\gcd(r,m)=1}}\left(U-\cos\frac{\pi r}{m}\right).$$

For $n>1$ the normalized new part of $v_n$ is $\Psi_n(u(t))$, and the whole second coordinate is

$$v_n(t)=v(t)\prod_{\substack{m\mid n\\m>1}}\Psi_m(u(t)).$$

The first factor is $v$ itself, not an instance of the displayed cosine product with $m=1$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [$e^{2\pi i/n}$ is a primitive n-th root of unity](../../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/zeta-is-primitive-root.md)

The factorization of the difference of two powers uses all roots of unity of the indicated order; pairing conjugates gives the real cosine factors.

## Expansion

Formalize the grouping of the roots of unity by exact order and the pairing of conjugate factors in Kalaydzhieva, (3)–(4) and Lemmas 1.1–1.2, pp. 5–6.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), Proc. Amer. Math. Soc. 150 (2022), 3771–3785; arXiv:2101.12180v1, §1, (3)–(4) and Lemmas 1.1–1.2, pp. 5–6; identification after Theorem 1.4, p. 7.
