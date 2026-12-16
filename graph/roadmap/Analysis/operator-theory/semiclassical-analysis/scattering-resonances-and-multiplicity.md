# Scattering resonances and resonance multiplicity

For a Schrödinger operator $P = -\Delta + V$ on $\mathbb{R}^n$ with $V \in L^\infty_{\mathrm{comp}}(\mathbb{R}^n; \mathbb{R})$, the scattering resonances are the poles of the meromorphically continued resolvent $R_V(\lambda)$ (mapping $L^2_{\mathrm{comp}}(\mathbb{R}^n)$ to $H^2_{\mathrm{loc}}(\mathbb{R}^n)$), counted with their algebraic multiplicity via the rank of the contour residue operator.

Let $\mathcal{D}$ be $\mathbb{C}$ when $n \ge 1$ is odd and the logarithmic cover $\Lambda$ of $\mathbb{C} \setminus \{0\}$ when $n \ge 2$ is even.

1. **Scattering resonances.** A point $\lambda_0 \in \mathcal{D}$ is a *scattering resonance* of $P$ if $\lambda_0$ is a pole of the meromorphically continued resolvent $R_V(\lambda)$ from $L^2_{\mathrm{comp}}(\mathbb{R}^n)$ to $H^2_{\mathrm{loc}}(\mathbb{R}^n)$. The poles in the physical half-plane $\{\operatorname{Im} \lambda > 0\}$ lie purely on $i(0, \infty)$ and correspond bijectively to negative $L^2$-eigenvalues $\lambda_0^2 < 0$ of $P$; there are no nonzero real resonances for real $V \in L^\infty_{\mathrm{comp}}(\mathbb{R}^n)$, and the physical resonances in $\{\operatorname{Im} \lambda < 0\}$ govern metastable decay rates $e^{t \operatorname{Im} \lambda_0}$.
2. **Multiplicity.** For a nonzero pole $\lambda_0 \in \mathcal{D} \setminus \{0\}$, choosing a sufficiently small positively oriented circle $\gamma$ around $\lambda_0$ enclosing no other pole, the multiplicity of $\lambda_0$ is the finite integer

$$
m_R(\lambda_0) = \operatorname{rank} \left( \frac{1}{2\pi i} \oint_\gamma R_V(\lambda)\,2\lambda\,d\lambda \right)
$$

(for odd $n$ at $\lambda_0 = 0$, the multiplicity is defined analogously from the singular part of $R_V(\lambda)$).

## Depends on

- [Meromorphic continuation of the cutoff resolvent](meromorphic-continuation-of-cutoff-resolvent.md)

## Proof depends on

- [Meromorphic continuation of the cutoff resolvent](meromorphic-continuation-of-cutoff-resolvent.md)

## Sources

- Semyon Dyatlov and Maciej Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, American Mathematical Society, 2019, Definition 2.3 ($n = 1$), (3.2.5)–(3.2.6) (odd $n \ge 3$) and Definition 4.6 (even $n$), [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
