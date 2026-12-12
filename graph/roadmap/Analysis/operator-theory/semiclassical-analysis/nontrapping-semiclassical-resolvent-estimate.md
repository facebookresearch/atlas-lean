# Nontrapping semiclassical resolvent estimate

For a semiclassical Schrödinger operator $P(h) = -h^2 \Delta + V(x)$ on $\mathbb{R}^n$ with compactly supported smooth real potential $V \in C_c^\infty(\mathbb{R}^n; \mathbb{R})$ at a classically nontrapping energy $E > 0$, the weighted resolvent obeys the sharp $O(h^{-1})$ limiting-absorption estimate uniformly up to the real axis.

Let $p(x, \xi) = |\xi|^2 + V(x)$ be the classical symbol of $P(h)$ on $T^*\mathbb{R}^n$ with Hamilton flow $\varphi_t = \exp(t H_p)$. An energy $E > 0$ is *nontrapping* if every integral curve $(x(t), \xi(t)) = \varphi_t(x_0, \xi_0)$ in the energy surface $p^{-1}(E)$ satisfies $|x(t)| \to +\infty$ as $t \to +\infty$ and as $t \to -\infty$.

**Theorem (Nontrapping resolvent bound).** Let $n \ge 1$, $V \in C_c^\infty(\mathbb{R}^n; \mathbb{R})$, and $E > 0$ be a nontrapping energy for $p(x, \xi) = |\xi|^2 + V(x)$. For every real weight exponent $s > 1/2$, there exist constants $C > 0$ and $h_0 > 0$ such that for all $h \in (0, h_0]$ and all $\varepsilon > 0$,

$$
\left\| \langle x \rangle^{-s} (P(h) - E \mp i\varepsilon)^{-1} \langle x \rangle^{-s} \right\|_{L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)} \le \frac{C}{h}.
$$

Moreover, the boundary values $\langle x \rangle^{-s} (P(h) - E \mp i0)^{-1} \langle x \rangle^{-s}$ exist in the operator norm topology as $\varepsilon \to 0^+$ and satisfy the same $O(h^{-1})$ bound, which is optimal (attained by quasimodes propagating across a bounded region in time $O(1)$).

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Support and Hamiltonian flow invariance of semiclassical defect measures](support-and-hamiltonian-invariance-of-defect-measures.md)
- [Positive-commutator microlocal Sobolev propagation estimate](../fourier-integral-operators/positive-commutator-microlocal-energy-estimate.md)

## Proof depends on

- [Existence of semiclassical defect measures](semiclassical-defect-measures-existence.md)
- [Support and Hamiltonian flow invariance of semiclassical defect measures](support-and-hamiltonian-invariance-of-defect-measures.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)
- [Positive-commutator microlocal Sobolev propagation estimate](../fourier-integral-operators/positive-commutator-microlocal-energy-estimate.md)

## Sources

- András Vasy and Maciej Zworski, "Semiclassical Estimates in Asymptotically Euclidean Scattering", *Communications in Mathematical Physics* **212** (2000), 205–217, [DOI: 10.1007/s002200000207](https://doi.org/10.1007/s002200000207).
- Semyon Dyatlov and Maciej Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, American Mathematical Society, 2019, Section 6.2 and Theorem 6.10 (compactly supported cutoffs), [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Chapter 12 and Section 13.4, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
