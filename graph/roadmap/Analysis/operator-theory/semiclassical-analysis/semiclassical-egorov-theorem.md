# Semiclassical Egorov theorem

Conjugating a semiclassical observable $\operatorname{Op}_h^w(a)$ by the quantum propagator $e^{\frac{it}{h} P(h)}$ of a self-adjoint operator $P(h) = \operatorname{Op}_h^w(p)$ tracks classical transport along the Hamilton flow $\varphi_t = \exp(t H_p)$ up to $O(h)$ (and $O(h^2)$ for Weyl quantization) on bounded time intervals, and remains valid up to the logarithmic Ehrenfest time.

**Theorem (Semiclassical Egorov).** Let $P(h) = \operatorname{Op}_h^w(p)$ be self-adjoint on $L^2(\mathbb{R}^n)$ (or $L^2(M)$ for a compact manifold $M$) with real principal symbol $p \in S(m)$ satisfying $\partial^\alpha p \in S(1)$ for $|\alpha| \ge 2$ (or $P(h) = -h^2 \Delta_g + V$ on compact $(M, g)$), so that $\varphi_t = \exp(t H_p)$ is complete.

1. **Fixed time.** On $\mathbb{R}^n$ in Weyl quantization, for every $a \in S(1)$ and every $T > 0$, there exists $C_T > 0$ such that for all $|t| \le T$ and $h \in (0, h_0]$,

$$
\left\| e^{\frac{it}{h} P(h)} \operatorname{Op}_h^w(a) e^{-\frac{it}{h} P(h)} - \operatorname{Op}_h^w(a \circ \varphi_t) \right\|_{L^2 \to L^2} \le C_T h^2.
$$

On a compact manifold $M$ (where $\operatorname{Op}_h(a)$ is intrinsically defined modulo $O(h)$), or when $P(h)$ has a subprincipal term or Kohn–Nirenberg quantization is used, the same bound holds with remainder $C_T h$.

2. **Ehrenfest time.** If the flow $\varphi_t$ has maximal Lyapunov expansion rate at most $\Lambda > 0$ on $\operatorname{supp}(a)$ (so $|d\varphi_t| \le C e^{\Lambda |t|}$), then for any $0 < \delta < 1/2$,

$$
e^{\frac{it}{h} P(h)} \operatorname{Op}_h^w(a) e^{-\frac{it}{h} P(h)} = \operatorname{Op}_h^w(a \circ \varphi_t) + O_{L^2 \to L^2}(h^{1 - 2\delta})
$$

holds uniformly for $|t| \le \frac{\delta}{\Lambda} \log(1/h)$.

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Egorov's theorem](../fourier-integral-operators/egorov-theorem.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Semiclassical composition and Moyal commutator expansion](semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)
- [Egorov's theorem](../fourier-integral-operators/egorov-theorem.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorem 11.1 and Theorem 11.12, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
