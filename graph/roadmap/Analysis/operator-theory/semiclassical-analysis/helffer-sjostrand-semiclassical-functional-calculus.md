# Helffer–Sjöstrand semiclassical functional calculus and trace formula

For a self-adjoint elliptic semiclassical operator $P(h) \in \Psi^m_h(M)$ ($m > 0$) on a compact smooth manifold $M$ without boundary and any $f \in C_c^\infty(\mathbb{R})$, the Helffer–Sjöstrand formula expresses $f(P(h))$ as a trace-class semiclassical operator with principal symbol $f(p_0)$ and explicit leading trace asymptotics.

Let $\tilde{f} \in C_c^\infty(\mathbb{C})$ be an almost-analytic extension of $f \in C_c^\infty(\mathbb{R})$, meaning $\tilde{f}|_{\mathbb{R}} = f$ and $|\bar{\partial}\tilde{f}(z)| \le C_N |\operatorname{Im} z|^N$ for every $N \ge 0$.

**Theorem (Helffer–Sjöstrand).** Let $M$ be a compact smooth $n$-dimensional manifold without boundary ($n \ge 1$), let $P(h) \in \Psi^m_h(M)$ ($m > 0$) be self-adjoint with real elliptic principal symbol $p_0 \in S^m_h(T^*M)$ satisfying $p_0(x, \xi) \ge c |\xi|^m - C$ for some $c > 0$. Then for every $f \in C_c^\infty(\mathbb{R})$:

1. **Integral representation:**

$$
f(P(h)) = \frac{1}{\pi} \int_{\mathbb{C}} \bar{\partial}\tilde{f}(z) (P(h) - z)^{-1}\,dm(z),
$$

where $dm$ is two-dimensional Lebesgue measure on $\mathbb{C}$;

2. **Semiclassical regularity:** $f(P(h)) \in \Psi^{-\infty}_h(M)$ is a trace-class semiclassical pseudodifferential operator with principal symbol $f(p_0(x, \xi))$; and
3. **Trace asymptotics:** for every $A(h) \in \Psi^0_h(M)$ with principal symbol $a_0$,

$$
\operatorname{Tr}\bigl(A(h) f(P(h))\bigr) = \frac{1}{(2\pi h)^n} \left( \int_{T^*M} a_0(x, \xi) f(p_0(x, \xi))\,dx\,d\xi + O(h) \right)
$$

as $h \to 0^+$ (with $dx\,d\xi$ the canonical Liouville volume form $\omega^n / n!$).

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Trace-class operators on an arbitrary Hilbert space](../spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Semiclassical composition and Moyal commutator expansion](semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)
- [Smoothing operators and global elliptic parametrices on compact manifolds](../elliptic-pseudodifferential-operators/smoothing-operators-and-global-elliptic-parametrix-on-compact-manifolds.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorems 14.8 and 14.9, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
