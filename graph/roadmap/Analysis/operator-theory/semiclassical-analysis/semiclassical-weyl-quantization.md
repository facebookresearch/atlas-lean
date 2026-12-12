# Semiclassical Weyl quantization and $h$-pseudodifferential operators

For a semiclassical symbol $a \in S_\delta(m)$ ($0 \le \delta \le 1/2$) and parameter $h \in (0, h_0]$, the semiclassical Weyl quantization $\operatorname{Op}_h^w(a)$ rescales frequency by $h^{-1}$ and produces a continuous family of operators on $\mathcal{S}(\mathbb{R}^n)$ and $\mathcal{S}'(\mathbb{R}^n)$ that is symmetric whenever $a$ is real-valued.

For $u \in \mathcal{S}(\mathbb{R}^n)$ and $h > 0$, define $\operatorname{Op}_h^w(a) u = a^w(x, hD) u$ by the oscillatory integral

$$
(\operatorname{Op}_h^w(a) u)(x) = \frac{1}{(2\pi h)^n} \iint_{\mathbb{R}^{2n}} e^{\frac{i}{h}(x - y) \cdot \xi} a\!\left(\frac{x + y}{2}, \xi; h\right) u(y)\,dy\,d\xi.
$$

Standard left (Kohn–Nirenberg) quantization $\operatorname{Op}_h(a)$ replaces $a(\frac{x+y}{2}, \xi; h)$ by $a(x, \xi; h)$, mapping the polynomial $\xi^\alpha$ to $(h D_x)^\alpha = (-ih)^\alpha \partial_x^\alpha$. For every $a \in S_\delta(m)$, $\operatorname{Op}_h^w(a)$ maps $\mathcal{S}(\mathbb{R}^n) \to \mathcal{S}(\mathbb{R}^n)$ and $\mathcal{S}'(\mathbb{R}^n) \to \mathcal{S}'(\mathbb{R}^n)$ continuously, and $(\operatorname{Op}_h^w(a))^* = \operatorname{Op}_h^w(\bar{a})$ on $L^2(\mathbb{R}^n)$.

On a compact smooth manifold $M$ without boundary, $\Psi^k_h(M)$ consists of families $A(h)$ that locally take the form $\operatorname{Op}_h^w(a)$ for $a \in S^k_h(T^*M)$ modulo $O(h^\infty)$ smoothing operators, with an invariantly defined semiclassical principal symbol $\sigma_h(A) \in S^k_h(T^*M) / h S^{k-1}_h(T^*M)$.

## Depends on

- [Semiclassical symbol classes $S_\delta(m)$ and order functions](semiclassical-symbol-classes.md)
- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](../pseudodifferential-calculus/weyl-quantization-and-symbol-equivalence.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)

## Proof depends on

- [Semiclassical symbol classes $S_\delta(m)$ and order functions](semiclassical-symbol-classes.md)
- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](../pseudodifferential-calculus/weyl-quantization-and-symbol-equivalence.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Sections 4.1, 4.4, and 14.2, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
