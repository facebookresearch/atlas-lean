# Semiclassical composition and Moyal commutator expansion

For semiclassical symbols $a \in S_\delta(m_1)$ and $b \in S_\delta(m_2)$ ($0 \le \delta < 1/2$), the composition $\operatorname{Op}_h^w(a) \operatorname{Op}_h^w(b)$ equals $\operatorname{Op}_h^w(a \#_h b)$ for a Moyal product symbol $a \#_h b \in S_\delta(m_1 m_2)$, and the Weyl commutator matches the Poisson bracket up to $O(h^2)$.

Define the symplectic bilinear differential operator (with $D = -i\partial$)

$$
\sigma(D_x, D_\xi; D_y, D_\eta) = \langle D_\xi, D_y \rangle - \langle D_x, D_\eta \rangle.
$$

**Theorem (Semiclassical Weyl composition).** Let $0 \le \delta < 1/2$, $a \in S_\delta(m_1)$, and $b \in S_\delta(m_2)$. Then the product $\operatorname{Op}_h^w(a)\operatorname{Op}_h^w(b)$ equals $\operatorname{Op}_h^w(a \#_h b)$ with $a \#_h b \in S_\delta(m_1 m_2)$ given by

$$
(a \#_h b)(x, \xi) = \left. e^{\frac{ih}{2} \sigma(D_x, D_\xi; D_y, D_\eta)} (a(x, \xi) b(y, \eta)) \right|_{y = x,\, \eta = \xi},
$$

which admits the asymptotic expansion in $S_\delta(m_1 m_2)$ (in powers of $h^{1 - 2\delta}$):

$$
a \#_h b \sim \sum_{k=0}^\infty \frac{1}{k!} \left(\frac{ih}{2}\right)^k \sigma(D_x, D_\xi; D_y, D_\eta)^k (a \otimes b)\big|_{\Delta}.
$$

In particular, for $\delta = 0$, the Weyl commutator vanishes at order $h^2$ in the symbol expansion, yielding

$$
\frac{i}{h} [\operatorname{Op}_h^w(a), \operatorname{Op}_h^w(b)] = \operatorname{Op}_h^w(\{a, b\}) + h^2 \operatorname{Op}_h^w(r_h), \qquad r_h \in S(m_1 m_2),
$$

where $\{a, b\}$ is the canonical Poisson bracket

$$
\{a, b\} = \sum_{j=1}^n (\partial_{\xi_j} a \, \partial_{x_j} b - \partial_{x_j} a \, \partial_{\xi_j} b).
$$

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)

## Proof depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorems 4.11, 4.12, and 4.18, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
