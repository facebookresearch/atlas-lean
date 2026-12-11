# Bicharacteristic convexity and forward/backward flow-out relations

A real principal type operator $P \in \Psi^m_{\mathrm{cl}}(X)$ is bicharacteristically convex on $X$ when compact null bicharacteristic arcs with endpoints over a compact set stay over a compact set; combined with non-trapping, its forward and backward flow-outs are closed canonical relations off the diagonal.

Let $P \in \Psi^m_{\mathrm{cl}}(X)$ be of real principal type with real principal symbol $p = \sigma_m(P)$.

1. **Bicharacteristic convexity.** The manifold $X$ is *bicharacteristically convex* (or *pseudoconvex*) for $P$ if for every compact subset $K \subseteq X$ there exists a compact subset $K' \subseteq X$ such that every compact null bicharacteristic arc $\gamma([a, b]) \subseteq \operatorname{Char}(P)$ whose endpoints project into $K$ ($\pi(\gamma(a)), \pi(\gamma(b)) \in K$) stays entirely over $K'$ ($\pi(\gamma([a, b])) \subseteq K'$). We further assume no complete null bicharacteristic stays over a compact subset of $X$ (non-trapping).
2. **Forward and backward flow-out relations.** Define the bicharacteristic relation $C \subseteq \operatorname{Char}(P) \times \operatorname{Char}(P)$ and its oriented halves $C^+$, $C^-$ by

$$
C^+ = \{(\rho_1, \rho_2) \in \operatorname{Char}(P) \times \operatorname{Char}(P) : \exists t \ge 0,\ \rho_1 = \exp(t H_p)(\rho_2)\},
$$

$$
C^- = \{(\rho_1, \rho_2) \in \operatorname{Char}(P) \times \operatorname{Char}(P) : \exists t \le 0,\ \rho_1 = \exp(t H_p)(\rho_2)\}.
$$

Away from the diagonal $\Delta(T^*X \setminus 0)$, $C^+$ and $C^-$ are closed homogeneous canonical relations in $(T^*X \setminus 0) \times (T^*X \setminus 0)$.

## Depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)

## Proof depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)

## Sources

- Johannes J. Duistermaat and Lars Hörmander, "Fourier integral operators. II", *Acta Mathematica* **128** (1972), 183–269, Section 6.5, [DOI: 10.1007/bf02392165](https://doi.org/10.1007/bf02392165).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 26.1, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
