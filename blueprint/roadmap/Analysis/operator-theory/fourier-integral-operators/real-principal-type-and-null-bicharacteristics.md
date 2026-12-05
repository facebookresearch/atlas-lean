# Real principal type operators and null bicharacteristics

Let $P \in \Psi^m_{\mathrm{cl}}(X)$ be a classical scalar pseudodifferential operator on a smooth manifold $X$ with real homogeneous principal symbol $p = \sigma_m(P)$. Null bicharacteristics are integral curves of $H_p$ in $\operatorname{Char}(P) = p^{-1}(0)$, and $P$ is of real principal type when $H_p$ is nowhere radial on $\operatorname{Char}(P)$.

1. **Null bicharacteristics.** A bicharacteristic of $p$ is a maximally extended integral curve $t \mapsto \gamma(t) \in T^*X \setminus 0$ of the Hamilton vector field $H_p$. Because $H_p(p) = \{p, p\} = 0$, $p$ is constant along every bicharacteristic; a bicharacteristic lying inside the characteristic set $\operatorname{Char}(P) = \{\rho \in T^*X \setminus 0 : p(\rho) = 0\}$ is a *null bicharacteristic* (or bicharacteristic strip).
2. **Real principal type.** The operator $P$ is of *real principal type* at $\rho_0 \in \operatorname{Char}(P)$ if $dp(\rho_0)$ is not proportional to the canonical tautological $1$-form $\alpha(\rho_0) = \sum_j \xi_j\,dx_j$, equivalently $H_p(\rho_0)$ is not a scalar multiple of the radial Euler vector field $R(\rho_0) = \sum_j \xi_j \partial_{\xi_j}$. In particular, $d_\xi p(\rho_0) \neq 0$ or $d_x p(\rho_0) \neq 0$ (indeed $H_p$ is nowhere zero on $\operatorname{Char}(P)$, and the projection of a null bicharacteristic to $S^*X$ is nonconstant). If this holds at every point of $\operatorname{Char}(P)$, then $P$ is of real principal type on $X$.

## Depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](canonical-symplectic-structure-on-cotangent-bundle.md)
- [Characteristic set and elliptic pseudodifferential symbols](../elliptic-pseudodifferential-operators/characteristic-set-and-elliptic-symbols.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)

## Proof depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](canonical-symplectic-structure-on-cotangent-bundle.md)
- [Characteristic set and elliptic pseudodifferential symbols](../elliptic-pseudodifferential-operators/characteristic-set-and-elliptic-symbols.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 26.1 (where global non-trapping is also included), [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Johannes J. Duistermaat and Lars Hörmander, "Fourier integral operators. II", *Acta Mathematica* **128** (1972), 183–269, Section 6.1, [DOI: 10.1007/bf02392165](https://doi.org/10.1007/bf02392165).
