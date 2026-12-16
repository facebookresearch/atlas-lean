# Coordinate invariance and pseudodifferential operators on manifolds

For $1 - \rho \le \delta < \rho \le 1$ (in particular $\rho = 1, \delta = 0$), the operator class $\Psi^m_{\rho,\delta}$ is invariant under smooth diffeomorphisms, yielding a well-defined algebra $\Psi^m_{\rho,\delta}(M; E, F)$ between smooth complex vector bundles on any smooth manifold $M$ without boundary, together with an invariant principal symbol on $T^*M$.

**Theorem (Change of variables).** Let $\kappa \colon U \to V$ be a $C^\infty$ diffeomorphism between open sets $U, V \subseteq \mathbb{R}^n$, and assume $1 - \rho \le \delta < \rho \le 1$. If $A = \operatorname{Op}(a) \in \Psi^m_{\rho,\delta}(V)$, then the pullback operator $A_\kappa(u) = (A(u \circ \kappa^{-1})) \circ \kappa$ belongs to $\Psi^m_{\rho,\delta}(U)$ with symbol $a_\kappa \in S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ satisfying

$$
a_\kappa(x, \xi) - a\!\left(\kappa(x), ((d\kappa_x)^t)^{-1} \xi\right) \in S^{m - (2\rho - 1)}_{\rho,\delta}(U \times \mathbb{R}^n).
$$

Consequently, for smooth vector bundles $E, F \to M$ over an $n$-dimensional smooth manifold $M$ without boundary, an operator $P \colon C_c^\infty(M; E) \to \mathcal{D}'(M; F)$ lies in $\Psi^m_{\rho,\delta}(M; E, F)$ if and only if its Schwartz kernel is smooth off the diagonal and its local chart expressions lie in $\Psi^m_{\rho,\delta}$. When $M$ is compact without boundary, the Sobolev space $H^s(M; E)$ ($s \in \mathbb{R}$) is defined via a finite coordinate cover, trivializations of $E$, and a subordinate smooth partition of unity from $H^s(\mathbb{R}^n)$ (independent of choices up to equivalent norms). The principal symbol

$$
\sigma_m(P) \in S^m_{\rho,\delta}(T^*M; \pi^*\operatorname{Hom}(E, F)) / S^{m - (2\rho - 1)}_{\rho,\delta}(T^*M; \pi^*\operatorname{Hom}(E, F))
$$

is intrinsically defined (and for classical operators $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$, gives a unique smooth section homogeneous of degree $m$ on $T^*M \setminus 0$).

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](../pseudodifferential-calculus/kohn-nirenberg-quantization.md)
- [Classical (polyhomogeneous) symbols](../pseudodifferential-calculus/polyhomogeneous-classical-symbols.md)
- [Sobolev mapping property of pseudodifferential operators](../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)
- [Pullback of distributions and wavefront set bound](../../distributions/wavefront-sets/pullback-of-distributions-and-wavefront-set.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](../pseudodifferential-calculus/kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](../pseudodifferential-calculus/asymptotic-borel-summation-of-symbols.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.17 and Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
