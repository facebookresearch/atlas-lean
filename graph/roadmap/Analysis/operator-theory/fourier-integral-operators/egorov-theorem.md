# Egorov's theorem

Conjugating a classical pseudodifferential operator by an elliptic Fourier integral operator associated to a homogeneous symplectomorphism $\chi$ yields a classical pseudodifferential operator of the same order whose principal symbol is pulled back by $\chi$.

**Theorem (Egorov).** Let $\chi \colon \Gamma_Y \to \Gamma_X$ be a homogeneous symplectomorphism between conic open subsets of $T^*Y \setminus 0$ and $T^*X \setminus 0$ ($\dim X = \dim Y = n \ge 1$), and let $F \in I^0(X, Y; \operatorname{graph}(\chi))$ and $G \in I^0(Y, X; \operatorname{graph}(\chi^{-1}))$ be properly supported elliptic Fourier integral operators with $GF - I \in \Psi^{-\infty}(Y)$ microlocally on $\Gamma_Y$ and $FG - I \in \Psi^{-\infty}(X)$ microlocally on $\Gamma_X$. Then for every properly supported $A \in \Psi^m_{\mathrm{cl}}(X)$, the operator $B = G A F$ lies in $\Psi^m_{\mathrm{cl}}(Y)$ microlocally on $\Gamma_Y$, and its homogeneous principal symbol satisfies

$$
\sigma_m(G A F)(y, \eta) = \sigma_m(A)(\chi(y, \eta)) \qquad \text{for all } (y, \eta) \in \Gamma_Y.
$$

**Dynamical form.** On a closed smooth manifold $M$, if $P \in \Psi^1_{\mathrm{cl}}(M)$ is self-adjoint with real homogeneous principal symbol $p_1$ and Hamilton flow $\chi_t = \exp(t H_{p_1})$ on $T^*M \setminus 0$, then for every $t \in \mathbb{R}$ and $A \in \Psi^m_{\mathrm{cl}}(M)$,

$$
e^{itP} A e^{-itP} \in \Psi^m_{\mathrm{cl}}(M), \qquad \sigma_m(e^{itP} A e^{-itP}) = \sigma_m(A) \circ \chi_t.
$$

## Depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)
- [Characteristic set and elliptic pseudodifferential symbols](../elliptic-pseudodifferential-operators/characteristic-set-and-elliptic-symbols.md)

## Proof depends on

- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Elliptic parametrix construction](../elliptic-pseudodifferential-operators/elliptic-parametrix-construction.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 25.3.5, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Theorem 10.1, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
