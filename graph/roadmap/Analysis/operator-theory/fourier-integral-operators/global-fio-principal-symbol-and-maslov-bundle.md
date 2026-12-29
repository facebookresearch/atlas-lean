# Global principal symbol calculus, Maslov bundle, and clean FIO composition

On any smooth $n$-dimensional manifold $X$ with a closed conic Lagrangian submanifold $\Lambda \subseteq T^*X \setminus 0$, the global principal symbol identifies the quotient $I^m(X, \Lambda; \Omega^{1/2}_X) / I^{m-1}(X, \Lambda; \Omega^{1/2}_X)$ with sections of half-densities twisted by the Keller–Maslov line bundle $L_\Lambda$, and extends FIO composition to clean intersections.

Let $\Omega^{1/2}_X$ and $\Omega^{1/2}_\Lambda$ denote the smooth half-density bundles on $X$ and $\Lambda$, and let $L_\Lambda \to \Lambda$ be the flat Keller–Maslov line bundle whose transition cocycles record the signature jumps $\exp(i\frac{\pi}{4}(\sigma_1 - \sigma_2))$ (where $\sigma_j = \operatorname{sgn} \varphi''_{j,\theta\theta}$) between local nondegenerate phase functions.

**Theorem (Hörmander–Duistermaat–Guillemin).**

1. There is a canonical isomorphism

$$
I^m(X, \Lambda; \Omega^{1/2}_X) / I^{m-1}(X, \Lambda; \Omega^{1/2}_X) \xrightarrow{\sim} S^{m + n/4}_{1,0}(\Lambda; \Omega^{1/2}_\Lambda \otimes L_\Lambda) / S^{m + n/4 - 1}_{1,0}(\Lambda; \Omega^{1/2}_\Lambda \otimes L_\Lambda).
$$

2. For FIOs $A_1 \in I^{m_1}(X, Y; C_1)$ and $A_2 \in I^{m_2}(Y, Z; C_2)$ (at least one properly supported) whose canonical relations intersect cleanly with excess $e \ge 0$ and connected compact fibers, $A_1 \circ A_2 \in I^{m_1 + m_2 + e/2}(X, Z; C_1 \circ C_2)$ with principal symbol given by fiber integration of the product of principal symbols.

## Expansion

A good expansion contains:

1. **Half-density bundles and functoriality:** intrinsic definition of $\Omega^{1/2}_M$, canonical pairing on compactly supported half-densities, and pullbacks along immersions.
2. **Principal symbol:** the density on the critical set of a nondegenerate phase function, Hörmander's equivalence theorem for nondegenerate phase functions, and the invariance of the leading part of the amplitude, as a half-density on $\Lambda$ with values in $L_\Lambda$. The line bundle $L_\Lambda$ is defined on a page of its own.
3. **Clean-intersection composition with excess $e$:** Bott's clean intersection hypothesis, fiber-excess stationary phase asymptotics, and the symbol product formula under clean composition.

## Depends on

- [Lagrangian distributions $I^m(X, \Lambda)$](lagrangian-distributions.md)
- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)
- [The Keller–Maslov line bundle of a conic Lagrangian submanifold](keller-maslov-line-bundle.md)

## Proof depends on

- [Lagrangian distributions $I^m(X, \Lambda)$](lagrangian-distributions.md)
- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)
- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [The Keller–Maslov line bundle of a conic Lagrangian submanifold](keller-maslov-line-bundle.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 25.1.9 and Theorem 25.2.3, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Sections 3.2–4.2, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
- Johannes J. Duistermaat and Victor W. Guillemin, "The spectrum of positive elliptic operators and periodic bicharacteristics", *Inventiones Mathematicae* **29** (1975), 39–79, Section 4, [DOI: 10.1007/bf01405172](https://doi.org/10.1007/bf01405172).
