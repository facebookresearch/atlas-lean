# Banach-valued Cauchy theorem for a finite homologous cycle

Let $U\subseteq\mathbb C$ be open, $F$ a complex Banach space, and $f:\mathbb C\to F$ holomorphic on $U$. Let $(p_i)_{i\in I}$ be finitely many closed piecewise $C^1$ paths in $U$, with integer weights $m_i$. If $\sum_i m_i\operatorname{wind}(p_i,w)=0$ for every $w\notin U$, then the Bochner contour integrals satisfy $\sum_i m_i\int_{p_i} f(z)\,dz=0$.

## Proof sketch

Apply a bounded complex linear functional to the finite sum. Commutation with the interval Bochner integral and the affine comparison of path integrals give the weighted scalar contour integral, which vanishes by the global Cauchy theorem. Hahn–Banach separation gives the vector-valued conclusion.

## Depends on

- [Scalar Cauchy theorem for finite cycles](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/native-scalar-cauchy-for-cycles.md)

## Proof depends on

- [Affine comparison of finite-interval and native path integrals](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-interval-native-path-integral-comparison.md)
- [A continuous linear map commutes with an interval Bochner integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/continuous-linear-map-interval-integral.md)
- [A continuous dual functional norms a nonzero vector](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/norming-continuous-dual-functional.md)

## Sources

- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Theorem 10.35 (global Cauchy theorem for cycles).
- Roland Schnaubelt, *Spectral Theory*, Karlsruhe Institute of Technology, summer 2025 lecture notes, 30 July 2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, p. 109, equation (5.1) and its reduction through bounded linear functionals.
