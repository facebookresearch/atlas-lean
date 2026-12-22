# Spectral limits under strong and norm resolvent convergence

Let $A_n$ and $A$ be self-adjoint operators on the same nonzero separable complex Hilbert space. Write $R_T=(T-iI)^{-1}$ and define the set of finite full-sequence spectral limits by

$$L=\{\lambda\in\mathbb R:\text{there exist }\lambda_n\in\sigma(A_n)\text{ for every }n\text{ with }\lambda_n\to\lambda\}.$$

If $R_{A_n}u\to R_Au$ for every vector $u$, then $\sigma(A)\subseteq L$. If $\|R_{A_n}-R_A\|\to0$, then $\sigma(A)=L$. No boundedness or common operator domain is assumed, and the approximating spectral values need not be eigenvalues.

For a bounded linear map $B$ on the Hilbert space, $\|B\|=\sup_{\|u\|\le1}\|Bu\|$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the operators may have different dense domains.
- [Strong resolvent convergence on subspaces](../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-resolvent-convergence-on-subspaces.md): the case $H_n=H$ at $z=i$ is the first hypothesis.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the spectra of the possibly unbounded $A_n$ and $A$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in the multiplication model write $T=M_f$ and $r(t)=(t-i)^{-1}$. Then $R_T=M_{r(f)}$. The spectrum of $T$ is the essential range of $f$: a gap at $\lambda$ gives a bounded inverse multiplier $1/(f-\lambda)$ with range in $D(T)$, while normalized indicators of $|f-\lambda|<\varepsilon$ give arbitrarily small residuals at an essential value.
- [Spectrum of a multiplication operator on L²](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm.md): for real $\lambda$, $\lambda\in\sigma(T)$ iff $r(\lambda)\in\sigma(R_T)$. Indeed $r$ is continuous and has a continuous inverse near $r(\lambda)\ne0$ on its image. If $\sigma(T)$ avoids $(\lambda-\delta,\lambda+\delta)$, then $|r(f)-r(\lambda)|\ge d>0$ almost everywhere, with $d$ depending only on $\lambda,\delta$: away from that interval the scalar function stays separated from $r(\lambda)$, including at infinity where $r(t)\to0$. Thus $\|(R_T-r(\lambda)I)v\|\ge d\|v\|$.
- [Spectrum of a normal operator equals its approximate point spectrum](mem-spectrum-iff-is-approximate-eigenval.md): the resolvents are bounded normal operators. For $\lambda\in\sigma(A)$ and any fixed $\delta>0$, choose a unit vector with residual below $d/2$ for $R_A$ at $r(\lambda)$. Strong convergence on this one vector rules out the same spectral gap for any sufficiently late $A_n$. Hence $\operatorname{dist}(\lambda,\sigma(A_n))\to0$; choose a spectral point within $1/n$ of the infimal distance.
- [Epsilon characterization of approximate eigenvalues](is-approximate-eigenvalue-iff-forall-eps.md): conversely, for $\lambda_n\to\lambda$ with $\lambda_n\in\sigma(A_n)$ take unit vectors $v_n$ with $R_{A_n}$-residuals below $1/n$ at $r(\lambda_n)$. Their $R_A$-residuals at $r(\lambda)$ are at most $1/n+\|R_A-R_{A_n}\|+|r(\lambda)-r(\lambda_n)|$. Norm convergence makes this tend to zero; normality and the spectral correspondence give $\lambda\in\sigma(A)$.

## Related topics

- [Hausdorff distance between spectra of self-adjoint perturbations](../../eigenvalue-inequalities/bauer-fike-theorem/hausdorff-dist-spectrum-le-of-is-self-ad.md): a quantitative Hausdorff estimate for bounded operator perturbations, not a resolvent-limit theorem.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), AMS Graduate Studies in Mathematics 157 (2014), §6.6, Theorem 6.38, pp. 181–182, with the definition of the spectral limit just after the statement; (6.49), p. 179, and Corollary 6.32, p. 180 (choice of resolvent parameter). The proof on p. 182 uses continuous cutoffs and a resolvent norm. The fixed-parameter approximate-vector proof above is independent.
