# Spectral types of short-range Hamiltonians

In $L^2(\mathbb R^n)$ let $H_0=-\Delta$ and $H=H_0+V$ on $H^2(\mathbb R^n)$. Assume the real multiplication operator $V$ has relative operator bound below one: $H^2\subset D(V)$ and $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ there for constants $0\le a<1$, $b\ge0$. Assume short range, meaning that $r\mapsto\|\mathbf1_{\{|x|\ge r\}}V(H_0+iI)^{-1}\|$ is integrable in $dr$ on $[0,\infty)$. The absolutely continuous and essential spectra of $H$ both equal $[0,\infty)$; its singular continuous spectrum is empty. Every nonzero eigenvalue has finite multiplicity, and eigenvalues cannot accumulate at a point of $(0,\infty)$. Here essential spectrum excludes isolated eigenvalues of finite multiplicity, and the continuous spectral types refer to the restrictions of $H$ to the corresponding reducing subspaces. The assertion about positive energies does not exclude an individual embedded eigenvalue.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): apply the real weak-derivative definition at order two componentwise for this complex operator domain.

## Proof depends on


- [Finite-rank singular projections in positive energy windows](finite-rank-singular-projections-in-positive-energy-windows.md): a finite-dimensional reducing subspace supports only finitely many eigenvalues. An atomless measure gives no mass to any finite set, including the singleton at zero. For negative energies, the separate essential-spectrum comparison places every spectral point outside the essential spectrum, so it is an isolated eigenvalue of finite multiplicity.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Kato–Rellich self-adjointness](kato-rellich-self-adjointness.md)
- [Second resolvent identity on a common domain](common-domain-resolvent-identity.md)
- [Cook’s criterion for a wave limit](cook-wave-limit-criterion.md)
- [Rapid escape from a ball at the minimal speed](../../integral-transforms/mellin-transform-and-inversion/radial-mellin-analysis-of-free-propagation/rapid-escape-from-a-ball-at-the-minimal-speed.md): Perry’s free propagation estimate, for both time directions.

## Expansion

Establish compactness of the resolvent difference under the stated short-range hypothesis and combine Weyl’s compact-resolvent comparison with the free essential spectrum to obtain $\sigma_{\mathrm{ess}}(H)=[0,\infty)$. For both wave limits, justify the input-side resolvent-tail bound in (12.32) from the stated output-side tail hypothesis, or obtain the Cook integrability estimate directly from that hypothesis. Use the positive-energy and dilation cutoffs on a dense set and extend both strong limits to the full free space. Prove intertwining for each limit and unitary equivalence of $H_0$ with the restriction of $H$ to each reducing wave range. Use the purely absolutely continuous free spectrum to deduce $[0,\infty)\subseteq\sigma_{\mathrm{ac}}(H)$ independently of the finite-rank argument.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=303), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, Theorem 12.11, (12.35), p. 291, and the argument from (12.32)–(12.33) on p. 290; §3.3, (3.86)–(3.88), pp. 118–119, and §6.4, (6.29)–(6.30), p. 170.
