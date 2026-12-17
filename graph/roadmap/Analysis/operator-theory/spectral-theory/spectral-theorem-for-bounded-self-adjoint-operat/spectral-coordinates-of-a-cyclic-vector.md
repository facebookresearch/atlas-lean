# Spectral coordinates of a cyclic vector

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$, with spectral projections $E(B)$ for Borel sets $B\subseteq\mathbb R$. A vector $v$ is cyclic if the polynomial multiples $p(T)v$, $p\in\mathbb C[t]$, are dense in $H$, and the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$. Let $v$ be cyclic. Then there is exactly one unitary map $U_v:H\to L^2(\mathbb R,\mu_v)$ such that

$$
U_v\bigl(p(T)v\bigr)=p\qquad\text{for every complex polynomial }p,
$$

where $p$ stands for its $\mu_v$-almost-everywhere class. It satisfies $U_vv=1$, $U_vT=M_tU_v$ and $U_vE(B)=M_{\mathbf 1_B}U_v$ for every Borel set $B$. Here $M_g$ is multiplication by $g$; the variable $t$ is essentially bounded for $\mu_v$, which is carried by $[-\|T\|,\|T\|]$.

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral theorem for unbounded self-adjoint operators, and trace-class operators](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections are needed here, in the bounded case.
- [Multiplication by an essentially bounded function on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): use $p=2$ on the real line, with $\mathbb C$ as a real normed target; the scalar measure is finite, in particular finite on compact sets.
- [Stone–Weierstrass for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): on $K$ the complex polynomials contain constants, separate points and are closed under conjugation.

## Expansion

- Prove that $\|p(T)v\|^2=\int|p|^2\,d\mu_v$ for every complex polynomial $p$, so that $p(T)v\mapsto p$ is a well-defined isometry from the dense polynomial orbit of $v$ into $L^2(\mathbb R,\mu_v)$.
- Prove that the polynomials are dense in $L^2(\mathbb R,\mu_v)$: the finite measure $\mu_v$ is carried by the compact interval $K=[-\|T\|,\|T\|]$; approximate a square-integrable function first by a smooth compactly supported function $g$, then $g$ uniformly on $K$ by polynomials, the $L^2(\mu_v)$ error of the second step being at most $\sqrt{\mu_v(K)}$ times the uniform error. The isometry therefore extends to a unitary, and its values on the dense orbit make it unique.
- Prove that $\langle p(T)v,Tq(T)v\rangle=\int\overline p\,t\,q\,d\mu_v$ and $\langle p(T)v,E(B)q(T)v\rangle=\int_B\overline p\,q\,d\mu_v$ for all complex polynomials $p,q$ and Borel sets $B$, so that the bounded operators $U_vT$ and $M_tU_v$, and $U_vE(B)$ and $M_{\mathbf 1_B}U_v$, agree on the dense polynomial orbit.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009; §3.1, (3.31)–(3.34), pp. 92–93: the unitary from the closed subspace of vectors $f(T)v$, with $f$ Borel and square-integrable for $\mu_v$, onto $L^2(\mathbb R,\mu_v)$, sending $f(T)v$ to $f$ and carrying $f(T)$ to multiplication by $f$; Teschl calls $v$ cyclic when that subspace is $H$, which holds for a cyclic vector in the sense above.
