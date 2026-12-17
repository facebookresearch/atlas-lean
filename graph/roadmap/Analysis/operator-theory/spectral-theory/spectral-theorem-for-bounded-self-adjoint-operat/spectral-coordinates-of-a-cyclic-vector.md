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

None.

## Expansion

- Prove that $\|g(T)v\|^2=\int|g|^2\,d\mu_v$ for every continuous function $g$ on $\sigma(T)$, so that $g\mapsto g(T)v$ extends uniquely from the continuous functions to a linear isometry $\psi$ from $L^2(\mu_v)$ into $H$ (Paulin, 2018–19, correction of Exercise E.52(2)(a), pp. 191–192).
- Prove that the image of $\psi$ is closed and contains $T^nv$ for every $n\ge0$, so that $\psi$ is onto when $v$ is cyclic (Paulin, 2018–19, correction of Exercise E.52(2)(b), p. 192).
- Prove that $\psi^{-1}T\psi g=tg$ for every continuous function $g$ on $\sigma(T)$ (Paulin, 2018–19, correction of Exercise E.52(2)(b), p. 192).
- Prove that $\langle p(T)v,E(B)q(T)v\rangle=\int_B\overline p\,q\,d\mu_v$ for all complex polynomials $p,q$ and Borel sets $B$ (Teschl, 2009, §3.1, (3.22), p. 91).

## Sources

- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19 (SHA-256 b0bebd7d94d79e9928cc07efa637a8731f253f568b40072b0e0bee9dadd6beea), read; §1.7, p. 67, the definitions of the spectral measure of a vector and of a cyclic vector (the smallest closed subspace containing the $T^nv$ is $H$), and the correction of Exercise E.52(2), pp. 191–192: the isometry $\psi$ and, for a cyclic vector, its surjectivity and the conjugation of $T$ to multiplication by the variable.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009; §3.1, (3.22), p. 91, for the matrix elements of the spectral projections; (3.31)–(3.34), pp. 92–93, give the same unitary on the subspace of vectors $f(T)v$ with $f$ Borel and square-integrable for $\mu_v$.
