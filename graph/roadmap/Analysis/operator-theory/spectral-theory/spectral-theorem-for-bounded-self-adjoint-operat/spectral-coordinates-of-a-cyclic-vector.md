# Spectral coordinates of a cyclic vector

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$, with spectral projections $E(B)$ for Borel sets $B\subseteq\mathbb R$. A vector $v$ is cyclic if the polynomial multiples $p(T)v$, $p\in\mathbb C[t]$, are dense in $H$, and the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$. Let $v$ be cyclic. Then there is exactly one unitary map $U_v:H\to L^2(\mathbb R,\mu_v)$ such that

$$
U_v\bigl(p(T)v\bigr)=p\qquad\text{for every complex polynomial }p,
$$

where $p$ stands for its $\mu_v$-almost-everywhere class. It satisfies $U_vv=1$, $U_vT=M_tU_v$ and $U_vE(B)=M_{\mathbf 1_B}U_v$ for every Borel set $B$. Here $M_g$ is multiplication by $g$; the variable $t$ is essentially bounded for $\mu_v$, which is carried by $[-\|T\|,\|T\|]$.

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral theorem for unbounded self-adjoint operators, and trace-class operators](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections and the functional calculus they define are needed here, in the bounded case.
- [Multiplication by an essentially bounded function on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

None.

## Expansion

- Prove that the subspace $H_v=\{f(T)v:f\in L^2(\mu_v)\}$, where $f(T)$ is the Borel functional calculus of $T$, is closed (Teschl, 2009, §3.1, (3.31), p. 92).
- Prove that $p(T)$ is the functional calculus of $p$ for every complex polynomial $p$, so that $p(T)v\in H_v$ (stated without proof in Teschl, 2009, §3.1, (3.56), p. 98).
- Prove that $f(T)v\mapsto f$ is a unitary operator from $H_v$ onto $L^2(\mathbb R,\mu_v)$ that carries $f(T)$ to multiplication by $f$ for every bounded Borel function $f$ (Teschl, 2009, §3.1, (3.33)–(3.34), p. 93).
- Prove that for an unbounded Borel function $f$ this unitary maps the vectors of $H_v$ in the domain of $f(T)$ onto the domain of multiplication by $f$ and still carries $f(T)$ to multiplication by $f$ (stated without proof in Teschl, 2009, §3.1, p. 93).

## Sources

- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19 (SHA-256 b0bebd7d94d79e9928cc07efa637a8731f253f568b40072b0e0bee9dadd6beea), read; §1.7, pp. 67–68, the definitions of the spectral measure of a vector and of a cyclic vector (the smallest closed subspace containing the $T^nv$ is $H$), and the correction of Exercise E.52(2), pp. 191–192, a written proof, for a separable infinite-dimensional $H$, of the coordinates without the clause on $E(B)$: the isometry on continuous functions and, for a cyclic vector, its surjectivity and the conjugation of $T$ to multiplication by the variable.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009; §3.1, (3.31)–(3.34), pp. 92–93: the closed subspace of vectors $f(T)v$ with $f$ Borel and square-integrable for $\mu_v$, and the unitary onto $L^2(\mathbb R,\mu_v)$ carrying $f(T)$ to multiplication by $f$, asserted for unbounded $f$ on p. 93; (3.56), p. 98, where a polynomial in $T$ is identified with its functional calculus; Teschl calls $v$ cyclic when that subspace is $H$.
