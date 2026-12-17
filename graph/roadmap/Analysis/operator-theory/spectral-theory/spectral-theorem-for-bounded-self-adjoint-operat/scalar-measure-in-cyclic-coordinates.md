# Scalar spectral measure of a vector in cyclic coordinates

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$, with spectral projections $E(B)$ for Borel sets $B\subseteq\mathbb R$. A vector $v$ is cyclic if the polynomial multiples $p(T)v$, $p\in\mathbb C[t]$, are dense in $H$, and the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$. Let $v$ be cyclic, with [spectral coordinates](spectral-coordinates-of-a-cyclic-vector.md) $U_v:H\to L^2(\mathbb R,\mu_v)$. For $w\in H$ put $h=U_vw$. Then

$$
\mu_w(B)=\int_B|h|^2\,d\mu_v\qquad\text{for every Borel set }B\subseteq\mathbb R .
$$

Here $h$ need only be square-integrable.

## Depends on

- [Spectral coordinates of a cyclic vector](spectral-coordinates-of-a-cyclic-vector.md)
- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral theorem for unbounded self-adjoint operators, and trace-class operators](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections and the functional calculus they define are needed here, in the bounded case.

## Proof depends on

None.

## Expansion

- Prove that $H_v=\{f(T)v:f\in L^2(\mu_v)\}$, where $f(T)$ is the Borel functional calculus of $T$, is closed and that $f(T)v\mapsto f$ is a unitary operator from $H_v$ onto $L^2(\mathbb R,\mu_v)$ (Teschl, 2009, §3.1, (3.31)–(3.33), pp. 92–93).
- Prove that $p(T)$ is the functional calculus of $p$ for every complex polynomial $p$, so that $H_v$ contains every $p(T)v$ (stated without proof in Teschl, 2009, §3.1, (3.56), p. 98).
- Prove that $d\mu_{h(T)v}=|h|^2\,d\mu_v$ for every Borel function $h$ that is square-integrable for $\mu_v$ (stated without proof in Teschl, 2009, §3.1, p. 93).

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009; §3.1, (3.31)–(3.33), pp. 92–93, and p. 93, where the density formula is asserted for vectors $f(T)v$; (3.56), p. 98, where a polynomial in $T$ is identified with its functional calculus.
- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19 (SHA-256 b0bebd7d94d79e9928cc07efa637a8731f253f568b40072b0e0bee9dadd6beea), read; §1.7, Proposition 1.55(b) and its proof, p. 68: the formula for vectors $g(T)v$ with $g$ bounded and Borel; the page allows every vector $w$, that is, every square-integrable $h$, which goes beyond the proposition.
