# The classical Toeplitz extension

Let $H=\ell^2(\mathbb N_0,\mathbb C)$, with standard orthonormal basis $(e_n)_{n\geq 0}$, and let $S e_n=e_{n+1}$ be the forward unilateral shift. Let $\mathcal T=C^*(S)\subseteq B(H)$ be the unital norm-closed star algebra it generates, let $\mathcal K(H)$ be the compact operators, and let $\mathbb T=\{\lambda\in\mathbb C:|\lambda|=1\}$. There is a short exact sequence of complex C*-algebras

$$
0\longrightarrow\mathcal K(H)\xrightarrow{\;\mathrm{incl}\;}\mathcal T\xrightarrow{\;\sigma\;} C(\mathbb T,\mathbb C)\longrightarrow 0.
$$

Here the first map is inclusion of the full compact ideal on $H$. The symbol map $\sigma$ is the unique unital star homomorphism with $\sigma(S)(\lambda)=\lambda$, not $\bar\lambda$. Under $e_n\leftrightarrow z^n$ on the Hardy space, $S$ is multiplication by the circle coordinate $z$.

## Depends on

- [The unilateral shift operator](../../operator-theory/shift-toeplitz-hankel/unilateral-shift/shift-clm.md)
- [The compact operators form a closed star ideal](../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md)
- [Normalized C*-algebra extension](../../not-yet-classified/basic/cstar-extension.md)

## Proof sketch

Since $S^*S=1$, while $1-SS^*$ is the projection onto $\mathbb C e_0$, the operators $S^i(1-SS^*)(S^*)^j$ are the matrix units $e_j\mapsto e_i$ and annihilate the other basis vectors. Their linear span is norm dense in $\mathcal K(H)$: finite-rank operators are dense there, and the two vectors in each rank-one operator can be approximated by finitely supported vectors. Thus the full compact ideal is contained in $\mathcal T$.

Let $q:B(H)\to B(H)/\mathcal K(H)$ be the Calkin quotient and put $u=q(S)$. Then $u$ is unitary, and the kernel of $q|_{\mathcal T}$ is exactly $\mathcal K(H)$. The induced map from $\mathcal T/\mathcal K(H)$ into the Calkin algebra is isometric: both quotient norms take the infimum over the same compact operators. Its image is therefore closed, and it equals $C^*(u)$ by density of star polynomials in $S$ and $u$. The compact-parametrix criterion, using the surjectivity of $q$ to lift a putative inverse, identifies the spectrum of $u$ in the Calkin algebra with the essential spectrum of $S$, namely $\mathbb T$. Spectral permanence gives the same spectrum in $C^*(u)$. The unital continuous functional calculus then identifies $C(\mathbb T,\mathbb C)$ with $C^*(u)$ by sending the circle coordinate to $u$. Composing $q|_{\mathcal T}$ with the inverse of that identification gives the asserted symbol map. Its value on $S$ determines it by density of the star polynomials in $S$.

## Proof depends on

- [The adjoint of the unilateral shift](../../operator-theory/shift-toeplitz-hankel/unilateral-shift/adjoint-shift-clm.md)
- [Compact operators are the norm closure of finite-rank operators](../../not-yet-classified/finite-rank-closure/compact-operator-eq-topological-closure.md)
- [The Calkin algebra](../../not-yet-classified/calkin/calkin-algebra.md)
- [Zero Calkin class characterizes compactness](../../not-yet-classified/calkin/class-star-map-eq-zero-iff.md)
- [The Calkin quotient map is surjective](../../not-yet-classified/calkin/class-star-map-surjective.md)
- [Atkinson's compact-parametrix characterization](../../operator-theory/compact-and-fredholm/atkinson-compact-parametrix.md)
- [The essential spectrum of the unilateral shift is the unit circle](../../operator-theory/shift-toeplitz-hankel/unilateral-shift/essential-spectrum-shift-clm.md)
- [Spectral permanence for closed unital star-subalgebras](../spectra-of-elements-in-c-algebras/cstar-spectral-permanence.md)

## Expansion

Supply the unital complex continuous functional calculus for a normal generator in its generated unital C*-algebra, including the identification that sends the coordinate function to the generator. Here it must apply to the Calkin class $q(S)$ with its full circle spectrum. Neither the calculus for holomorphic functions nor nonunital naturality supplies this identification.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, MSRI Publications 5, Cambridge University Press, 1998, [corrected author copy](https://bruceblackadar.com/Mathematics/book6.pdf), §9.4.2(a), printed p. 68: the defect projection, the compact ideal, and the classical short exact sequence.
- Bruce Blackadar, *Operator Algebras*, Encyclopaedia of Mathematical Sciences 122, Springer, 2006, [corrected author copy](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.2.4.3(ii) for the forward shift and Hardy coordinate convention, II.2.3.1 for the unital normal functional calculus, and II.8.3.2(v), printed p. 170, for the matrix units and the quotient by the compacts.
- The mathlib Community, *mathlib4*, [unital functional calculus and the image of the coordinate function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L112-L125).
