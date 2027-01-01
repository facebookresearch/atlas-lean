# Exceptional intersection of a section at a closed point

Let $S=\operatorname{Spec}\mathcal O_K$ for a number field $K$. Let $f:V\to U$ be the blow-up of a regular arithmetic surface over $S$ at a closed point $z$ above $\mathfrak p\in S$, with exceptional divisor $E$. Suppose the generic curve has genus at least one. Let $Q:S\to V$ be a section, $P=f\circ Q$, and let $\overline L$ be an admissible Hermitian line bundle on $U$. Equip $\mathcal O_V(E)$ with the metric in which its canonical section has norm one on every complex fibre. With the unnormalized Arakelov pairing one has

$$
(Q,f^*\overline L\otimes\overline{\mathcal O_V(E)})-(P,\overline L)
=(Q,E)_{\mathrm{fin}}=
\begin{cases}
\log\#\kappa(\mathfrak p)&\text{if }P(\mathfrak p)=z,\\
0&\text{otherwise}.
\end{cases}
$$

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- [Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov intersection pairing on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md).
- The blow-up of the ideal $I_z$ is the relative Proj of the graded algebra of its powers. The inverse image of the centre is the effective Cartier divisor $E$, with $I_z\mathcal O_V=\mathcal O_V(-E)$.
- A section $Q$ is a right inverse to the structural map to $S$. The pairing with a metrized line bundle is the arithmetic degree of its pullback along the section, without division by $[K:\mathbb Q]$.

## Proof depends on

- [Invariance of the Arakelov pairing under linear equivalence](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- Pullback respects composition, tensor products and the pulled-back metrics. Arithmetic degrees add under tensor product.
- For an effective vertical Cartier divisor the local length of its pullback to a section is the intersection multiplicity there. A canonical section of norm one contributes zero at infinity.
- A section of a separated morphism is a closed immersion. At its image point it induces a surjection of local rings with the same residue field.

## Expansion

Check the finite-place weights against the source. Restrict the ideal of the centre along $P$. If the section passes through $z$, the maximal ideal maps onto the maximal ideal of the base discrete valuation ring. Otherwise the ideal restricts to the unit ideal. Relate this calculation to $Q^*E$ and use functoriality to cancel the contribution of $\overline L$.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra & Number Theory 8 (2014), 89–140, for the comparison of regular models.
