# The cohomology sequence of a based CW cofiber at a fixed spectrum

Let $i:A\hookrightarrow X$ be the inclusion of a based CW subcomplex, with common basepoint a zero-cell. Let $CA$ denote the reduced cone and put $C_i=X\cup_A CA$. Write $j:X\to C_i$ for the inclusion and $\partial:C_i\to\Sigma A$ for the collapse of $X$, using $C_i/X=CA/A=\Sigma A$.

Fix a spectrum $E$ and use its reduced cohomology theory $\widetilde E^n$ in each integer degree $n$. There is a long exact sequence of abelian groups, contravariantly natural in the based CW pair:

$$
\cdots\to\widetilde E^{n-1}(A)\xrightarrow{\delta^{n-1}}
\widetilde E^n(C_i)\xrightarrow{j^*}\widetilde E^n(X)\xrightarrow{i^*}
\widetilde E^n(A)\xrightarrow{\delta^n}\widetilde E^{n+1}(C_i)\to\cdots.
$$

With $\sigma_A^n:\widetilde E^n(A)\xrightarrow{\cong}\widetilde E^{n+1}(\Sigma A)$ the suspension isomorphism, the connecting map is $\delta^n=\partial^*\circ\sigma_A^n$. The groups are contravariant in the spaces; the boundary raises the cohomological degree while the representing spectrum stays fixed.

## Proof sketch

In the reduced Puppe sequence, the first three maps are $i$, $j$ and $\partial$. Collapsing the cone on $X$ gives a based homotopy equivalence from the mapping cone of $j$ to $\Sigma A$; its composite with the inclusion of $C_i$ is the collapse of $X$ above. The next stage represents $\Sigma X$ in the based homotopy category. Iteration gives the suspended copies of the same three maps in that category, not strict identities between the iterated mapping-cone models. These are the based mapping-cone identifications in Hatcher's proof of Theorem 4.58; no inverse to $C_i\to X/A$ is chosen.

Choose $m\geq\max(2,-n)$ in a sequential $\Omega$-spectrum representing $E$. Apply based homotopy classes into the single space $E_{m+n}$ to the $m$-fold suspended Puppe sequence. Precomposition reverses the arrows and gives exactness: for each mapping-cone stage, a map whose restriction to the attached subspace is based nullhomotopic extends over its reduced cone. In the segment landing in $[\Sigma^m C_i,E_{m+n}]_*$, the preceding term $[\Sigma^{m+1}A,E_{m+n}]_*$ represents $\widetilde E^{n-1}(A)$ at level $m+1$. Precomposition by $\Sigma^m\partial$ therefore gives the displayed connecting map after the suspension identification. Using the next degree gives exactness at $\widetilde E^n(A)$ as well. The suspension-loop adjunction is natural in the based maps, so these computations are compatible with change of spectrum level and with maps of pairs.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md)
- [The reduced cohomology theory of a spectrum](spectrum-cohomology.md)
- [Exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md)
- [Smash product of based spaces](smash-product-of-based-spaces.md)

## Expansion

- Construct the based cone collapse and its successive Puppe identifications, checking the induced maps in based homotopy classes.
- Check that precomposition at each spectrum level commutes with the structure equivalences and realizes the suspension isomorphism followed by pullback along the collapse.
- Prove naturality for based maps of CW pairs using their induced cone maps and the naturality of suspension.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §4.3, Theorem 4.58 and its proof, printed pp. 397–399, especially the reduced Puppe sequence (2), the reversed sequence (3), and the degree-shift diagram on p. 399.
