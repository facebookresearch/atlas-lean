# Canonical slit representatives give a flabby hyperfunction sheaf

For open $I\subseteq\mathbb R$, put $W=\mathbb C\setminus\mathbb R$ and $U_I=\mathbb C\setminus(\mathbb R\setminus I)$. Write $\mathcal O$ for holomorphic functions. Use the canonical neighborhood $U_I$ to write real-line hyperfunctions as

$$
\mathcal B(I)=\mathcal O(W)/\mathcal O(U_I),
$$

where the denominator denotes restrictions to $W$. For open $J\subseteq I$ the map $\rho_{I,J}$ keeps the same representative on $W$ and takes its class modulo $\mathcal O(U_J)$. These restrictions commute with $D[F]=[F']$.

With these maps $\mathcal B$ is a flabby sheaf of complex vector spaces on $\mathbb R$. More explicitly, let $(I_\alpha)_{\alpha\in A}$ be any open cover of $I$.

1. **Locality.** If $f\in\mathcal B(I)$ restricts to zero on every $I_\alpha$, then $f=0$.
2. **Gluing.** Given $f_\alpha\in\mathcal B(I_\alpha)$ whose restrictions agree on every $I_\alpha\cap I_\beta$, there is a unique $f\in\mathcal B(I)$ with $\rho_{I,I_\alpha}f=f_\alpha$ for all $\alpha$.
3. **Flabbiness.** For every open $J\subseteq I$, the map $\rho_{I,J}:\mathcal B(I)\to\mathcal B(J)$ is surjective. In particular every section on $J$ extends to the whole real line.

The cover need not be finite or locally finite. The empty cover of $\varnothing$ gives the unique section of $\mathcal B(\varnothing)=0$.

## Depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md)
- [Restriction and the derivative sequence for real-line hyperfunctions](restriction-and-the-derivative-sequence-for-real-line-hyperfunctions.md): the presheaf and its derivative.
- [The sheaf condition for presheaves on a space](../../../Topology/sheaves-on-spaces/sheaf-condition-and-gluing-of-sections/the-sheaf-condition-for-presheaves-on-a-space.md)

## Proof depends on

- [The additive Cousin problem on an open subset of the plane](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/additive-cousin-problem-on-a-plane-open-set.md): for arbitrary covers.
- [Equality of continuous maps on a dense set](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [Sheaves in concrete categories glue compatible sections uniquely](../../../Topology/sheaves-on-spaces/sheaf-condition-and-gluing-of-sections/sheaves-in-concrete-categories-glue-compatible-s.md)

## Expansion

Identify the overlap data on the slit neighborhoods, including when two real open sets are disjoint. Distinguish extending a quotient class from continuing a holomorphic function across the real axis.

## Related topics

- [Runge's theorem](../../approximation-theory/runge.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)
- [The barred derivative equation on a disc](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/exists-cont-diff-bar-deriv-eq-on-ball.md)

## Sources

The sheaf and extension assertions are derived here. The references concern real-line hyperfunctions and the additive Cousin problem, respectively.

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (not read; unverified).
- Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland Mathematical Library 7, North-Holland, 1990, §1.4 (not read; unverified).
