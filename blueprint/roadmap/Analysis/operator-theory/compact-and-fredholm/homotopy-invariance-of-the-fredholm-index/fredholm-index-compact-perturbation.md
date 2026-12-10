# Compact perturbations preserve the Fredholm index

Let $H$ be a complex Hilbert space, let $T:H\to H$ be bounded and Fredholm, and let $K:H\to H$ be bounded and compact. Then $T+K$ is Fredholm and $\operatorname{ind}(T+K)=\operatorname{ind}T$, where the index is the dimension of the kernel minus the dimension of the cokernel. No self-adjointness assumption is needed.

## Depends on

- [The compact endomorphism ideal](../../../not-yet-classified/calkin/compact-endomorphism-ideal.md)

## Proof sketch

Choose a bounded two-sided parametrix $P$ for $T$ modulo the compact operators. For each real $t\in[0,1]$, the two errors for the same $P$ at $T+tK$ are $PT-I+tPK$ and $TP-I+tKP$. They are compact because the compact endomorphisms are a two-sided ideal. Atkinson's characterization therefore keeps the entire segment Fredholm. The segment is continuous in the operator norm: its values at $s$ and $t$ differ in norm by $|s-t|\|K\|$. The index is locally constant on the Fredholm locus, so the interval's connectedness makes the index constant on this segment.

## Proof depends on

- [Atkinson's compact-parametrix characterization](../atkinson-compact-parametrix.md)
- [Fredholm index is constant along a path continuous on the unit interval](index-eq-of-continuous-on-icc.md)

## Expansion

For an arbitrary compact bounded $K$, use the same two-sided parametrix for every member of the segment $T+tK$. Supply the Fredholm witnesses at every parameter to the interval homotopy theorem and obtain the endpoint equality. Finite-dimensional range of $K$ is not required.

## Sources

- Bruce Blackadar, *Operator Algebras*, Encyclopaedia of Mathematical Sciences 122, Springer, 2006, [corrected author copy](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.8.3.1, p. 39, for the index convention; I.8.3.6–7, p. 40, for Atkinson's theorem and compact stability of Fredholmness; I.8.3.8(ii)–(iii), p. 41, for norm-local constancy, compact index invariance, and the segment proof.
