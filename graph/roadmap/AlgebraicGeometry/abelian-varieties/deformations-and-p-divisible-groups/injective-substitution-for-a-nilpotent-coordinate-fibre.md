# Injective substitution for a nilpotent coordinate fibre

Let $R$ be any commutative ring, $d\ge1$, $S=R[[T_1,\ldots,T_d]]$ and $f_1,\ldots,f_d\in(T_1,\ldots,T_d)$. If every $T_i$ is nilpotent modulo $(f_1,\ldots,f_d)$, the substitution

$$
R[[U_1,\ldots,U_d]]\longrightarrow S,\qquad U_i\longmapsto f_i
$$

is injective. No Noetherian assumption is made on $R$.

## Depends on

- Formal series are indexed by tuples of nonnegative integers. The zero constant terms make substitution well defined coefficient by coefficient.
- Nilpotence modulo an ideal means that some positive power belongs to the ideal.

## Proof depends on

- The adjugate identity $\operatorname{adj}(B)B=(\det B)1$ and multiplicativity of determinants.
- [Regular sequence on a module](../../../RingTheory/local-rings/regular-sequence.md). Over a nonzero coefficient ring, positive powers of distinct series variables form a regular sequence by coefficient comparison.
- [Koszul complex of a finite family](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/koszul-complexes-of-finite-families/family-complex.md). A matrix expressing one column of elements in terms of another induces a chain map from the first complex to the second by exterior powers of the transpose.
- [Regular sequences have exact Koszul complexes in positive degrees](../../../RingTheory/local-rings/depth-and-regular-sequences/koszul-regular-iff-regular.md), using only the implication valid over an arbitrary ring.
- Two chain maps of free resolutions lifting the same module map are chain homotopic.

## Expansion

Check the coordinate condition in the formal group application against the source. For a least-total-degree term $aU^\alpha$ in a putative nonzero relation, reduce modulo the ideal of the $f_i^{\alpha_i+1}$. Express the column of sufficiently large powers $T_i^b$ in terms of these powers of $f_i$. Compare the resulting expression of $T_i^b$ in terms of the variables with the diagonal one on top Koszul degree. Treat the zero ring separately.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, Bielefeld lecture notes, 2011, for the formal group setting. The determinant argument here concerns general substitutions.
