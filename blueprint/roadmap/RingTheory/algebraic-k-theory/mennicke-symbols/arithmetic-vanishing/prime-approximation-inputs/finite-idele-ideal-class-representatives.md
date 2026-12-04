# Ideal classes give finitely many finite-idele coset representatives

There are finite ideles $t_1,\ldots,t_h$ such that every finite idele $x$ satisfies $a x\in t_iU_f$ for some $a\in F^\times$ and some $i$.

## Proof sketch

Choose one fractional ideal from each of the finitely many ideal classes and a finite idele above it by surjectivity of $\Phi$. The quotient of $\Phi(x)$ by the chosen representative has trivial class, so the fractional-ideal principal-class criterion makes it $aA$ for some $a\in F^\times$. Multiply $x$ by the inverse principal idele of $a$. The resulting quotient by $t_i$ has trivial ideal and thus lies in $U_f$.

## Depends on

- [Fractional ideal of a finite idele](finite-idele-fractional-ideal-map.md)

## Proof depends on

- [The class group of a number field is finite](../../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/class-group-finite.md)
- [Finite ideles modulo integral units give fractional ideals](finite-idele-ideal-exactness.md)
- [A principal idele gives the principal fractional ideal](principal-idele-ideal-compatibility.md)
- [A trivial fractional-ideal class is principal](trivial-fractional-ideal-class-principal-criterion.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Class-number part of(A.4), printed p.82; explicit finite ideal-class reduction for the compactness proof.
