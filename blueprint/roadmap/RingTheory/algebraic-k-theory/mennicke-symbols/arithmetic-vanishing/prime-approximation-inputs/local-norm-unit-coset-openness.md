# Local norm groups give open unit cosets

For a non-archimedean local field $K$ of characteristic zero and a finite abelian extension $L/K$, put $N=\operatorname{Nm}_{L/K}(L^\times)$. Then $N\cap\mathcal O_K^\times$ is an open finite-index subgroup of $\mathcal O_K^\times$. For $u\in\mathcal O_K^\times$, its coset $u(N\cap\mathcal O_K^\times)$ equals $uN\cap\mathcal O_K^\times$.

## Proof sketch

Local reciprocity identifies $N$ with the kernel of the continuous map $K^\times\to\operatorname{Gal}(L/K)$, whose finite target is discrete. Therefore $N$ is open and finite-index. Intersecting with the open integral-unit subgroup gives an open subgroup, and its quotient injects into $K^\times/N$, so its index is finite. The coset identity uses that $u$ is a unit. No finite index in $K^\times$ is asserted for $N\cap\mathcal O_K^\times$.

## Depends on



## Proof depends on

- [Local class field theory: the local Artin map](../../../../../NumberTheory/p-adic-numbers/local-class-field-theory.md)
- [The local integral units are open](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/is-open-local-integral-unit-subgroup.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.13), printed p.85, continuous finite-extension local reciprocity, specialized to its norm kernel; the intersection and coset proof is explicit.
