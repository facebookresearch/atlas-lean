# Supplementary relations of a QSQ template

Consider an adorned Datalog rule $r$ with head $R^\gamma(\bar h)$ and ordered body
$A_1,\ldots,A_n$. Write $V$ for the set of variables of $\bar h$, $B$ for the variables
in its bound positions and $V_j$ for the variables of $A_j$.

The query-subquery (QSQ) **template** of $r$ is a sequence of relation schemas
$S^r_0,\ldots,S^r_n$. The attributes of $S^r_j$ are the variables in $X_j$, where

$$
X_0=B,\qquad X_n=V,\qquad
X_j=\left(B\cup\bigcup_{k=1}^j V_k\right)\cap
\left(V\cup\bigcup_{k=j+1}^n V_k\right)\quad(0<j<n).
$$

Each tuple assigns one value per attribute, even if the variable occurs several times.
Use a fixed order of the attributes of each schema when writing a tuple by position.
For an empty body the head is ground by safety, so the sole schema has no attributes.

## Depends on

- [Adorned Datalog queries](adorned-datalog-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, Definition 12.1.1 (p. 276) and §13.2 (pp. 319–321, Fig. 13.2).
