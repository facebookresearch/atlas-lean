# Lifting one positive generator up to homotopy

Let $r:A'\to A$ be a cochain-algebra map. Suppose a map to $A'$ and a homotopy between its composite with $r$ and a fixed map to $A$ have already been built on earlier source generators. For a new generator $v$ of degree $n\geq1$, write $ds_v=v^1-v^0-p_v$. Put $c=g(dv)$ and $K=f(v)-H(p_v)$. Then $dc=0$ and $dK=r(c)$. If $H^{n+1}(r)$ is injective and $H^n(r)$ is surjective, there are $b\in A'^n$ and $h\in A^{n-1}$ with

$$
db=c,\qquad dh=K-r(b).
$$

Sending $v$ to $b$ and $s_v$ to $h$ extends both the lifted map and the homotopy by one generator.

## Proof sketch

The earlier maps commute with the differentials and $dp_v=dv^1-dv^0$. Therefore $dK=f(dv)-H(dp_v)=r(g(dv))$. Injectivity in degree $n+1$ makes $c$ a boundary, so choose $b_0$ with $db_0=c$. The difference $K-r(b_0)$ is a cocycle. Surjectivity in degree $n$ supplies a closed $z$ whose image represents that difference; set $b=b_0+z$ and choose a primitive $h$ of the remaining difference. The two displayed equations are exactly the new map and cylinder differential equations. Their algebra extensions follow from the free-generator mapping property, including the degree-zero suspension when $n=1$. Apply the free-generator mapping property to the receiving algebra’s nonnegative subalgebra, then include it into the full receiving algebra; cohomology and kernel calculations retain the full integer-graded complex.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)
- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [The inductive cylinder extension step](../cylinders-and-contractible-pairs/cylinder-extension-step.md)
- [Maps from a free graded-commutative algebra](../algebra-and-generators/free-graded-algebra-map-extension.md)
- [The nonnegative part of an integer-graded cochain algebra](../algebra-and-generators/nonnegative-cochain-subalgebra.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.5 and proof pp284–285, untwisted relative obstruction equations.
