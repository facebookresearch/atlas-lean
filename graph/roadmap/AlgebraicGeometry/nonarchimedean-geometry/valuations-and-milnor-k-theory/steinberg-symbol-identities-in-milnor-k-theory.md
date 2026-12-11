# Steinberg symbol identities and graded-commutativity of $K_*^M(F)$

In the Milnor $K$-ring $K_*^M(F)$ of any field $F$, symbols satisfy $\{a, -a\} = 0$, $\{a, a\} = \{a, -1\}$, and graded-commutativity $\alpha \cdot \beta = (-1)^{mn} \beta \cdot \alpha$.

Let $F$ be a field and let $K_*^M(F) = \bigoplus_{n \ge 0} K_n^M(F)$ be its Milnor $K$-ring.

1. (**Opposite-element annihilation.**) For every $a \in F^\times$, $\{a, -a\} = 0$ in $K_2^M(F)$ (verified directly for $a = 1$, and for $a \neq 1$ from $-a = (1 - a)/(1 - a^{-1})$).
2. (**Diagonal identity.**) For every $a \in F^\times$, $\{a, a\} = \{a, -1\}$ in $K_2^M(F)$ (hence $2\{a, a\} = 0$).
3. (**Skew-symmetry and graded-commutativity.**) For all $a, b \in F^\times$, $\{a, b\} = -\{b, a\}$ in $K_2^M(F)$; consequently, for all $\alpha \in K_m^M(F)$ and $\beta \in K_n^M(F)$,

$$\alpha \cdot \beta = (-1)^{mn} \beta \cdot \alpha \qquad \text{in } K_{m+n}^M(F).$$

4. (**Dependent slots.**) For $a_1, \dots, a_n \in F^\times$, if $a_i + a_j = 0$ or $a_i + a_j = 1$ for some $i \neq j$, then $\{a_1, \dots, a_n\} = 0$ in $K_n^M(F)$.

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)

## Proof depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)

## Sources

- John Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970), 318–344 ([doi:10.1007/BF01425486](https://doi.org/10.1007/BF01425486)), Lemma 1.1–1.3, pp. 320–321.
- Philippe Gille and Tamás Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Cambridge Studies in Advanced Mathematics 165, Cambridge University Press, 2017 ([doi:10.1017/9781316661277](https://doi.org/10.1017/9781316661277)), Section 7.1, Lemma 7.1.2, pp. 211–212.
