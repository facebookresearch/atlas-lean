# Multiplicities of a character with values in the field

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Let $U$ be the irreducible representation of $G$ over $K$ with $e_\chi U = U$
([The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)).
Then the complex base change $\mathbb{C} \otimes_K U$ is isomorphic to $V_\chi^m$ with $m = \dim_K U / \chi(1)$, and for every
finite-dimensional representation $W$ of $G$ over $K$,
$$\langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle = m \cdot [W : U],$$
where $[W : U]$ is the number of summands isomorphic to $U$ in a decomposition of $W$ into irreducible representations.

Proof. By [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md), $e_\chi$ acts as the identity on
$\mathbb{C} \otimes_K U$, which is therefore $\chi$-isotypic, of dimension $\dim_K U$. Decompose $W$ into irreducible summands (Maschke);
the base change of a summand not isomorphic to $U$ is killed by $e_\chi$, so has no constituent $\chi$.

## Depends on

- [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)

## Proof depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)
- [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)

## Sources

- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (9.21) and
  (10.1)–(10.3) (cited, not read).
