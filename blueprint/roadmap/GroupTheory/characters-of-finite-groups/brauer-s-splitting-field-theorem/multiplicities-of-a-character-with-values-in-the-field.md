# Multiplicities of a character with values in the field

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Let $U$ be the irreducible representation of $G$ over $K$ with $e_\chi U = U$
([The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)).
Then there is a natural number $m$ with $\dim_K U = m \, \chi(1)$ such that the complex base change $\mathbb{C} \otimes_K U$ is isomorphic to
$V_\chi^m$, and for every finite-dimensional representation $W$ of $G$ over $K$ the multiplicity
$$\langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle = \frac{1}{|G|} \sum_{g \in G} \chi(g^{-1})\, \chi_{\mathbb{C} \otimes_K W}(g)$$
is $m \cdot k$ for a natural number $k$ (the number of summands isomorphic to $U$ in a decomposition of $W$ into irreducible
representations).

Proof. By [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md), $e_\chi$ acts as the identity on
$\mathbb{C} \otimes_K U$, which is therefore $\chi$-isotypic, so isomorphic to $V_\chi^m$, and comparing dimensions gives $\dim_K U = m \, \chi(1)$.
The image $e_\chi W$ is a subrepresentation on which $e_\chi$ acts as the identity, so every irreducible subrepresentation of it is
isomorphic to $U$ by [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md),
and $e_\chi W \cong U^k$ (Maschke), of dimension $k \dim_K U$. As $e_\chi$ is idempotent, its trace on $W$ is $\dim_K e_\chi W$; the trace of its base
change, the isotypic projection, is $\chi(1) \langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle$. So $\chi(1) \langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle = k \, m \, \chi(1)$.

## Depends on

- [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)

## Proof depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)
- [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)

## Sources

- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (9.21) and
  (10.1)–(10.3) (cited, not read).
