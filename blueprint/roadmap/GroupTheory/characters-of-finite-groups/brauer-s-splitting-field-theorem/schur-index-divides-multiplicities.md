# Multiplicities of a character with values in the field are multiples of one integer

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Then there are an irreducible representation $U$ of $G$ over $K$ and an integer $m \ge 1$ such that the complex base change
$\mathbb{C} \otimes_K U$ ([Base change of a representation](base-change-of-a-representation.md)) is isomorphic to $V_\chi^m$, and $m$
divides the multiplicity $\langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle$ of $\chi$ in $\mathbb{C} \otimes_K W$ for every finite-dimensional
representation $W$ of $G$ over $K$. The integer $m$ is the Schur index of $\chi$ over $K$.

Proof. Take $U$ as in
[The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md); by
[Multiplicities of a character with values in the field](multiplicities-of-a-character-with-values-in-the-field.md),
$\mathbb{C} \otimes_K U \cong V_\chi^m$ and every multiplicity is $m \cdot [W : U]$.

Remark. Without the assumption that $\chi$ takes values in $\varphi(K)$, the same holds with $\chi$ replaced by the sum of its distinct
conjugates over $K$: the endomorphism ring of the irreducible representation $U$ over $K$ containing $\chi$ is a division algebra $D$
with center $K(\chi)$, and $\dim_{K(\chi)} D = m^2$ by the theorem that the dimension of a central simple algebra is a square.

## Depends on

- [Base change of a representation](base-change-of-a-representation.md)

## Proof depends on

- [The simple component of a character with values in the field](the-simple-component-of-a-character-with-values-in-the-field.md)
- [Multiplicities of a character with values in the field](multiplicities-of-a-character-with-values-in-the-field.md)

## Sources

- Groupprops, *Schur index of irreducible character*, <https://groupprops.subwiki.org/wiki/Schur_index>, Definition,
  item 2: the Schur index is the multiplicity of an irreducible representation in any irreducible representation over
  the field of character values that contains it (statement only).
- A. Duzhin (University of Florida dissertation), *Schur indices of …*, Proposition 2.6.1, p. 29
  (<https://ufdcimages.uflib.ufl.edu/AA/00/03/83/06/00001/schurindicesofpr00duzh_0035.txt>), statement only.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (9.21) and
  (10.1)–(10.3) (cited, not read).
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer (1977), §2.6,
  Theorem 8, and §12.2 (cited, not read).
