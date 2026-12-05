# Homomorphisms of interpretations

Let $L$ be a many-sorted first-order language, $\mathcal E$ an elementary topos, and $M$ and $N$
interpretations of $L$ in $\mathcal E$. A **homomorphism** $H:M\to N$ consists of an arrow
$H_X:X^{(M)}\to X^{(N)}$ for each sort $X$ of $L$ such that:

- for each relation symbol $R\subseteq X_1\times\dots\times X_n$, the arrow
  $H_{X_1}\times\dots\times H_{X_n}$ sends $R^{(M)}$ into $R^{(N)}$: its restriction to $R^{(M)}$
  factors through $R^{(N)}\rightarrowtail X_1^{(N)}\times\dots\times X_n^{(N)}$;
- for each function symbol $f:X_1\times\dots\times X_n\to Y$,
  $H_Y\circ f^{(M)}=f^{(N)}\circ(H_{X_1}\times\dots\times H_{X_n})$;
- for each constant $c$ of sort $X$, $H_X\circ c^{(M)}=c^{(N)}$.

Relations are required to be preserved, not reflected. Homomorphisms compose sort by sort, with the
identity arrows as identities, and so the interpretations of $L$ in $\mathcal E$ and their homomorphisms
form a category.

## Depends on

- [Interpretations of a first-order language in a topos](interpretations-of-a-first-order-language-in-a-topos.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §X.1, (5) and the diagrams following it, for interpretations in
  Sets; §X.2, the same notion of homomorphism for interpretations in a topos, and the category of
  interpretations.
