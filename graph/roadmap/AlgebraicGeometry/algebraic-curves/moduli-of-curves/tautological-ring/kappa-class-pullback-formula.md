# Pullback of $\kappa$-classes under the forgetful morphism

For $2g - 2 + n > 0$, pulling back an Arbarello–Cornalba $\kappa$-class along the forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$ obeys $\pi^* \kappa_a = \kappa_a - \psi_{n+1}^a$ for every $a \ge 1$ and $\pi^* \kappa_0 = \kappa_0 - 1$.

Consider the commutative square of forgetful morphisms $\pi_{n+2}, \pi_{n+1} \colon \overline{\mathcal{M}}_{g,n+2} \to \overline{\mathcal{M}}_{g,n+1}$ forgetting markings $n+2$ and $n+1$ respectively, with common composition to $\overline{\mathcal{M}}_{g,n}$. Applying the $\psi$-class comparison lemma to $\psi_{n+2}$ under $\pi_{n+1}$ gives

$$\psi_{n+2}^{a+1} = \pi_{n+1}^*(\psi_{n+1}^{a+1}) + \pi_{n+1}^*(\psi_{n+1}^a) \cdot [D_{n+1, n+2}] \qquad (a \ge 0).$$

Pushing forward along $\pi_{n+2}$ and using base change on the flat forgetful square ($(\pi_{n+2})_* \pi_{n+1}^* = \pi^* (\pi_{n+1})_*$) together with $(\pi_{n+2})_*([D_{n+1,n+2}]) = [\overline{\mathcal{M}}_{g,n+1}]$ yields

$$\kappa_a = \pi^* \kappa_a + \psi_{n+1}^a \qquad (a \ge 0),$$

where for $a = 0$ this reads $(2g - 2 + n + 1) = (2g - 2 + n) + 1$, and for $a \ge 1$ it rearranges to $\pi^* \kappa_a = \kappa_a - \psi_{n+1}^a$.

## Depends on

- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)

## Proof depends on

- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Comparison of $\psi$-classes under the forgetful morphism](psi-class-pullback-comparison-lemma.md)

## Sources

- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §1, Lemma 1.3 and eq. (1.10), pp. 710–711.
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §4, Proposition 4.29, pp. 574–576, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
