# Lifting common eigenvalues from the residue field of a discrete valuation ring

Let $\mathcal{O}$ be a discrete valuation ring with maximal ideal $\mathfrak{m}$, residue field $k$ and
field of fractions $K$, and let $M$ be a free $\mathcal{O}$-module of finite type. Let
$\mathcal{T}$ be a set of pairwise commuting endomorphisms of $M$. Let $f \in M/\mathfrak{m}M$ be a
nonzero common eigenvector of the $T \in \mathcal{T}$, acting on $M/\mathfrak{m}M$, and let
$a_T \in k$ be the corresponding eigenvalues. Then there are a discrete valuation ring
$\mathcal{O}'$ containing $\mathcal{O}$, with maximal ideal $\mathfrak{m}'$ such that
$\mathcal{O} \cap \mathfrak{m}' = \mathfrak{m}$ and with field of fractions $K'$ finite over $K$,
and a nonzero element $f'$ of $M' = \mathcal{O}' \otimes_{\mathcal{O}} M$ that is an eigenvector of
every $T \in \mathcal{T}$ acting on $M'$, with eigenvalues $a'_T \in \mathcal{O}'$ such that

$$a'_T \equiv a_T \pmod{\mathfrak{m}'} \qquad \text{for every } T \in \mathcal{T}.$$

The eigenvector $f$ itself need not lift: only the eigenvalues do. This is Lemme 6.11 of Deligne–Serre.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Lemme 6.11 and its proof, p. 522 ("Soit
  M un module libre de type fini sur un anneau de valuation discrète $\mathfrak{O}$ […] Noter qu'on n'affirme pas que les
  vecteurs propres se relèvent, mais seulement les valeurs propres").
