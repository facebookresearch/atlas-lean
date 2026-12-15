# Residue conditions and quasi-isomorphisms of logarithmic de Rham complexes

Let $X$ be a nonsingular variety over an algebraically closed field $k$, $D = \sum_{j=1}^r D_j$ a
reduced normal crossing divisor on $X$ and $(\mathcal{E}, \nabla)$ an
[integrable logarithmic connection](integrable-logarithmic-connections.md) along $D$ on a locally
free coherent sheaf $\mathcal{E}$, with residues $\operatorname{Res}_{D_j}(\nabla)$, endomorphisms of
$\mathcal{E}|_{D_j}$, and twists $\nabla^B$ on $\mathcal{E}(B)$ for divisors $B = \sum_j \mu_j D_j$.

1. **Lemma.** If $\operatorname{Res}_{D_1}(\nabla)$ is an isomorphism of $\mathcal{E}|_{D_1}$, the
   inclusion of complexes

    $$(\Omega^\bullet_X(\log D) \otimes \mathcal{E}(-D_1), \nabla^{-D_1}_\bullet) \to
    (\Omega^\bullet_X(\log D) \otimes \mathcal{E}, \nabla_\bullet)$$

    is a quasi-isomorphism.
2. Say that $(\mathcal{E}, \nabla)$ satisfies **condition $(*)$** if for every $j$ and every integer
   $\mu \ge 1$ the map $\operatorname{Res}_{D_j}(\nabla) - \mu \cdot \mathrm{id}$ is an isomorphism
   of $\mathcal{E}|_{D_j}$, and **condition $(!)$** if for every $j$ and every integer $\nu \ge 0$
   the map $\operatorname{Res}_{D_j}(\nabla) + \nu \cdot \mathrm{id}$ is an isomorphism of
   $\mathcal{E}|_{D_j}$.
3. If $(\mathcal{E}, \nabla)$ satisfies $(*)$ and $B = \sum_j \mu_j D_j \ge 0$, the natural map
   $(\Omega^\bullet_X(\log D) \otimes \mathcal{E}, \nabla_\bullet) \to (\Omega^\bullet_X(\log D)
   \otimes \mathcal{E}(B), \nabla^B_\bullet)$ is a quasi-isomorphism.
4. If $(\mathcal{E}, \nabla)$ satisfies $(!)$ and $B = -\sum_j \mu_j D_j \le 0$, the natural map
   $(\Omega^\bullet_X(\log D) \otimes \mathcal{E}(B), \nabla^B_\bullet) \to (\Omega^\bullet_X(\log
   D) \otimes \mathcal{E}, \nabla_\bullet)$ is a quasi-isomorphism.

## Depends on

- [Integrable logarithmic connections and their residues](integrable-logarithmic-connections.md),
  for $(\mathcal{E}, \nabla)$, its residues, its logarithmic de Rham complex and the twists
  $\nabla^B$

## Proof depends on

- [Integrable logarithmic connections and their residues](integrable-logarithmic-connections.md),
  for the commutative square relating $\nabla$ to the residue along $D_1$, and the residues of
  the twists $\nabla^B$
- [Logarithmic differential forms along a normal crossing divisor](logarithmic-differential-forms.md),
  for the residue sequences along $D_1$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Definition 2.8, Properties 2.9 and Lemma 2.10 with its
  proof, pp. 16–17.
