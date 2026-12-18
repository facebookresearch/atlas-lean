# Residue conditions and quasi-isomorphisms of logarithmic de Rham complexes

Let $X$ be a nonsingular variety over an algebraically closed field $k$, $D = \sum_{j=1}^r D_j$ a
reduced normal crossing divisor on $X$ and $(\mathcal{E}, \nabla)$ an
[integrable logarithmic connection](integrable-logarithmic-connections.md) along $D$ on a locally
free coherent sheaf $\mathcal{E}$, with residues $\operatorname{Res}_{D_j}(\nabla)$, endomorphisms of
$\mathcal{E}|_{D_j}$, and twists $\nabla^B$ on $\mathcal{E}(B)$ for divisors $B = \sum_j \mu_j D_j$.

1. **Lemma.** Suppose $\operatorname{Res}_{D_1}(\nabla)$ is an automorphism of $\mathcal{E}|_{D_1}$.
   Then the logarithmic de Rham complex of $(\mathcal{E}(-D_1), \nabla^{-D_1})$ sits inside that of
   $(\mathcal{E}, \nabla)$, and this inclusion

    $$(\Omega^\bullet_X(\log D) \otimes \mathcal{E}(-D_1), \nabla^{-D_1}_\bullet) \to
    (\Omega^\bullet_X(\log D) \otimes \mathcal{E}, \nabla_\bullet)$$

    induces isomorphisms on all cohomology sheaves.
2. **Condition $(*)$** on $(\mathcal{E}, \nabla)$ asks that $\operatorname{Res}_{D_j}(\nabla) - \mu
   \cdot \mathrm{id}$ be an automorphism of $\mathcal{E}|_{D_j}$ for all $j$ and all integers $\mu
   \ge 1$; **condition $(!)$** asks the same of $\operatorname{Res}_{D_j}(\nabla) + \nu \cdot
   \mathrm{id}$ for all $j$ and all integers $\nu \ge 0$.
3. Under $(*)$, for every effective divisor $B = \sum_j \mu_j D_j$, the map of logarithmic de Rham
   complexes $(\Omega^\bullet_X(\log D) \otimes \mathcal{E}, \nabla_\bullet) \to
   (\Omega^\bullet_X(\log D) \otimes \mathcal{E}(B), \nabla^B_\bullet)$ coming from $\mathcal{E}
   \subseteq \mathcal{E}(B)$ induces isomorphisms on all cohomology sheaves.
4. Under $(!)$, for every divisor $B = -\sum_j \mu_j D_j$ with all $\mu_j \ge 0$, the map
   $(\Omega^\bullet_X(\log D) \otimes \mathcal{E}(B), \nabla^B_\bullet) \to (\Omega^\bullet_X(\log
   D) \otimes \mathcal{E}, \nabla_\bullet)$ coming from $\mathcal{E}(B) \subseteq \mathcal{E}$
   induces isomorphisms on all cohomology sheaves.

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
