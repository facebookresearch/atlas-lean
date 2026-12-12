# Constant sheaves on the pro-étale site

Let $X$ be a scheme, $X_{\text{proét}}$ its pro-étale site and
$\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the projection to its étale site.

1. For a discrete topological space $T$, the sheaf $\mathcal{F}_T \colon U \mapsto C(U, T)$ on
   $X_{\text{proét}}$ of continuous maps to $T$ is the constant sheaf associated with $T$.
2. For an abelian group $A$, the constant sheaf $\underline{A}$ on $X_{\text{proét}}$ is the inverse
   image $\nu^{-1}\underline{A} = \nu^*\underline{A}$ of the constant sheaf $\underline{A}$ on
   $X_{\mathrm{et}}$.

Item 1 is the last assertion of Bhatt and Scholze's Lemma 4.2.12. Item 2 is the Stacks Project's
Example 61.19.12, which writes $\epsilon$ for $\nu$ and gives as its reason that the constant sheaf
is the pullback from the final topos.

## Expansion

This node is still to be broken down. Bhatt and Scholze obtain item 1 as a consequence of the rest
of Lemma 4.2.12 without writing out the step, and the Stacks Project obtains item 2 in one
sentence. A good expansion states and links:

- the constant sheaf on a site as the sheafification of the constant presheaf, and the
  identification of $\mathcal{F}_T$ with it for discrete $T$, through
  [Continuous maps to a totally disconnected space factor through connected components](../continuous-maps-to-a-totally-disconnected-space.md)
  on quasi-compact and quasi-separated objects;
- the description of the inverse image along $\nu$ in the Stacks Project's Lemma 61.19.1 and its
  value on constant sheaves, or the pullback of constant sheaves from the final topos.

## Depends on

- [Continuous maps to a topological space form an fpqc sheaf on schemes](../continuous-maps-form-an-fpqc-sheaf.md),
  for the sheaf $U \mapsto C(U, T)$

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2,
  <https://arxiv.org/abs/1309.1198v2>, Lemma 4.2.12, p. 30. Published in Astérisque 369 (2015),
  99–201.
- The Stacks Project, Section 61.19 (Comparison with the étale site),
  <https://stacks.math.columbia.edu/tag/099R>: Lemma 61.19.1 (Tag 0GLZ) and Example 61.19.12 (Tag
  0F6D).
