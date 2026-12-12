# The Picard group of a ringed site

Let $(\mathcal{C}, \mathcal{O})$ be a ringed site. An $\mathcal{O}$-module $\mathcal{L}$ is *invertible* if
the functor $\mathcal{F} \mapsto \mathcal{F} \otimes_{\mathcal{O}} \mathcal{L}$ from $\mathcal{O}$-modules to
$\mathcal{O}$-modules is an equivalence of categories; equivalently, there is an $\mathcal{O}$-module
$\mathcal{N}$ with $\mathcal{L} \otimes_{\mathcal{O}} \mathcal{N} \cong \mathcal{O}$. The *Picard group*
$\operatorname{Pic}(\mathcal{O})$ is the abelian group of isomorphism classes of invertible
$\mathcal{O}$-modules, with the group law induced by $\otimes_{\mathcal{O}}$ and neutral element the class of
$\mathcal{O}$.

The *sheaf of units* $\mathcal{O}^*$ is the subsheaf of $\mathcal{O}$ whose sections over an object $U$ are
the $f \in \mathcal{O}(U)$ having some $g \in \mathcal{O}(U)$ with $fg = 1$; it is a sheaf of abelian groups
under multiplication.

## Sources

- The Stacks Project, Modules on Sites, Section 18.32 (Tag 0408),
  <https://stacks.math.columbia.edu/tag/0408>: Definition 18.32.1 (Tag 0409), items (2) and (3), invertible
  modules and the sheaf $\mathcal{O}^*$; Lemma 18.32.2 (Tag 0B8N), the equivalent condition through a tensor
  inverse; Definition 18.32.6 (Tag 040C), the Picard group of a ringed site.
