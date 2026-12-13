# Faces and projections do not increase extension complexity

Let $K$ be a linearly ordered field, let $P \subseteq K^d$ be any set, and write $\mathrm{xc}$ for the [extension complexity](extended-formulation.md).

1. For every matrix $C$ with $d$ columns and every vector $c$, $\mathrm{xc}(P \cap \{x : Cx = c\}) \le \mathrm{xc}(P)$.
2. For every affine map $\phi : K^d \to K^e$, $\mathrm{xc}(\phi(P)) \le \mathrm{xc}(P)$.
3. If $F = \{x \in P : a^\top x = \beta\}$ is the face of $P$ defined by an inequality $a^\top x \le \beta$ valid for $P$, then $\mathrm{xc}(\phi(F)) \le \mathrm{xc}(P)$ for every affine map $\phi : K^d \to K^e$.

## Sources

- S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary and R. de Wolf, "Exponential Lower Bounds for Polytopes in Combinatorial Optimization", Journal of the ACM 62(2), 2015; numbering of arXiv:1111.0837v4, Lemma 9 (§3.3, p. 11) and the faces of Appendix A (p. 23). The source states these for polytopes in $\mathbb R^d$, with extensions mapped onto them by linear projections; the statement above, for any set over a linearly ordered field and affine maps, is derived here.
