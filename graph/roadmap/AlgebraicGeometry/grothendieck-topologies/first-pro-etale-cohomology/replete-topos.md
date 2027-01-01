# Replete topos

A Grothendieck topos $\mathcal{X}$ is **replete** if, for every inverse system

$$\cdots \to F_{n+1} \to F_n \to \cdots \to F_1$$

of objects of $\mathcal{X}$ in which every transition map $F_{n+1} \to F_n$ is an epimorphism, the
projection $\varprojlim_m F_m \to F_n$ is an epimorphism for every $n \ge 1$.

For the topos of sheaves of sets on a site, a map is an epimorphism exactly when it is locally
surjective, so the condition says that a section of $F_n$ lifts, after passing to a covering, to a
compatible family of sections of all the $F_m$.

## Expansion

A good expansion first checks the definition against the source below. It also links a definition of
Grothendieck toposes and the description of the epimorphisms of sheaves of sets on a site as the
locally surjective maps.

## Depends on

- [Is Locally Surjective to Concrete Sheafify large](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/local-injectivity-and-surjectivity-of-presheaf-m/is-locally-surjective-to-concrete-sheafi.md),
  for local surjectivity of a map of presheaves

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Definition 3.1.1, p. 16 of the arXiv
  version (not read; unverified).
