# Conjugacy invariance and abelian additivity of homogeneous quasimorphisms

Every homogeneous quasimorphism $\phi \in Q^h(G)$ is constant on conjugacy classes and restricts to a homomorphism on every abelian subgroup of $G$; in particular, every homogeneous quasimorphism on an abelian group is a homomorphism.

**Lemma.** Let $G$ be a group and let $\phi \in Q^h(G)$ be a homogeneous quasimorphism.

1. (**Conjugacy invariance**) For all $g, h \in G$, $\phi(h g h^{-1}) = \phi(g)$.
2. (**Additivity on commuting elements**) Whenever $g, h \in G$ commute ($gh = hg$), $\phi(gh) = \phi(g) + \phi(h)$.
3. (**Abelian specialization**) If $G$ is abelian, then $Q^h(G) = \mathrm{Hom}(G, \mathbb{R})$.

**Proof.** For (1), for any integer $n \ge 1$, $(h g h^{-1})^n = h g^n h^{-1}$, so

$$
n\,|\phi(h g h^{-1}) - \phi(g)| = |\phi(h g^n h^{-1}) - \phi(g^n)| \le |\phi(h) + \phi(h^{-1})| + 2D(\phi) = 2D(\phi).
$$

Dividing by $n$ and letting $n \to \infty$ gives $\phi(h g h^{-1}) = \phi(g)$. For (2), if $gh = hg$, then $(gh)^n = g^n h^n$, so

$$
n\,|\phi(gh) - \phi(g) - \phi(h)| = |\phi(g^n h^n) - \phi(g^n) - \phi(h^n)| \le D(\phi);
$$

dividing by $n$ and letting $n \to \infty$ gives $\phi(gh) = \phi(g) + \phi(h)$. Statement (3) is the special case of (2) where all pairs in $G$ commute.

## Depends on

- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)
- [Abelian group](../../../group-basics/abelian-group.md)

## Proof depends on

- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Section 2.2.3 and Proposition 2.65.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Proposition 2.10 and Corollary 2.11.
