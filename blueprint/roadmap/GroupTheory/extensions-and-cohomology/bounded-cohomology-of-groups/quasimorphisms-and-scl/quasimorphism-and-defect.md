# Quasimorphism and defect

A real quasimorphism on a group $G$ is a function $\phi \colon G \to \mathbb{R}$ whose failure to be a homomorphism is uniformly bounded; its defect $D(\phi) = \sup_{g, h \in G} |\phi(gh) - \phi(g) - \phi(h)|$ measures this failure.

**Definition.** Let $G$ be a group. A function $\phi \colon G \to \mathbb{R}$ is a **(real) quasimorphism** on $G$ if its **defect**, defined by

$$
D(\phi) = \sup_{g, h \in G} \bigl|\phi(gh) - \phi(g) - \phi(h)\bigr|,
$$

taken in $[0, \infty]$ so that the supremum always exists, is finite ($D(\phi) < \infty$). The real vector space of all quasimorphisms on $G$ is denoted $Q(G)$.

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Definition 2.15 (the least uniform bound for a quasimorphism; here the extended supremum is defined for every real-valued function on the group).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Definition 2.7.
