# A shallow cartesian functionally complete discrete combinatory object comes from a partial combinatory algebra

Let $(A, F_A)$ be a [discrete combinatory object](discrete-combinatory-objects.md) that is shallow and cartesian, with fixed meet $\wedge$, and [functionally complete](functionally-complete-discrete-combinatory-objects.md) with universal function $@$. Define a partial application on $A$ by letting $a \cdot b$ be defined exactly when $@$ is defined at $a \wedge b$, with $a \cdot b = @(a \wedge b)$.

**Lemma (Frey).** $(A, \cdot)$ is a partial combinatory algebra in Frey's sense, and the identity of $A$ is an isomorphism of DCOs between $(A, F_A)$ and the DCO induced by $(A, \cdot)$: for every $\alpha \in F_A$ some $e \in A$ satisfies $\alpha \subseteq \varphi_e$, and for every $e \in A$ some $\alpha \in F_A$ satisfies $\varphi_e \subseteq \alpha$.

**Corollary (Frey).** Up to isomorphism of DCOs, the DCOs induced by partial combinatory algebras in Frey's sense are exactly the DCOs that are shallow, cartesian and functionally complete.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)

## Proof depends on

- [The discrete combinatory object of a partial combinatory algebra is shallow, cartesian and functionally complete](dco-of-a-pca-is-functionally-complete.md), for the corollary.
- [A DCO is shallow and cartesian exactly when it is nonempty and has the constant functions and a pairing with realized projections](shallow-cartesian-dco-iff-constants-and-realized-pairing.md)

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: the induced application before Lemma 2.14, Lemma 2.14 with the last paragraph of its proof, and Corollary 2.15, pp. 7–8.
