# A weak exponential over the partial endofunctions gives a universal function

**Lemma.** Let $(A, F_A)$ be a cartesian [discrete combinatory object](discrete-combinatory-objects.md), with its fixed top $\top$ and meet $\wedge$. Let $F$ be the set of partial functions $A \rightharpoonup A$, let $E$ be the set of triples $(\alpha, a, b)$ with $\alpha \in F$, $a, b \in A$ and $\alpha(a)$ defined and equal to $b$, and let $\phi(\alpha, a, b) = a$ and $\psi(\alpha, a, b) = b$. In [$\mathbf{PAsm}(A, F_A)$](partitioned-assemblies-over-a-dco.md) let $\nabla F = (F, \top_F)$, where $\top_F$ is constant with value $\top$, and let $e_1\colon (E, \phi) \to \nabla F$ and $e_2\colon (E, \psi) \to \nabla F$ both send $(\alpha, a, b)$ to $\alpha$. For a morphism $f_Z\colon (Z, \zeta) \to \nabla F$ put $Z \times_F E = \{(z, x) \in Z \times E : f_Z(z) = e_1(x)\}$ and $(\zeta \wedge_F \phi)(z, x) = \zeta(z) \wedge \phi(x)$.

Suppose that a morphism $f_X\colon (X, \xi) \to \nabla F$ and a morphism $\varepsilon\colon (X \times_F E, \xi \wedge_F \phi) \to (E, \psi)$ with $e_2(\varepsilon(w, x)) = f_X(w)$ form a weak exponential of $e_1$ and $e_2$ over $\nabla F$: for every morphism $f_Z\colon (Z, \zeta) \to \nabla F$ and every morphism $g\colon (Z \times_F E, \zeta \wedge_F \phi) \to (E, \psi)$ with $e_2(g(z, x)) = f_Z(z)$ there is a morphism $\tilde g\colon (Z, \zeta) \to (X, \xi)$ with $f_X \circ \tilde g = f_Z$ and $\varepsilon(\tilde g(z), x) = g(z, x)$ for all $(z, x) \in Z \times_F E$. Then every $@ \in F_A$ with $@ \circ (\xi \wedge_F \phi) = \psi \circ \varepsilon$ is a universal function, so $(A, F_A)$ is [functionally complete](functionally-complete-discrete-combinatory-objects.md).

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)
- [Partitioned assemblies over a discrete combinatory object](partitioned-assemblies-over-a-dco.md)

## Proof depends on

None.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: the proof of Proposition 3.7, p. 11, second part, where the fiber products written out here are the pullbacks over $\nabla F$; p. 8 for $\nabla$ on partitioned assemblies.
