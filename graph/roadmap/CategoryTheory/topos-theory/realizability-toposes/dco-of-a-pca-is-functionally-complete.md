# The discrete combinatory object of a partial combinatory algebra is shallow, cartesian and functionally complete

Let $(A, \cdot)$ be a [partial combinatory algebra in Frey's sense](functionally-complete-discrete-combinatory-objects.md) and $(A, F_A)$ the [DCO](discrete-combinatory-objects.md) it induces, whose members are the partial functions $\varphi_a = (b \mapsto a \cdot b)$. Such an algebra contains elements $p, p_0, p_1$ such that, for all $a, b \in A$, the application $p \cdot a \cdot b$ is defined, $p_0 \cdot (p \cdot a \cdot b) = a$ and $p_1 \cdot (p \cdot a \cdot b) = b$; fix such elements.

**Lemma (Frey).** The DCO $(A, F_A)$ is shallow. It is cartesian, with a meet given by $a \wedge b = p \cdot a \cdot b$, and with this meet it is functionally complete.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)

## Proof depends on

- [A DCO is shallow and cartesian exactly when it has the constant functions and a pairing with realized projections](shallow-cartesian-dco-iff-constants-and-realized-pairing.md)

## Expansion

A good expansion adds a page, with this locator, for the elements $k, p, p_0, p_1$ of a PCA in Frey's sense, with $k \cdot a \cdot b = a$, $p_0 \cdot (p \cdot a \cdot b) = a$ and $p_1 \cdot (p \cdot a \cdot b) = b$ for all $a, b \in A$ (p. 6).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Lemma 2.9 with its proof, where the meet is defined, and Lemma 2.12, p. 6; the elements $p, p_0, p_1$ are recalled before Definition 2.8, p. 6, from J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Elsevier, 2008, §1.1 (not read; unverified).
