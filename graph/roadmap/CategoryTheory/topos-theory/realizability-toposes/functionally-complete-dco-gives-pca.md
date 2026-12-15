# A cartesian shallow functionally complete DCO yields a PCA

Let $(A, \mathcal{F}_A)$ be a [cartesian](shallow-and-cartesian-discrete-combinatory-objects.md), [shallow](shallow-and-cartesian-discrete-combinatory-objects.md) and [functionally complete](functionally-complete-cartesian-dcos.md) [discrete combinatory object](discrete-combinatory-objects.md). Fix $\top$ and $\wedge$ given by cartesianness, and fix a universal function $@$ given by functional completeness. Let $(A, \cdot)$ be the induced PAS with $a \cdot b \simeq @(a \wedge b)$ for $a, b \in A$.

1. For any polynomial $t[x_1, \dots, x_n]$ over the induced PAS $(A, \cdot)$, with $n \ge 0$, there exists $\alpha \in \mathcal{F}_A$ with $t[a_1, \dots, a_n] \preceq \alpha(\top \wedge a_1 \wedge \dots \wedge a_n)$ for $a_1, \dots, a_n \in A$ (by convention $\wedge$ associates to the left; for $n = 0$ the argument is $\top$).
2. For any $\alpha \in \mathcal{F}_A$ and $n > 0$ there exists $e \in A$ such that $e \cdot a_1 \cdot \dots \cdot a_{n-1} \downarrow$ and $\alpha(\top \wedge a_1 \wedge \dots \wedge a_n) \preceq e \cdot a_1 \cdot \dots \cdot a_n$ for $a_1, \dots, a_n \in A$.
3. $(A, \cdot)$ is a PCA, and $\mathrm{id}_A$ constitutes an isomorphism between $(A, \mathcal{F}_A)$ and the [DCO induced by](dco-induced-by-a-pca.md) $(A, \cdot)$.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Shallow and cartesian discrete combinatory objects](shallow-and-cartesian-discrete-combinatory-objects.md)
- [Functionally complete cartesian discrete combinatory objects](functionally-complete-cartesian-dcos.md)
- [The DCO induced by a PCA](dco-induced-by-a-pca.md)

## Proof depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Shallow and cartesian discrete combinatory objects](shallow-and-cartesian-discrete-combinatory-objects.md)
- [Elementary characterization of shallow cartesian discrete combinatory objects](elementary-characterization-of-shallow-cartesian-dcos.md)
- [Functionally complete cartesian discrete combinatory objects](functionally-complete-cartesian-dcos.md)
- [The DCO induced by a PCA](dco-induced-by-a-pca.md)

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Equation (2.2) for the induced application; Lemma 2.14 with proof. Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
