# Functionally complete cartesian discrete combinatory objects

A [cartesian](shallow-and-cartesian-discrete-combinatory-objects.md) [discrete combinatory object](discrete-combinatory-objects.md) $(A, \mathcal{F}_A)$ is *functionally complete* if there exists an $@ \in \mathcal{F}_A$ (called the *universal function*) such that for every $\alpha \in \mathcal{F}_A$ there exists a total $\widetilde{\alpha} \in \mathcal{F}_A$ satisfying $\alpha(a \wedge b) \preceq @(\widetilde{\alpha}(a) \wedge b)$ for all $a, b \in A$, where $t \downarrow$ asserts $t$ is defined, $s = t$ means both defined and equal, and $s \preceq t$ is $s \downarrow \Rightarrow s = t$.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Shallow and cartesian discrete combinatory objects](shallow-and-cartesian-discrete-combinatory-objects.md)

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Definition 2.10; Conventions 2.1 (pp. 2–3) for $\preceq$. Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
