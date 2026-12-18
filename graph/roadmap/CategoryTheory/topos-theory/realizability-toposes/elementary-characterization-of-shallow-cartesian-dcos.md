# Elementary characterization of shallow cartesian discrete combinatory objects

A [discrete combinatory object](discrete-combinatory-objects.md) $(A, \mathcal{F}_A)$ is [shallow](shallow-and-cartesian-discrete-combinatory-objects.md) and [cartesian](shallow-and-cartesian-discrete-combinatory-objects.md) if and only if:

1. $A$ is inhabited, i.e. there exists $a \in A$, and $\mathcal{F}_A$ contains all constant functions $\mathsf{c}_a$ for $a \in A$, where $\mathsf{c}_a$ is the total function $A \to A$ with $\mathsf{c}_a(x) = a$ for all $x \in A$, and
2. there exists a function $\wedge : A \times A \to A$ and $\lambda, \rho \in \mathcal{F}_A$ such that:
   - for all $a, b \in A$ we have $\lambda(a \wedge b) = a$ and $\rho(a \wedge b) = b$, and
   - for all $\alpha, \beta \in \mathcal{F}_A$ there exists a $\gamma \in \mathcal{F}_A$ with $\wedge \circ \langle \alpha, \beta \rangle \subseteq \gamma$.

Here $=$ denotes defined equality (both sides defined and equal), and $\langle \alpha, \beta \rangle = (\alpha \times \beta) \circ \delta_A$ is the pairing of partial functions, with $\times$ the tensor product on partial functions and $\delta_A$ the diagonal.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Shallow and cartesian discrete combinatory objects](shallow-and-cartesian-discrete-combinatory-objects.md)

## Proof depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Shallow and cartesian discrete combinatory objects](shallow-and-cartesian-discrete-combinatory-objects.md)

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Lemma 2.6 in Section 2.1; Conventions 2.1 (pp. 2–3) for partial-term notation and pairing. Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
