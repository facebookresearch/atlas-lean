# Shallow and cartesian discrete combinatory objects

An indexed preorder $\mathcal{C} : \mathbf{Set}^{\mathrm{op}} \to \mathbf{Ord}$ is *shallow* if $\mathcal{C}(1) \simeq 1$, i.e. the fiber over the singleton is equivalent to the terminal preorder. A [discrete combinatory object](discrete-combinatory-objects.md) $(A, \mathcal{F}_A)$ is *shallow* if $\mathrm{fam}(A, \mathcal{F}_A)$ is a shallow indexed preorder.

A [discrete combinatory object](discrete-combinatory-objects.md) $(A, \mathcal{F}_A)$ is *cartesian* if it is a cartesian object in the locally ordered category $\mathbf{DCO}$, i.e. the maps ${!_A} : (A, \mathcal{F}_A) \to 1$ and $\delta_A : (A, \mathcal{F}_A) \to (A, \mathcal{F}_A) \times (A, \mathcal{F}_A)$ have right adjoints $\top : 1 \to (A, \mathcal{F}_A)$ and $\wedge : (A, \mathcal{F}_A) \times (A, \mathcal{F}_A) \to (A, \mathcal{F}_A)$.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)

## Expansion

- Define the family construction and indexed preorders (Frey, §2.1).
- Define DCO morphisms, their preorder and the locally ordered category DCO with finite products (Frey, Definition 2.2(2)–(3)).

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Section 2.1 (shallow and cartesian DCOs). Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
