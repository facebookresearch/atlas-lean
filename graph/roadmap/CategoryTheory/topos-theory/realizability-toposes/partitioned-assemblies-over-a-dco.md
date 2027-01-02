# Partitioned assemblies over a discrete combinatory object

For a [discrete combinatory object](discrete-combinatory-objects.md) $(A, F_A)$, partitioned assemblies form a category with the families of elements of $A$ as objects, and as morphisms the functions along which the families are related by a member of $F_A$.

**Definition (Frey).** *Partitioned assemblies* over $(A, F_A)$ form the category $\mathbf{PAsm}(A, F_A)$, the total category of the family fibration $\mathrm{fam}(A, F_A)$:

- its objects are the pairs $(I, \varphi)$ of a set $I$ and a function $\varphi\colon I \to A$;
- a morphism $(I, \varphi) \to (J, \psi)$ is a function $f\colon I \to J$ with $\varphi \le \psi \circ f$ in $\mathrm{fam}(A, F_A)(I)$, that is, with $\alpha \circ \varphi = \psi \circ f$ for some $\alpha \in F_A$;
- composition and identities are those of functions.

When $(A, F_A)$ is the DCO induced by a [partial combinatory algebra](functionally-complete-discrete-combinatory-objects.md) $(A, \cdot)$, this is the category of [partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md) on $(A, \cdot)$: a morphism is a function $f$ such that, for some $a \in A$, $a \cdot \varphi(i)$ is defined and equals $\psi(f(i))$ for every $i \in I$.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)

## Proof depends on

None.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Definition 3.1 and the remark after it on PCAs, p. 8.
