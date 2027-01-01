# Functionally complete discrete combinatory objects

Frey's partial combinatory algebras induce discrete combinatory objects of computable functions, and among shallow cartesian discrete combinatory objects, functional completeness is the property that singles these out.

For partially defined terms $s, t$, write $s \downarrow$ when $s$ is defined, and $s \preceq t$ when: if $s$ is defined, then $t$ is defined and $s = t$.

**Definition (Frey).**

1. A *partial applicative structure* is a set $A$ with a partial binary operation $(a, b) \mapsto a \cdot b$, the application, which associates to the left in iterated applications. A *polynomial* over $A$ is a term built from variables, constants in $A$ and application.
2. A partial applicative structure $(A, \cdot)$ is a *partial combinatory algebra* (PCA) in Frey's sense if for every polynomial $t[x_1, \ldots, x_{n+1}]$ there is $e \in A$ with $e \cdot a_1 \cdots a_n \downarrow$ and $t[a_1, \ldots, a_{n+1}] \preceq e \cdot a_1 \cdots a_{n+1}$ for all $a_1, \ldots, a_{n+1} \in A$.
3. The *DCO induced* by a PCA $(A, \cdot)$ is $(A, F_A)$, where $F_A$ consists of the partial functions $\varphi_a\colon A \rightharpoonup A$, for $a \in A$, defined at $b$ exactly when $a \cdot b$ is defined, with $\varphi_a(b) = a \cdot b$.
4. A cartesian [discrete combinatory object](discrete-combinatory-objects.md) $(A, F_A)$, with its fixed meet $\wedge$, is *functionally complete* if some $@ \in F_A$, a *universal function*, has the following property: for every $\alpha \in F_A$ there is a total function $\tilde\alpha \in F_A$ with $\alpha(a \wedge b) \preceq @(\tilde\alpha(a) \wedge b)$ for all $a, b \in A$.

The classical notion of PCA is the one in which $\preceq$ in item 2 is replaced by Kleene equality, under which either side is defined exactly when the other is and then both agree.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)

## Proof depends on

None.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Conventions 2.1, p. 2; Definitions 2.7 and 2.8 and the remark between them, pp. 5–6; Definition 2.10, p. 6.
