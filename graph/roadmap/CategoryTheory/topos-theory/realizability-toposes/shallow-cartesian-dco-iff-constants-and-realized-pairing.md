# A DCO is shallow and cartesian exactly when it has the constant functions and a pairing with realized projections

Let $(A, F_A)$ be a [discrete combinatory object](discrete-combinatory-objects.md), with partial functions compared by inclusion of graphs. For $a \in A$ write $c_a\colon A \to A$ for the constant function with value $a$, and for partial functions $\alpha, \beta\colon A \rightharpoonup A$ write $\langle \alpha, \beta \rangle\colon A \rightharpoonup A \times A$ for the partial function with $\langle \alpha, \beta \rangle(x) = (\alpha(x), \beta(x))$, defined exactly where both $\alpha(x)$ and $\beta(x)$ are.

**Lemma (Frey).** The DCO $(A, F_A)$ is both shallow and cartesian exactly when the following two conditions hold.

1. The set $A$ is nonempty, and $c_a \in F_A$ for every $a \in A$.
2. There are a function $\wedge\colon A \times A \to A$, written $(a, b) \mapsto a \wedge b$, and elements $\lambda, \rho \in F_A$ such that $\lambda(a \wedge b) = a$ and $\rho(a \wedge b) = b$ for all $a, b \in A$, and such that for all $\alpha, \beta \in F_A$ some $\gamma \in F_A$ satisfies $\wedge \circ \langle \alpha, \beta \rangle \subseteq \gamma$.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page, with this locator, for the fact that a DCO is cartesian exactly when its family fibration is a cartesian indexed preorder, that is, has finite meets in each fiber that are stable under reindexing (§2.1, pp. 4–5).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Lemma 2.6 with its proof, p. 5, and the discussion of cartesian DCOs before it, §2.1, pp. 4–5.
