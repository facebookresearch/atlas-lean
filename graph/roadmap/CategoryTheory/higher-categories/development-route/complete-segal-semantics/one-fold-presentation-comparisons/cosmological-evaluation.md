# Evaluation under a cosmological biequivalence

Let $F:\mathcal K \to \mathcal L$ be a cosmological biequivalence between
cartesian closed $\infty$-cosmoi. That is, $F$ is simplicially enriched and
preserves isofibrations, the terminal object, cotensors by simplicial sets and
pullbacks of isofibrations. Every object of $\mathcal L$ is equivalent to some
$FB$, and for all $B,C$ in $\mathcal K$ the induced map

$$
\operatorname{Fun}_{\mathcal K}(B,C) \longrightarrow
\operatorname{Fun}_{\mathcal L}(FB,FC)
$$

is an equivalence of quasicategories. An arrow in a cosmos is an equivalence
if mapping into it from every object gives an equivalence of quasicategories.

For objects $A,J$ of $\mathcal K$, take the transpose $c:F(A^J) \to (FA)^{FJ}$
of the composite

$$
F(A^J) \times FJ \xrightarrow{\ \cong\ } F(A^J \times J)
\xrightarrow{F(\mathrm{ev})} FA,
$$

using the inverse of the product comparison and evaluation
$\mathrm{ev}:A^J \times J \to A$. Then $c$ is an equivalence: for every
$X$ of $\mathcal L$, postcomposition gives an equivalence of quasicategories
natural in $X$,

$$
\operatorname{Fun}_{\mathcal L}(X,F(A^J)) \longrightarrow
\operatorname{Fun}_{\mathcal L}(X,(FA)^{FJ}).
$$

## Depends on

- [Cartesian closed infinity-cosmos](cartesian-closed-infinity-cosmos.md)
- [Enriched categories and full functor mapping objects](../../../../enriched-categories/development-route/enriched-functor-mapping.md)
- [Quasicategory cores, equivalences and lifting](../../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md)

## Sources

- Emily Riehl and Dominic Verity, [*Infinity category theory from scratch*](https://higher-structures.math.cas.cz/api/files/issues/Vol4Iss1/RiehlVerity), *Higher Structures* 4(1) (2020), 115–167. See Definitions 1.2.1 (pp. 122–123), 1.3.5 (p. 127) and 3.6.2 (p. 147) for the hypotheses, Proposition 3.6.1 (p. 147) for products, and Remark 3.6.7 (p. 149) for the transpose and its representable comparison.
