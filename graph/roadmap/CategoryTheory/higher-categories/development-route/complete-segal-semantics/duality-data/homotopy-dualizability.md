# Object dualizability in the homotopy category

Let $C$ be a symmetric monoidal $(\infty,n)$-category. An object $x$ of $C$ is **dualizable** if it has a dual in the ordinary monoidal homotopy category $hC$. This category has the objects of $C$; for $n\geq 1$ its arrows from $x$ to $y$ are isomorphism classes of objects of the mapping $(\infty,n-1)$-category from $x$ to $y$.

In Lurie's convention, seek an object $d$ for which $x$ is a right dual. This requires arrows in $hC$

$$
e:d\otimes x\longrightarrow I,\qquad c:I\longrightarrow x\otimes d,
$$

where $I$ is the tensor unit. Suppressing the coherence isomorphisms, the two composites

$$
d\xrightarrow{1_d\otimes c}d\otimes x\otimes d\xrightarrow{e\otimes 1_d}d,
\qquad
x\xrightarrow{c\otimes 1_x}x\otimes d\otimes x\xrightarrow{1_x\otimes e}x
$$

must be the respective identities $1_d$ and $1_x$. In a symmetric monoidal category the duality relation is symmetric.

## Depends on

- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [The hom object as an endpoint fibre](../hom-objects-and-parallel-cells/endpoint-hom-fibre.md)
- [The homotopy category of an n-fold Segal space](segal-homotopy-category.md)
- [Exact pairing in a monoidal category](../../../../monoidal-categories/additive-rigid-and-fusion-categories/exact-pairings-of-objects/statement.md)

## References

- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf#page=51), *Current Developments in Mathematics* 2008, 129–280. Published version: Definition 2.3.1, Remark 2.3.2 and Definition 2.3.5 (pp. 179–180), and Definition 2.3.16 (p. 185) for the homotopy category and its monoidal structure.
