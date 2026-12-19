# Recursive adjunctibility of a cell

Let $N,k,r$ be nonnegative integers with $1\le k\le N$ and $r\le N-k$.
In a fibrant complete $N$-fold Segal space $C$, fix a $k$-cell $f$ with its parallel
boundaries. Take the successive hom objects at its first $k-1$
pairs of endpoints. In the resulting $(\infty,N-k+1)$-category $H$ (just $C$ if $k=1$),
$f$ is an arrow $a\to b$. Write composites in functional order.

Define $A_r(f)$ by recursion on the remaining depth $r$. Depth zero imposes no
condition, including when $k=N$. For $r>0$, the homotopy bicategory at this level
has the objects and arrows of $H$ and equivalence classes of its two-cells. If
using a different presentation for that bicategory, keep the comparison maps
rather than identifying the representatives. Then $A_r(f)$ means that the
following data exist:

- Put $a_i=a$ for even integers $i$ and $a_i=b$ for odd $i$. Take arrows
  $f_i:a_i\to a_{i+1}$ for all $i\in\mathbb Z$, with $f_0=f$ and $f_i\dashv f_{i+1}$.
  In particular the left and right iterations continue indefinitely at the **same** height $k$.
- For every $i$, keep representatives of the unit and counit of that adjunction:

    $$
    \eta_i:1_{a_i}\Rightarrow f_{i+1}\circ f_i,\qquad
    \varepsilon_i:f_i\circ f_{i+1}\Rightarrow 1_{a_{i+1}}.
    $$

    Their classes must satisfy both triangle equations in the homotopy bicategory of $H$:
    the unit–counit pastings on $f_i$ and on $f_{i+1}$ are the respective identities,
    with the associator and unitors inserted. Keep the actual arrows and composites;
    only the equations are tested on classes.
- Require $A_{r-1}(\eta_i)$ in $H(a_i,a_i)$ and $A_{r-1}(\varepsilon_i)$ in
  $H(a_{i+1},a_{i+1})$. These are now arrows in categories of height $N-k$,
  representing $(k+1)$-cells of $C$.

In particular $f_{-1}\dashv f\dashv f_1$ contributes **four** branches:
$\eta_{-1}$ and $\varepsilon_0$ in $H(b,b)$, and $\varepsilon_{-1}$ and $\eta_0$ in
$H(a,a)$. The definition includes the branches at all other indices too.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)

## Proof depends on

- [Comparison of adjoints at a fixed cell](adjoint-choice-comparison.md) for changing the adjoint without losing the unit and counit comparisons.
- [Functorial bicategory extraction and replacement invariance](functorial-bicategories.md) for comparing composition choices under the specified presentation maps.

## Sources

- T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, Definitions 2.12 and 6.11, §7 immediately before Theorem 7.6 (p. 37) and Remark 7.8 (p. 38). The integer indexing writes the two strings of iterated adjoints together; depth zero denotes the end of the recursion.
- J. Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, Definitions 2.3.6 and 2.3.13 (pp. 182, 184), for the two triangles and the homotopy 2-category at successive hom levels.
- C. Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/pdf/1308.3574v1), *Contemporary Mathematics* 613 (2014), author version v1, Definitions 7.1, 7.3 and 7.4 (pp. 20–21), for the corresponding level bicategories of Segal categories and their composition choices.
