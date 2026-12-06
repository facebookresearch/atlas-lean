# Sheaves for a Lawvere–Tierney topology

Let $\mathcal E$ be an elementary topos and $j$ a Lawvere–Tierney topology on $\mathcal E$. An object $F$
of $\mathcal E$ is a **$j$-sheaf** if for every $j$-dense monomorphism $m:A\rightarrowtail E$,
composition with $m$ is a bijection

$$
m^*:\mathrm{Hom}_{\mathcal E}(E,F)\xrightarrow{\ \sim\ }\mathrm{Hom}_{\mathcal E}(A,F),
$$

so that every map from a dense subobject of $E$ into $F$ extends uniquely to $E$; it is **$j$-separated**
if each such $m^*$ is injective. The $j$-sheaves form a full subcategory $\mathrm{Sh}_j(\mathcal E)$ of
$\mathcal E$.

## Depends on

- [Lawvere–Tierney topology](lawvere-tierney-topology.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §V.2, the Definition of $j$-sheaves, (2)–(4).
