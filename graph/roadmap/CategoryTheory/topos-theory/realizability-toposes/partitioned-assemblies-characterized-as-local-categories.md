# Categories of partitioned assemblies are the w.l.c.c. well-pointed local categories with a discrete generic object

Frey characterized the categories of partitioned assemblies over partial combinatory algebras, up to equivalence, by intrinsic properties of a category.

Here a PCA is a [partial combinatory algebra in Frey's sense](functionally-complete-discrete-combinatory-objects.md), for which the defining condition uses $\preceq$ in place of Kleene equality, and $\mathbf{PAsm}(A)$ is the category of [partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md) on $A$, defined as for classical PCAs; it is the category [$\mathbf{PAsm}(A, F_A)$](partitioned-assemblies-over-a-dco.md) of the DCO induced by $A$. Local categories, well-pointedness, separated, generic and discrete objects, and weak local cartesian closedness (w.l.c.c.) are as defined on the page on [local categories](local-categories.md).

**Theorem (Frey).** For a category $\mathcal C$ the following are equivalent:

1. $\mathcal C$ is equivalent to $\mathbf{PAsm}(A)$ for some PCA $A$;
2. $\mathcal C$ is a well-pointed local category with a discrete generic object, and $\mathcal C$ is weakly locally cartesian closed;
3. $\mathcal C$ is a local category with a discrete generic object that is separated, and $\mathcal C$ is w.l.c.c.

## Remarks

The source's claims beyond the statement above.

- The source's PCAs generalize the classical ones. By a theorem of Faber and van Oosten that the source cites, every PCA in this sense can be strictified, so the distinction is immaterial for this characterization (§1, p. 1).
- Through the exact completion, the characterization yields [one of realizability toposes](characterization-of-realizability-toposes.md) over PCAs (§1, p. 1; §4).

## Depends on

- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [Partitioned assemblies over a discrete combinatory object](partitioned-assemblies-over-a-dco.md)
- [Local categories](local-categories.md)

## Proof depends on

- [The discrete combinatory object of a partial combinatory algebra is shallow, cartesian and functionally complete](dco-of-a-pca-is-functionally-complete.md)
- [A shallow cartesian functionally complete discrete combinatory object comes from a partial combinatory algebra](functionally-complete-dcos-come-from-pcas.md)
- [Partitioned assemblies over shallow cartesian DCOs are the well-pointed local categories with a discrete generic object](partitioned-assemblies-over-shallow-cartesian-dcos.md), for item 2 without the w.l.c.c. condition.
- [A cartesian DCO is functionally complete exactly when its partitioned assemblies are weakly locally cartesian closed](functional-completeness-iff-weakly-lcc.md), for the w.l.c.c. condition.
- [A local category is well-pointed exactly when its objects are separated](well-pointed-local-iff-separated.md), for the equivalence of items 2 and 3.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Theorem 3.8 and Corollary 3.9 with their proofs, p. 12; the remark after Definition 3.1 on partitioned assemblies over PCAs, p. 8; and the introduction, p. 1. The source cites E. Faber and J. van Oosten, *Effective operations of type 2 in PCAs*, Computability 5(2) (2016) 127–146, Theorem 5.8 (not read; unverified), for the strictification.
