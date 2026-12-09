# Quasicategories

## From composable arrows to inner horns

A [quasicategory](quasi-category.md) is a simplicial set with a filler for each inner horn $\Lambda_i^n\subseteq\Delta^n$, where $0 < i < n$. The horn contains all the codimension-one faces except the $i$th. In dimension two, the inner horn specifies two composable edges. A filler supplies a composite edge and a triangle witnessing composition. Higher simplices encode coherences among the choices of composition; there is no requirement that a particular filler be unique.

The [nerve of an ordinary category](../../../Topology/simplicial-homotopy-theory/nerve-of-category.md) has unique inner horn fillers: its simplices record strings of composable arrows, and the intermediate composite is the ordinary one. At the other extreme, a [Kan complex](../../../Topology/homotopical-algebra/simplicial-methods/kan-complex.md) also fills the outer horns. As a quasicategory it models a space, with all arrows invertible up to homotopy.

## The walking arrow

Let $[1]$ have two objects, $0$ and $1$, and one nonidentity arrow $u\colon 0\to 1$. Its nerve is $\Delta^1$. The [outer horn calculation in Simplicial Methods](../../../Topology/homotopical-algebra/simplicial-methods/README.md#the-walking-arrow) shows why this nerve is a quasicategory but not a Kan complex. Its geometric realization contracts, so the collapse $\Delta^1\to\Delta^0$ is a weak homotopy equivalence.

As a functor it is not fully faithful: the mapping space from $1$ to $0$ is empty in $N([1])$, whereas the endomorphism space of the sole object in $\Delta^0$ is a point. An equivalence of quasicategories must induce equivalences on mapping spaces; it must also be essentially surjective on the homotopy category. This example loses a categorical distinction even though the two realizations have the same homotopy type.

## Core and groupoid completion

In a quasicategory $C$, an equivalence edge is one whose class is invertible in the homotopy category $hC$. The **core** $C^\simeq$ is the maximal Kan subcomplex: it retains all objects and exactly those simplices all of whose edges are equivalences. It does not add inverses to other arrows. A functor from a space to $C$ factors through the core, because every arrow of the source is an equivalence.

The **groupoid completion** goes the other way: it sends $C$ to a space by universally inverting *all* its arrows. It serves maps from $C$ to spaces, rather than maps from spaces to $C$. The homotopy type of the geometric realization of $C$ models this completion. For $C=N([1])$, the core is two discrete points, whereas groupoid completion makes $u$ invertible and gives a contractible space. Taking the core, making all arrows invertible, and passing to the homotopy category are three different operations.

## Equivalences and lifting

The [cores and equivalences reading direction](quasicategory-core-equivalences.md) separates three tests: recognizing an equivalence edge inside one quasicategory, checking whether a map lifts the specified horns or equivalences, and checking whether a natural transformation is an equivalence by looking at its components. An inner fibration is a condition on a map, not another name for an equivalence. For other presentations of the same $(\infty,1)$-categorical theory, continue to [simplicial categories and complete Segal spaces](../models/README.md).

## Contents

- [Quasi-categories and inner horn fillers](quasi-category.md)
- [Quasicategory cores, equivalences and lifting](quasicategory-core-equivalences.md)

## Sources

André Joyal, [*Quasi-categories and Kan complexes*](https://doi.org/10.1016/S0022-4049(02)00135-4), *Journal of Pure and Applied Algebra* 175 (2002), 207–222, for equivalence edges and the relationship between the two horn conditions.

Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Definition 1.1.2.4 for quasicategories, §1.2.3 for the homotopy category, and Propositions 1.2.4.3 and 1.2.5.3 for equivalence edges and the maximal Kan complex.

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory*](https://elements-book.github.io/elements.pdf), §1.1 for quasicategories and §12.1 for cores in the model-independent setting.

Charles Rezk, [*Introduction to Quasicategories*](https://rezk.web.illinois.edu/quasicats.pdf), §§52–55 in the October 2026 version, for weak homotopy equivalence, the Kan–Quillen model structure, and groupoid completion.
