# Simplicial Methods

## Mathematical overview

Start with [simplicial sets](simplicial-set.md). A simplicial set records sets of $n$-simplices for all $n$; the face maps restrict to faces, and the degeneracy maps come from repeating an index. The standard simplicial $n$-simplex $\Delta^n$ has the order-preserving maps $[m]\to[n]$ as its $m$-simplices. Giving a map $\Delta^n\to K$ amounts to choosing an $n$-simplex of $K$. The [nerve of a category](../../simplicial-homotopy-theory/nerve-of-category.md) is one way to make a simplicial set: its simplices are strings of composable arrows, and its inner face maps compose adjacent arrows. The [broader simplicial homotopy theory topic](../../simplicial-homotopy-theory/README.md) collects other uses of these constructions; the route here focuses on spaces.

### Realization and the singular complex

Geometric realization turns a simplicial set $K$ into a space $|K|$ by gluing a geometric simplex for each simplex of $K$ according to its face and degeneracy maps. In the other direction, the singular simplicial set $\operatorname{Sing}(X)$ of a space $X$ takes all continuous maps from the geometric $n$-simplex to $X$ as its $n$-simplices. The constructions are adjoint, not inverse on the nose: a continuous map $|K|\to X$ is the same data as a simplicial map $K\to\operatorname{Sing}(X)$.

### The Kan condition

The horn $\Lambda_i^n\subseteq\Delta^n$ consists of all codimension-one faces except the one opposite vertex $i$. A [Kan complex](kan-complex.md) extends every map out of a horn to the full simplex, for $n\ge 1$ and every $i$, including the outer cases $i=0,n$. The singular simplicial set of any space is Kan: a map from the realized horn extends by precomposing with a retraction of the geometric simplex onto that horn. By contrast, a [quasicategory](../../../CategoryTheory/infinity-categories/quasicategories/README.md) only requires fillers for the inner horns $0 < i < n$.

In the Kan–Quillen model structure, a weak homotopy equivalence is a map whose realization induces a bijection on path components and isomorphisms on all based homotopy groups. Kan complexes are the fibrant objects: any simplicial set can be replaced by a weakly equivalent Kan complex. The evaluation map $|\operatorname{Sing}(X)|\to X$ is a weak homotopy equivalence, so the singular Kan complex represents the weak homotopy type of $X$.

The [strict fiber](simplicial-sets/README.md) of a map over a vertex is a pullback, not in general a homotopy fiber. Over a Kan base, replace the map by a Kan fibration before taking the strict fiber to compute the homotopy fiber. For the general language of weak equivalence and replacement, continue to [Homotopy Theory](../README.md).

### The walking arrow

Let $[1]$ be the category with two objects and one nonidentity arrow $0\to1$. Its nerve is $N([1])=\Delta^1$: a functor $[n]\to[1]$ is exactly an order-preserving map. Like any ordinary nerve it fills all inner horns, but it cannot fill the outer horn $\Lambda_0^2\to\Delta^1$ that sends the edges $01$ and $02$ to $0\to1$ and $\mathrm{id}_0$, respectively. The missing edge $12$ would have to be an arrow $1\to0$.

Nevertheless, the realization is the interval $[0,1]$, which contracts by $(x,t)\mapsto(1-t)x$. The collapse $\Delta^1\to\Delta^0$ is therefore a weak homotopy equivalence, but not a categorical equivalence: on homotopy categories it is $[1]\to[0]$, not an equivalence. The core keeps the invertible data already present; groupoid completion instead makes all arrows invertible. See [Core and groupoid completion](../../../CategoryTheory/infinity-categories/quasicategories/README.md#core-and-groupoid-completion) for the categorical account.

### Sources

Paul G. Goerss and John F. Jardine, [*Simplicial Homotopy Theory*](https://link.springer.com/book/10.1007/978-3-0346-0189-4), Chapter I: §1, “Basic definitions” (p. 3), including Examples 1.4 and 1.7 for the nerve and the standard simplex; §2, “Realization” (p. 7), especially Proposition 2.2 for the adjunction; §3, “Kan complexes” (p. 9), especially Lemma 3.3 for singular complexes. The model structure and comparison with spaces are in §11 (p. 59), Theorems 11.3 and 11.4.

J. Peter May, *Simplicial Objects in Algebraic Topology* (University of Chicago Press), Chapter I, §3, “Homotopy of Kan complexes,” for homotopies within the simplicial model, and Chapter III, §§14–16, for realization, its adjunction, and comparison with spaces.

## Contents

- [Simplicial set](simplicial-set.md)
- [Kan complex](kan-complex.md)
- [Strict fibers of simplicial maps](simplicial-sets/README.md)
