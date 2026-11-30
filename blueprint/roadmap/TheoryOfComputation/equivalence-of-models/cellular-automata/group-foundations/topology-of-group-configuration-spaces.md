# Topological background for configuration spaces

Let $G$ be a countable group and $A$ a finite nonempty set with the discrete topology. Equip the configuration space $A^G$ with the [product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md). Its compactness follows from [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md), and the topology has the following properties:

1. the [configuration space](group-configurations.md) $A^G$ is compact, Hausdorff, totally disconnected and
   metrizable;
2. every [cylinder](finite-patterns-and-cylinders.md) $V(x, \Omega)$ is open and closed, and for each
   $x \in A^G$ the cylinders $V(x, \Omega)$, $\Omega$ ranging over the finite subsets of $G$, form a neighborhood
   base at $x$;
3. for each $g \in G$ the map $x \mapsto gx$ is a homeomorphism of $A^G$, with inverse $x \mapsto g^{-1}x$.

**Proof sketch.** A finite discrete space is compact, so $A^G$ is compact by Tychonoff's theorem. The
cylinders $V(x, \Omega)$ are the basic open sets of the product topology at $x$, which gives the neighborhood base.
The complement of $V(x, \Omega)$ is the finite union of the cylinders $V(y, \Omega)$ with
$y|_\Omega \ne x|_\Omega$, so cylinders are closed. If $x \ne y$ then $x(h) \ne y(h)$ for some $h$, and
$V(x, \{h\})$, $V(y, \{h\})$ are disjoint clopen neighborhoods; hence $A^G$ is Hausdorff and totally
disconnected. Enumerate $G = \{g_0, g_1, \dots\}$ and put $d(x, y) = 2^{-n}$, where $n$ is the least index with
$x(g_n) \ne y(g_n)$, and $d(x, x) = 0$; its balls are cylinders over the sets $\{g_0, \dots, g_n\}$, so $d$ is a
metric inducing the prodiscrete topology. Finally $gV(x, \Omega) = V(gx, g\Omega)$: configurations that agree on
$\Omega$ have shifts by $g$ that agree on $g\Omega$, so $x \mapsto gx$ is continuous, and so is its inverse
$x \mapsto g^{-1}x$.

## Further reading

- [Configurations and translation shifts](group-configurations.md)
- [Finite patterns and cylinders](finite-patterns-and-cylinders.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §2.2 (the paragraphs after equation (2.2): neighborhood base, compactness, total disconnectedness, metrizability), §2.3 (last paragraph), §2.4 (last paragraph: continuity of the shift).
