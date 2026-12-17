# Bodlaender–Downey–Fellows–Hermelin OR-composition framework

Bodlaender, Downey, Fellows and Hermelin showed that a parameterized problem with an OR-composition algorithm whose unparameterized version is NP-complete has no polynomial kernel unless NP-complete problems are distillable; with Fortnow and Santhanam's theorem this rules out polynomial kernels for $k$-Path and many others.

**Theorem (Bodlaender, Downey, Fellows and Hermelin, 2009).** A *parameterized problem* is a set $L \subseteq \Sigma^{\ast} \times \mathbb{N}$; its *unparameterized version* is $\tilde{L} = \{ x \# 1^{k} : (x, k) \in L \}$ with a fresh separator symbol $\#$. A *polynomial kernel* for $L$ is a polynomial-time algorithm mapping $(x, k)$ to $(x', k')$ with $(x,k) \in L \iff (x', k') \in L$ and $|x'|, k' \le q(k)$ for a fixed polynomial $q$. A *composition algorithm* for $L$ receives $(x_1, k), \dots, (x_t, k)$ (same $k$), runs in time polynomial in $\sum_i |x_i| + k$, and outputs $(y, k')$ with $k'$ bounded by a polynomial in $k$ and $(y, k') \in L$ if and only if $(x_i, k) \in L$ for some $i$. A *distillation algorithm* for a language $A \subseteq \Sigma^{\ast}$ receives $x_1, \dots, x_t$, runs in time polynomial in $\sum_i |x_i|$, and outputs $y$ with $|y|$ bounded by a polynomial in $\max_i |x_i|$ and $y \in A$ if and only if $x_i \in A$ for some $i$.

(1) If $L$ has a composition algorithm, $\tilde{L}$ is NP-complete, and $L$ has a polynomial kernel, then $\tilde{L}$ has a distillation algorithm.

(2) Consequently, unless every NP-complete language has a distillation algorithm, none of the following has a polynomial kernel: $k$-Path (does a graph contain a simple path on $k$ vertices?), $k$-Cycle, $k$-Exact Cycle, $k$-Short Cheap Tour, $k$-Graph Minor Order Test, $k$-Bounded Treewidth Subgraph Test, $k$-Planar Graph Subgraph Test and Induced Subgraph Test, $(k, \sigma)$-Short Nondeterministic Turing Machine Computation, and Independent Set, Clique and Dominating Set parameterized by the treewidth of the input graph.

(3) Since a distillation algorithm for an NP-complete language would make OR-SAT compressible, which by the theorem of Fortnow and Santhanam implies $\mathsf{NP} \subseteq \mathsf{coNP}/\mathrm{poly}$, the problems in (2) have no polynomial kernels unless $\mathsf{NP} \subseteq \mathsf{coNP}/\mathrm{poly}$, in which case the polynomial-time hierarchy collapses to its third level.

## Expansion

For (1), given instances $x_1, \dots, x_t$ of $\tilde{L}$, decode them as $(x_i, k_i)$ (ill-formed strings are no-instances), group them by the value of the parameter, and apply the composition algorithm to each group, obtaining at most $\max_i k_i \le \max_i |x_i|$ instances $(y_j, k'_j)$ with $k'_j$ polynomial in $\max_i |x_i|$. The polynomial kernel shrinks each to size polynomial in $\max_i |x_i|$; their OR is expressed as a single instance of $\tilde{L}$ of polynomial size by the NP-completeness of $\tilde{L}$ (reduce the OR of the kernelized instances, an NP statement, to $\tilde{L}$). For (2), each listed problem is shown compositional, typically by disjoint union: a graph has a $k$-path if and only if one of the components of a disjoint union of graphs does, and the unparameterized versions are NP-complete; treewidth-parameterized problems use refinement variants that are compositional. Item (3) combines (1)–(2) with the theorem that OR-SAT is not compressible unless $\mathsf{NP} \subseteq \mathsf{coNP}/\mathrm{poly}$.

A formalization needs parameterized problems, kernels, composition and distillation algorithms, the proof of (1), the disjoint-union composition for $k$-Path and the other listed problems, and the Fortnow–Santhanam theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Parameterized problems, their unparameterized versions with unary parameter, and polynomial kernels.
- Composition-plus-kernel lemma (item (1)), including the grouping of instances by parameter value.
- Disjoint-union lemma: if $(G_1 \cup G_2, k) \in L$ exactly when $(G_1, k) \in L$ or $(G_2, k) \in L$, then $L$ is compositional.
- Fortnow–Santhanam theorem: if OR-SAT is compressible then $\mathsf{NP} \subseteq \mathsf{coNP}/\mathrm{poly}$.

## Depends on

- [Parameterized problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/param-problem.md)
- [OR-SAT is not compressible unless NP ⊆ coNP/poly](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/or-sat-is-not-compressible-unless-np-in-conp-poly.md)

## Proof depends on

- [Parameterized problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/param-problem.md)
- [OR-SAT is not compressible unless NP ⊆ coNP/poly](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/or-sat-is-not-compressible-unless-np-in-conp-poly.md)
- [Instance compression of parametric problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/instance-compression-of-parametric-problems.md)

## Sources

- H. L. Bodlaender, R. G. Downey, M. R. Fellows and D. Hermelin, "On problems without polynomial kernels", Journal of Computer and System Sciences 75(8) (2009), 423–434, [https://doi.org/10.1016/j.jcss.2009.04.001](https://doi.org/10.1016/j.jcss.2009.04.001) (definitions of distillation and composition, the composition-plus-kernel lemma and the list of problems without polynomial kernels unless NP-complete problems are distillable, as stated in the abstract and Section 1).
- L. Fortnow and R. Santhanam, "Infeasibility of instance compression and succinct PCPs for NP", Journal of Computer and System Sciences 77(1) (2011), 91–106, [https://doi.org/10.1016/j.jcss.2010.06.007](https://doi.org/10.1016/j.jcss.2010.06.007) (main theorem, as stated in the abstract: OR-SAT is not compressible unless $\mathsf{NP} \subseteq \mathsf{coNP}/\mathrm{poly}$).
