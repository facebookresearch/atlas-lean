# Kratsch–Wahlström representative-set kernels

Kratsch and Wahlström used representative sets in linear matroids, in particular gammoids, to give randomized polynomial kernels for Almost 2-SAT and for several cut problems, including Multiway Cut with deletable terminals and Multiway Cut with a bounded number of terminals.

**Theorem (Kratsch and Wahlström, 2020).** For a parameterized problem $L \subseteq \Sigma^{\ast} \times \mathbb{N}$, a *randomized polynomial kernel* is a randomized polynomial-time algorithm that maps $(x, k)$ to $(x', k')$ with $|x'|, k' \le q(k)$ for a fixed polynomial $q$, such that $(x', k')$ is equivalent to $(x, k)$ with probability at least $\frac{1}{2}$; the source's kernels fail either with probability exponentially small in the input size or with one-sided error (no-instances possibly mapped to yes-instances). The following problems have randomized polynomial kernels:

(1) *Almost 2-SAT*: given a CNF formula $F$ whose clauses have at most two literals and an integer $k$, can $F$ be made satisfiable by deleting at most $k$ clauses? Here the kernel has failure probability exponentially small in the input size.

(2) *Multiway Cut with deletable terminals*: given a finite undirected graph $G$, a set $T$ of terminals and $k$, is there a set $S$ of at most $k$ vertices (possibly terminals) such that no two vertices of $T \setminus S$ are connected in $G - S$?

(3) For every fixed integer $s \ge 1$, *$s$-Multiway Cut*: the same question with $|T| = s$ and $S$ required to avoid $T$; and *$s$-Multicut*, with $s$ terminal pairs to be separated by deleting at most $k$ non-terminal vertices. Here the kernel size is polynomial in $k$ for each fixed $s$.

## Expansion

The main tool is the *representative sets lemma* of Lovász and Marx: for a linear matroid of rank $r$ given by a matrix over a field $\mathbb{F}$ and a family $\mathcal{S}$ of independent $p$-sets, there is a subfamily $\hat{\mathcal{S}} \subseteq \mathcal{S}$ of size at most $\binom{r+p}{p}$ that *represents* $\mathcal{S}$: for every set $Y$ of size at most $r - p$, if some member of $\mathcal{S}$ is disjoint from $Y$ with union independent, then so is some member of $\hat{\mathcal{S}}$. It can be computed with a number of field operations polynomial in $|\mathcal{S}|$, in $\binom{r+p}{p}$ and in the size of the representation (it works in the $p$-th exterior power of the row space, of dimension $\binom{r+p}{p}$-type); this is polynomial in the kernels below because $p$ is bounded by a constant (or by $s + 1$ for fixed $s$) and $r$ is polynomial in $k$. The cut problems are encoded by *gammoids*, whose independent sets are vertex sets linked to a source set by vertex-disjoint paths; gammoids have linear representations over a field of size exponential in the input length, obtained by a randomized polynomial-time algorithm, which is the only source of randomness.

For Almost 2-SAT, the problem is reduced to a cut problem in which pairs of vertices act as sinks, and representative sets shrink the set of relevant pairs to polynomially many in $k$. For the multiway cut variants, representative sets do not bound the union of all optimal solutions, which can be unbounded (for two undeletable terminals joined by a long path, every internal vertex is an optimal cut of size one); instead they identify a set $Z$ of size polynomial in $k$ (for fixed $s$) that contains some optimal solution, after the source's reductions. Every vertex outside $Z$ can be made undeletable and then bypassed (its neighbourhood turned into a clique) without changing the answer, and iterating these steps reduces the graph to size polynomial in $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Representative sets lemma (Lovász, Marx) with the stated dependence of its computation on $\binom{r+p}{p}$ and the representation.
- Gammoids and their randomized linear representation with exponentially small failure probability.
- Menger's theorem relating disjoint paths and vertex cuts, used to express cut conditions as independence in a gammoid.
- The source's lemma producing a polynomial-size set containing an optimal solution, and the safeness of making vertices outside it undeletable and bypassing them.

## Depends on

- [Parameterized problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/param-problem.md)

## Proof depends on

- [Parameterized problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/param-problem.md)
- [Menger's theorem for vertex cuts and internally disjoint paths](../../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/menger-vertex-max-min.md)
- [Nemhauser–Trotter and crown decomposition $2k$-vertex kernel for Vertex Cover](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/nemhauser-trotter-and-crown-linear-kernel-vertex-cover.md)

## Sources

- S. Kratsch and M. Wahlström, "Representative sets and irrelevant vertices: new tools for kernelization", Journal of the ACM 67(3) (2020), Article 16, 1–50, [https://doi.org/10.1145/3390887](https://doi.org/10.1145/3390887) (main theorems giving randomized polynomial kernels for Almost 2-SAT, Multiway Cut with deletable terminals, $s$-Multiway Cut and $s$-Multicut, stated in Section 1; the representative-set and irrelevant-vertex lemmas in the body).
