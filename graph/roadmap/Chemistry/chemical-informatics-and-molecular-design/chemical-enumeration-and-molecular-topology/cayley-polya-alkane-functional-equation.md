# Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes

The generating function of alkyl radicals satisfies Pólya's equation $A(x)=1+\tfrac x6\big(A(x)^3+3A(x)A(x^2)+2A(x^3)\big)$, and the dissymmetry theorem turns it into an explicit generating function for constitutional alkane isomers $\mathrm C_n\mathrm H_{2n+2}$.

Model alkanes by their carbon skeletons: an *alkane tree* with $n\ge1$ vertices is an unlabeled tree in which every vertex has degree at most $4$ (hydrogens are implicit, so the tree determines the constitutional isomer of $\mathrm C_n\mathrm H_{2n+2}$; stereoisomers are not distinguished). An *alkyl radical* with $n\ge1$ carbons is an unlabeled rooted tree with $n$ vertices in which every vertex has at most $3$ children; the empty radical ($n=0$) stands for a hydrogen atom. Let $a_n$ and $c_n$ be the numbers of alkyl radicals and of alkane trees with $n$ carbons, $A(x)=\sum_{n\ge0}a_nx^n$ and $C(x)=\sum_{n\ge1}c_nx^n$. For a permutation group $G$ of degree $d$ with cycle index $Z(G)$, write $Z(G;f(x))$ for $Z(G)$ with each power-sum variable $s_k$ replaced by $f(x^k)$; in particular

$$Z(S_3;f)=\tfrac16\big(f(x)^3+3f(x)f(x^2)+2f(x^3)\big),$$

$$Z(S_4;f)=\tfrac1{24}\big(f(x)^4+6f(x)^2f(x^2)+3f(x^2)^2+8f(x)f(x^3)+6f(x^4)\big).$$

**Theorem.** As formal power series with nonnegative integer coefficients,

$$A(x)=1+x\,Z\big(S_3;A(x)\big),$$

which determines $A$ uniquely, and

$$C(x)=x\,Z\big(S_4;A(x)\big)-\tfrac12\Big(\big(A(x)-1\big)^2-\big(A(x^2)-1\big)\Big).$$

Hence $(a_n)_{n\ge0}=1,1,1,2,4,8,17,39,\dots$ and $(c_n)_{n\ge1}=1,1,1,2,3,5,9,18,35,75,\dots$ (for example two butanes and three pentanes).

## Context

Undergraduate-to-graduate combinatorics with its historical origin in chemistry: Cayley counted alkane isomers by counting trees, and Pólya's enumeration theorem made the count systematic. The dissymmetry theorem (vertex-rooted plus edge-rooted minus arc-rooted trees count each tree once) is the standard way to pass from rooted to unrooted counts. The asymptotic growth of $a_n$ and $c_n$ is in [Otter's asymptotic enumeration theorem for alkanes](otter-asymptotic-alkane-enumeration.md).

## Depends on

None.

## Proof depends on

- [Burnside's lemma: counting orbits by fixed points](../../../GroupTheory/permutation-groups/finite-permutation-groups/burnside-s-lemma/burnside-lemma.md)
- [Ordinary generating function of a multiset class](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-generating-function.md)

## Expansion

An alkyl radical is either empty or a root carbon carrying an unordered multiset of three radicals (empty ones meaning hydrogens), and Pólya's theorem counts multisets of size $3$ from a weighted class by $Z(S_3;A)$, giving the first equation; comparing coefficients shows $a_n$ is determined by $a_0,\dots,a_{n-1}$. For an unrooted tree, the dissymmetry theorem says that rooting at a vertex, at an edge, or at an oriented edge, the counts satisfy $c=c_{\mathrm v}+c_{\mathrm e}-c_{\vec{\mathrm e}}$, because for every tree the numbers of orbits of its automorphism group on vertices, on edges and on oriented edges satisfy $o_{\mathrm v}+o_{\mathrm e}-o_{\vec{\mathrm e}}=1$ (proved by induction, stripping leaves, down to the centre, a vertex or an edge). Here $c_{\mathrm v}=xZ(S_4;A)$ (a carbon with four substituents), $c_{\mathrm e}=Z(S_2;A-1)=\tfrac12\big((A-1)^2+A(x^2)-1\big)$ (an unordered pair of nonempty radicals) and $c_{\vec{\mathrm e}}=(A-1)^2$ (an ordered pair).

[Burnside's lemma](../../../GroupTheory/permutation-groups/finite-permutation-groups/burnside-s-lemma/burnside-lemma.md) and the [multiset generating function](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-generating-function.md) are the existing ingredients. What a good expansion still adds, as pages of their own, is Pólya's cycle-index formula for multisets of a fixed size $k$ from a weighted class, $Z(S_k;f)$, which Burnside's lemma gives by counting functions constant on cycles, and the dissymmetry theorem for unlabeled trees, $o_{\mathrm v}+o_{\mathrm e}-o_{\vec{\mathrm e}}=1$ for the automorphism orbits of every finite tree.

## Sources

- A. Cayley, *Ueber die analytischen Figuren, welche in der Mathematik Bäume genannt werden und ihre Anwendung auf die Theorie chemischer Verbindungen*, Berichte der deutschen chemischen Gesellschaft 8 (1875), no. 2, 1056–1059. <https://doi.org/10.1002/cber.18750080252>
- Georg Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*, Acta Mathematica 68 (1937), 145–254, the chapter on chemical compounds (translated in Pólya–Read below, pp. 58–74; the page locator within the original was not checked against a copy). <https://doi.org/10.1007/bf02546665>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987, chapters *Graphs*, pp. 32–57, and *Chemical Compounds*, pp. 58–74. <https://doi.org/10.1007/978-1-4612-4664-0>
