# Marx's important separators and FPT multiway cut

Marx introduced important separators, the minimal separators that leave as much as possible on one side, and showed that for vertex sets $X$ and $Y$ there are at most $4^{k^{2}}$ important separators of size $k$; consequently separating given terminals by deleting $k$ vertices is fixed-parameter tractable.

**Theorem (Marx, 2006).** Let $G = (V, E)$ be a finite undirected graph. For $S, X \subseteq V$ let $R(S, X)$ be the set of vertices reachable from $X \setminus S$ in $G - S$. For $X, Y \subseteq V$, a set $S \subseteq V$ is an *$(X,Y)$-separator* if $Y \cap R(S, X) = \emptyset$ (so $S \supseteq X \cap Y$); it is *minimal* if no proper subset is an $(X,Y)$-separator; an $(X,Y)$-separator $S'$ *dominates* $S$ if $|S'| \le |S|$ and $R(S, X) \subsetneq R(S', X)$; and $S$ is an *important* $(X,Y)$-separator if it is minimal and no $(X,Y)$-separator dominates it.

(1) For all $X, Y \subseteq V$ and every integer $k \ge 0$ there are at most $4^{k^{2}}$ important $(X,Y)$-separators of size $k$, and they can be enumerated in time polynomial in $|V|$ per separator.

(2) *Minimum Terminal Separation*: given $G$, a set $T \subseteq V$ of terminals and an integer $k$, decide whether some $S \subseteq V$ with $|S| \le k$ leaves no two vertices of $T \setminus S$ in the same connected component of $G - S$ (deleting a terminal is allowed). This problem is fixed-parameter tractable parameterized by $k$: it is solvable in time $f(k) \cdot |V|^{O(1)}$ for a computable function $f$. The same holds when terminals may not be deleted, and for the edge-deletion version.

(3) *Minimum Terminal Pair Separation*: given $G$, pairs $(s_1, t_1), \dots, (s_{\ell}, t_{\ell})$ and $k$, decide whether deleting at most $k$ vertices separates every pair. This problem, and its edge-deletion version, are fixed-parameter tractable parameterized by $k$ and $\ell$ together.

## Expansion

The counting bound is proved by induction on $k$. Fix an important separator $S$ of size $k$ and compare any other important separator $H$ of size $k$ with it: if $S \cap H \ne \emptyset$, then $H \setminus S$ is an important separator of size smaller than $k$ in the graph with the common vertices deleted; otherwise $H$ splits into parts that are important separators in the two graphs obtained by cutting along $S$, of sizes $\ell$ and $k - \ell$ with $1 \le \ell \le k-1$. The induction hypothesis then bounds the number of choices, and the same recursion enumerates all important separators. For Minimum Terminal Separation, a *pushing lemma* shows that for any terminal $t$ not yet separated, some optimal solution contains an important $(t, T \setminus \{t\})$-separator; branching over the boundedly many important separators of size at most $k$ gives a search tree whose size depends only on $k$. For terminal pairs, one guesses which terminals end up on the side of $s_1$ and applies the analogous pushing argument; the number of guesses depends only on $\ell$.

A formalization needs reachability sets, minimal separators and their domination order, the inductive counting argument, the pushing lemma, and the bounded search tree.

Key unstated prerequisites needed before this node is ready for formalization:

- Menger's theorem and the computation of a minimum $(X,Y)$-vertex separator with maximal reachable set by flow techniques.
- Testing whether a given $(X,Y)$-separator is important, by checking minimality and the nonexistence of a dominating separator with one vertex pushed.
- Pushing lemma: if $S$ separates the terminals, replacing the part of $S$ separating $t$ from $T \setminus \{t\}$ by an important separator dominating it yields a solution of at most the same size.
- Bounded search tree: branching into at most $k \cdot 4^{k^{2}}$ subproblems, each with parameter decreased by at least one.

## Depends on

None.

## Proof depends on

- [Menger's theorem for vertex cuts and internally disjoint paths](../../../GraphTheory/paths-cycles-connectivity/menger-s-theorem/menger-vertex-max-min.md)

## Sources

- D. Marx, "Parameterized graph separation problems", Theoretical Computer Science 351(3) (2006), 394–406, [https://doi.org/10.1016/j.tcs.2005.10.007](https://doi.org/10.1016/j.tcs.2005.10.007) (abstract; the counting lemma for important separators and the fixed-parameter tractability theorems for terminal separation and terminal pair separation in Section 2).
