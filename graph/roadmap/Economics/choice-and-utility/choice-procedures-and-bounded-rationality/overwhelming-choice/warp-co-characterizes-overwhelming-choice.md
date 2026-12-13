# WARP under choice overload characterizes overwhelming choice

Let $X$ be a finite, nonempty set and $\mathcal X$ the set of its nonempty subsets. A _choice function_ is a map $c : \mathcal X \to X$ with $c(S) \in S$ for every $S \in \mathcal X$. A map $\Gamma : \mathcal X \to \mathcal X$ with $\Gamma(S) \subseteq S$ is a _competition filter_ if $x \in S \subseteq T$ and $x \in \Gamma(T)$ imply $x \in \Gamma(S)$. A choice function $c$ is an _overwhelming choice_ if there are a strict linear order $\succ$ on $X$ and a competition filter $\Gamma$ with $c(S)$ the $\succ$-greatest element of $\Gamma(S)$ for every $S \in \mathcal X$. Here $x \succ y$ means that $x$ is preferred to $y$, and being $\succ$-greatest means belonging to the consideration set and being preferred to each of its other elements. The choice function satisfies _WARP under choice overload_ (WARP-CO) if for every $S \in \mathcal X$ there is $b^* \in S$ such that for every $T \in \mathcal X$ containing $b^*$: if $c(T) \in S$ and $b^* = c(T')$ for some superset $T'$ of $T$, then $c(T) = b^*$.

**Theorem.** A choice function satisfies WARP-CO if and only if it is an overwhelming choice.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

The source's proof uses the Szpilrajn extension theorem (E. Szpilrajn, 1930: every partial order on a set extends to a linear order).

## Sources

- J. S. Lleras, Y. Masatlioglu, D. Nakajima and E. Y. Ozbay, "When more is less: limited consideration", *Journal of Economic Theory* 170 (2017), 70–85, <https://doi.org/10.1016/j.jet.2017.04.004>, Section 2: choice with limited consideration, competition filters, the overwhelming choice model, WARP and WARP-CO, Theorem 1, pp. 74–76. Read in the published article's text as retained crawl-rendered text of the author posting. The proof (Lemma 1 and Theorem 1) defines $x \mathrel P y$ when $x = c(S)$ and $y = c(T)$ for some $S \subseteq T$ containing $x$ and $y$, shows that WARP-CO is equivalent to acyclicity of the transitive closure of $P$, extends that closure to a strict linear order (Szpilrajn's theorem), and takes as consideration set of $S$ the elements chosen from some superset of $S$.
