# Well-behaved and very well-behaved lenses

A lens pairs a function extracting an abstract view from a concrete source with a function putting an edited view back into the source; the round-trip laws say that unchanged views change nothing and that edits are stored faithfully.

Let $V$ be a set of views. A **lens** $l$ consists of a partial *get* function $l{\nearrow} : V \rightharpoonup V$ and a partial *putback* function $l{\searrow} : V \times V \rightharpoonup V$. Write $f(x) \sqsubseteq y$ when $f(x)$ is undefined or equals $y$. For $C, A \subseteq V$, $l$ is a **well-behaved lens from $C$ to $A$**, written $l \in C \rightleftharpoons A$, if $l{\nearrow}(C) \subseteq A$, $l{\searrow}(A \times C) \subseteq C$, and

$$l{\searrow}(l{\nearrow} c,\, c) \sqsubseteq c \quad (c \in C) \qquad \text{(GetPut)}$$

$$l{\nearrow}(l{\searrow}(a, c)) \sqsubseteq a \quad ((a, c) \in A \times C) \qquad \text{(PutGet)}$$

It is **very well behaved** if moreover

$$l{\searrow}(a',\, l{\searrow}(a, c)) \sqsubseteq l{\searrow}(a', c) \quad (a, a' \in A,\ c \in C) \qquad \text{(PutPut)}$$

and **total**, written $l \in C \Leftrightarrow A$, if $C \subseteq \operatorname{dom}(l{\nearrow})$ and $A \times C \subseteq \operatorname{dom}(l{\searrow})$. For total functions $\mathit{get} : S \to V$ and $\mathit{put} : S \to V \to S$ the laws read $\mathit{put}\,s\,(\mathit{get}\,s) = s$, $\mathit{get}\,(\mathit{put}\,s\,v) = v$ and $\mathit{put}\,(\mathit{put}\,s\,v')\,v = \mathit{put}\,s\,v$.

Without totality the laws are weak: for any get function mapping $C$ into $A$, a putback that is undefined everywhere, or defined only by $l{\searrow}(l{\nearrow} c, c) = c$ for $c \in C$, gives a lens in $C \rightleftharpoons A$.

Examples, with $C = \text{string} \times \text{int}$ and $A = \text{string}$:

- $l{\nearrow}(s, n) = s$ and $l{\searrow}(s', (s, n)) = (s', 0)$ satisfies PutGet but not GetPut, since putting back the unchanged view resets the number.
- $l{\nearrow}(s, n) = s$, with $l{\searrow}(s, (s', n)) = (s, n)$ if $s = s'$ and $(s, n+1)$ otherwise (a version counter), is well behaved but not very well behaved: two successive changes add $2$ to the counter, one direct change adds $1$.
- With $C = \text{string}$ and $A = \text{string} \times \text{int}$, $l{\nearrow} s = (s, 0)$ and $l{\searrow}((s', n), s) = s'$ satisfies GetPut but not PutGet, since the number in the view is lost.

## Remarks

The source's claims beyond the statement above. It says that nearly all of its lens combinators are very well behaved when their lens arguments are, with map, flatten, merge, and conditionals as the exceptions (Section 4, p. 12 of the authors' final version). It then shows explicitly that map and flatten fail PutPut (Section 5, p. 22, and Section 9, p. 48). These observations explain which of the source's well-behaved lens combinators do and do not belong to the very-well-behaved class defined on this page.

## Depends on

None.

## Proof depends on

None.

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007](https://doi.org/10.1145/1232420.1232424): Section 3, Definition 3.1 (lenses), Definition 3.2 (well-behaved lenses; GetPut and PutGet; the three examples), the PutPut law and very well-behaved lenses, Definition 3.3 (totality) and footnote 3 (well-behavedness is trivial without totality)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 1: the laws for total functions $\mathit{get}$ and $\mathit{put}$, and the classes of well-behaved and very well-behaved lenses
- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version — readable copy](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf): Section 4 (p. 12) for the very-well-behaved combinators and exceptions, Section 5 (p. 22) for map's PutPut failure, and Section 9 (p. 48) for flatten's PutPut failure
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
