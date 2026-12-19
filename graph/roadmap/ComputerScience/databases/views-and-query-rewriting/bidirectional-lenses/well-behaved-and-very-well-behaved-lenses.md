# Well-behaved and very well-behaved lenses

A lens pairs a function extracting an abstract view from a concrete source with a function putting an edited view back into the source; the round-trip laws say that unchanged views change nothing and that edits are stored faithfully.

Let $S$ be a type of sources and $V$ a type of views. A **partial lens** $l$ from $S$ to $V$ consists of a partial *get* function $l{\nearrow} : S \rightharpoonup V$ and a partial *putback* function $l{\searrow}$, which takes a view $a \in V$ and a source $c \in S$ and may return a source $l{\searrow}(a, c) \in S$. No law or totality condition is imposed on the two operations. For partial values $x$ and $y$, write $x \sqsubseteq y$ when $x$ is undefined, or $x$ and $y$ are both defined and equal; when $y$ is defined this says that $x$ is undefined or equals $y$. A composite such as $l{\searrow}(l{\nearrow} c, c)$ is defined only when both of its steps are.

For $C \subseteq S$ and $A \subseteq V$, $l$ is a **well-behaved lens from $C$ to $A$** if

- (Get) for every $c \in C$, if $l{\nearrow} c$ is defined then $l{\nearrow} c \in A$;
- (Put) for every $a \in A$ and $c \in C$, if $l{\searrow}(a, c)$ is defined then $l{\searrow}(a, c) \in C$;
- (GetPut) $l{\searrow}(l{\nearrow} c,\, c) \sqsubseteq c$ for every $c \in C$;
- (PutGet) $l{\nearrow}(l{\searrow}(a, c)) \sqsubseteq a$ for every $a \in A$ and $c \in C$.

It is **very well behaved from $C$ to $A$** if it is well behaved from $C$ to $A$ and moreover

- (PutPut) $l{\searrow}(a',\, l{\searrow}(a, c)) \sqsubseteq l{\searrow}(a', c)$ for all $a, a' \in A$ and $c \in C$: if both successive putbacks are defined, then putting just $a'$ into $c$ is defined with the same result. The reverse implication is not required.

## Remarks

The source's claims beyond the statement above.

- Of the trivial cases: "every $l$ is trivially a well-behaved lens from $\emptyset$ to $\emptyset$, while the everywhere-undefined lens belongs to $C \rightleftharpoons A$ for every $C$ and $A$" (Foster et al., Definition 3.2 and the text after it).
- Of totality: "A lens $l \in C \rightleftharpoons A$ is said to be total, written $l \in C \Longleftrightarrow A$, if $C \subseteq \operatorname{dom}(l{\nearrow})$ and $A \times C \subseteq \operatorname{dom}(l{\searrow})$" (Definition 3.3), and "well-behavedness is rather trivial in the absence of totality: for any function $l{\nearrow}$ from $C$ to $A$, we can obtain a well-behaved lens by taking $l{\searrow}$ to be undefined on all inputs—or, slightly less trivially, to be defined only on inputs of the form $(l{\nearrow} c, c)$" (footnote 3).
- Of the examples, with $C = \text{string} \times \text{int}$ and $A = \text{string}$: the lens with "$l{\nearrow}(s, n) = s$ $\quad l{\searrow}(s', (s, n)) = (s', 0)$" is "a lens satisfying PutGet but not GetPut", and the version-number lens with $l{\nearrow}(s, n) = s$ and $l{\searrow}(s, (s', n))$ equal to $(s, n)$ if $s = s'$ and to $(s, n+1)$ if $s \ne s'$ "satisfies both GetPut and PutGet but not PutPut". With $C = \text{string}$ and $A = \text{string} \times \text{int}$, the lens with "$l{\nearrow} s = (s, 0)$ $\quad l{\searrow}((s', n), s) = s'$" is "a lens satisfying GetPut but not PutGet" (text after Definition 3.2).
- For total functions $\mathit{get}$ and $\mathit{put}$ on the whole types, well-behavedness is [exactly the two round-trip equations](../of-total-well-behaved-on-iff.md) $\mathit{put}\,(\mathit{get}\,s)\,s = s$ and $\mathit{get}\,(\mathit{put}\,v\,s) = v$, and very well-behavedness [adds the last-write-wins equation](../of-total-very-well-behaved-on-iff.md) $\mathit{put}\,v'\,(\mathit{put}\,v\,s) = \mathit{put}\,v'\,s$ (Fischer, Hu and Pacheco, Section 1).

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007](https://doi.org/10.1145/1232420.1232424): Section 3, Definition 3.1 (lenses), Definition 3.2 (well-behaved lenses; GetPut and PutGet; the three examples), the PutPut law and very well-behaved lenses, Definition 3.3 (totality) and footnote 3 (well-behavedness is trivial without totality)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223](https://doi.org/10.1007/978-3-319-19797-5_10): Section 1: the laws for total functions $\mathit{get}$ and $\mathit{put}$, and the classes of well-behaved and very well-behaved lenses
- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version — readable copy](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf)
- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)
