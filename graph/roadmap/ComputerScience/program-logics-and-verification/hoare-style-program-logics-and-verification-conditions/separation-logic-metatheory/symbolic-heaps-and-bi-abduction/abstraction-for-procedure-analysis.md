# Abstraction of symbolic heaps for procedure analysis

An abstract state in the procedure analysis is a symbolic heap $H$ in a language $\mathrm{SH}$ with a choice of primitive predicates. Write $I(H)$ for its set of satisfying states. An abstraction is a map

$$a : \mathrm{SH} \to \mathrm{SH}, \qquad I(H) \subseteq I(a(H)) \quad (H \in \mathrm{SH}).$$

Here $a$ denotes the paper's $\mathrm{abstract}^{\#}$. Its image need not be finite. The inclusion says that every state described before abstraction is still described afterwards.

The notation builds on [Symbolic heaps with list segments](symbolic-heaps-with-list-segments.md), but the language and the choice of list predicate matter:

- A stack assigns values to a finite set of program variables and a disjoint countable set of logical variables. A heap is a finite partial map from a countably infinite set of locations into a value set containing those locations. Expressions are variables of either sort or constants.
- In $H=\exists\vec X.\,(\Pi\land\Sigma)$, the vector binds logical variables and may be empty. The pure part $\Pi$ conjoins heap-independent atoms; the spatial part $\Sigma$ combines spatial atoms, $\mathrm{emp}$ and $\mathit{true}$ by separating conjunction. Both parts admit $\mathit{true}$, which puts no restriction on the heap. A stack and heap belong to $I(H)$ if some assignment to $\vec X$ makes both parts hold.
- To form $H_1\ast H_2$, rename bound variables apart and away from free ones, collect the quantifiers, conjoin the pure parts and separate the spatial parts.
- The simple-list instance uses equality, disequality, points-to and list segments. Unlike the acyclic predicate, the segment of §3.1.2 allows $\mathrm{ls}(x,x)$ on a nonempty cycle as well as on the empty heap.

## Depends on

- [Symbolic heaps with list segments](symbolic-heaps-with-list-segments.md)

## Proof depends on

None.

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §§3.1.1–3.1.2, pp. 12–15 (syntax, semantics and list convention), §3.1.3, pp. 15–16 (abstraction), and §4.2.1, pp. 39–41 (abstract states).
