# Unlabeled sample compression schemes can require size larger than the VC dimension

Pálvölgyi and Tardos exhibited a five-point concept class of VC dimension two with no unlabeled sample compression scheme of size two, disproving the conjecture that unlabeled compression of size equal to the VC dimension always exists.

**Theorem (Pálvölgyi–Tardos, 2020).** An unlabeled sample compression scheme of size $k$ for a class $C \subseteq \{0,1\}^X$ over a finite set $X$ consists of a compression map that sends every pair $(S, c|_S)$, with $S \subseteq X$ and $c \in C$, to a subset of $S$ of size at most $k$, and a reconstruction map that sends each subset $A \subseteq X$ of size at most $k$ to a function $X \to \{0,1\}$ (not necessarily in $C$), such that the reconstruction of the compressed set agrees with $c$ on all of $S$. Pálvölgyi and Tardos construct a class $C_5$ over a $5$-point set $X$ with $\mathrm{VC}(C_5) = 2$ that has no unlabeled sample compression scheme of size $2$ (its smallest unlabeled compression size is $3$). In particular, the conjecture of Kuzmin and Warmuth that every class of VC dimension $d$ has an unlabeled compression scheme of size $d$ is false.

## Expansion

Since reconstructions may be arbitrary functions, an unlabeled scheme of size $2$ on a $5$-point set assigns to each of the $\binom{5}{\le 2} = 16$ subsets a function, and every concept of $C_5$ restricted to every subset $S$ must be recovered from some subset of $S$ of size at most $2$. Pálvölgyi and Tardos choose $C_5$ to satisfy a combinatorial obstruction: there is a set of concepts and samples whose required reconstructions would force two different concepts to be recovered from the same compressed set on overlapping samples where they disagree. They verify that $C_5$ has VC dimension $2$ (it is not maximum, so the representation-map theorem does not apply) and that the obstruction rules out every assignment, by a case analysis; they also exhibit a scheme of size $3$.

Key unstated prerequisites needed before this node is ready for formalization:

- Unlabeled sample compression schemes with arbitrary (improper) reconstructions.
- The specific five-point class $C_5$ and its VC dimension.
- The combinatorial obstruction and case analysis excluding size-$2$ schemes.

## Depends on

- [Labelled sample compression scheme](labelled-sample-compression-scheme.md)

## Proof depends on

- [Labelled sample compression scheme](labelled-sample-compression-scheme.md)
- [Unlabeled compression schemes for maximum classes](unlabeled-compression-for-maximum-classes.md)

## Sources

- D. Pálvölgyi and G. Tardos, "Unlabeled compression schemes exceeding the VC-dimension", Discrete Applied Mathematics 276 (2020), 102–107, [doi:10.1016/j.dam.2019.09.022](https://doi.org/10.1016/j.dam.2019.09.022) (Theorem 6 on the class $C_5$).
