# Congruence closure by union-find

Let $E$ be a finite set of equations between ground terms and $S$ the finite set of subterms of terms occurring in $E$. The congruence-closure algorithm, which starts from singleton classes on $S$, merges the classes of $s$ and $t$ for each equation $s = t$ of $E$, and repeatedly merges the classes of $f(s_1, \dots, s_n)$ and $f(t_1, \dots, t_n)$ in $S$ whenever each $s_i$ and $t_i$ lie in the same class, terminates and computes the restriction to $S$ of the least congruence containing $E$: for $s, t \in S$, $s$ and $t$ end in the same class if and only if $E \models s = t$, that is, if every interpretation that satisfies the equations of $E$ equates $s$ and $t$.

## Remarks

Fredrikson gives the algorithm as "Let $S_P$ be the set of all terms, and their subterms (recursively), in $P$", "Initialize $\cong$ by placing each element of $S_P$ in its own congruence class", "For every positive literal $s = t$ in $P$, merge the congruence classes of $s$ and $t$" and "While $\cong$ changes, repeat the following: … For any $s \cong t$, if $f(\dots, s, \dots)$ and $f(\dots, t, \dots)$ are currently in different congruence classes, then merge them" (Section 4.1, steps 1–4), and writes that "For the conjunctive quantifier-free fragment, the algorithm is sound and complete": "Soundness means that whenever this procedure terminates, it produces the correct answer", and "It is also complete, which means that it will always terminate, because the cardinality of the initial set of congruence classes is finite" (Section 4.1). Nieuwenhuis and Oliveras define the congruence closure $E^*$ of $E$ as "the smallest congruence relation over $T(F)$ containing $E$" (Section 2).

## Sources

- M. Fredrikson, "Deciding uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon University, 2023, Section 4.1, <https://www.cs.cmu.edu/~15414/s23/lectures/19-euf.pdf>
- R. Nieuwenhuis and A. Oliveras, "Fast congruence closure and extensions", *Information and Computation* 205(4):557–580, 2007, Section 2, <https://www.cs.upc.edu/~oliveras/IC.pdf>
