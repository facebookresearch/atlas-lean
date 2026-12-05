# Homothetic lattices have the same $j$-invariant

If the period pairs $L$ and $L'$ are
homothetic, that is $\Lambda' = c\Lambda$ for some $c \neq 0$ (`PeriodPair.IsHomothetic`), then
$j(L) = j(L')$. This is `PeriodPair.jInvariant_eq_of_lattice_eq_smul` for the relation
`PeriodPair.IsHomothetic`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, Lecture 15, Theorem 15.5, p. 4: "Two lattices L and L′ are homothetic if and only if j(L) = j(L′)" (this is the implication from homothetic to equal $j$-invariants; its proof uses $g_2(\lambda L) = \lambda^{-4} g_2(L)$ and $g_3(\lambda L) = \lambda^{-6} g_3(L)$).
