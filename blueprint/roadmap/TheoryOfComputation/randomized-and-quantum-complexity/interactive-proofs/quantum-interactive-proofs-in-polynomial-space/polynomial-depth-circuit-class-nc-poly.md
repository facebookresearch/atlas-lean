# The class NC(poly) of polynomial-depth bounded fan-in circuit families

$\mathrm{NC}(\mathrm{poly})$ is the class of promise problems $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$, pairs of sets of bitstrings, decided by polynomial-space uniform families of bounded fan-in Boolean circuits of polynomial depth and at most exponential size. Precisely, $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}}) \in \mathrm{NC}(\mathrm{poly})$ when there are polynomials $p$ and $q$ and a family $(C_n)$ of circuits, $C_n$ having $n$ inputs, such that for every $n$:

- $C_n$ is a well-formed list of gates, each reading only inputs and earlier gates, built from inputs, constants, negation, and conjunction and disjunction of at most two inputs (no $\mathrm{mod}$ gates);
- $C_n$ has at most $2^{p(n)}$ gates and depth at most $q(n)$;
- the output of $C_n$ is its last gate: every $x \in \Pi_{\mathrm{yes}}$ of length $n$ makes it true, and no $x \in \Pi_{\mathrm{no}}$ of length $n$ does;

and the family is polynomial-space uniform: the number of gates of $C_n$, computed from $1^n$, and the description of gate $j$ of $C_n$ (its kind and the gates or inputs it reads), computed from $(1^n, j)$, are both given by functions computable in space polynomial in the input length, hence in $\mathrm{poly}(n)$ by the size bound. It is the polynomial-depth analogue of $\mathrm{NC} = \bigcup_k \mathrm{NC}^k$ (depth $\log^k n$, polynomial size). Jain, Ji, Upadhyay and Watrous define $\mathrm{NC}(\mathrm{poly})$ in one sentence; bounded fan-in, the $2^{p(n)}$ size bound, the promise form and the gate-count form of uniformity are the conventions of this statement.

## Expansion

Statement prerequisites:

- [The class NC](../../../complexity-classes/time-and-space-complexity-classes/nc.md)

## Sources

- Rahul Jain, Zhengfeng Ji, Sarvagya Upadhyay, John Watrous, "QIP = PSPACE", Journal of the ACM 58(6) (2011), STOC (2010); arXiv:0907.4737v2, Section 2.4 (the definition).
- Allan Borodin, "On relating time and space to size and depth", SIAM Journal on Computing 6(4) (1977), 733–744, which gives $\mathrm{NC}(\mathrm{poly}) = \mathrm{PSPACE}$.
