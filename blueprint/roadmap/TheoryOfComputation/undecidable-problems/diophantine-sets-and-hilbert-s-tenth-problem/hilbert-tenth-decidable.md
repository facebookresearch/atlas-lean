# Decidability of Hilbert's tenth problem over a ring

Let $R$ be a commutative ring with
$1$ and $A \subseteq R$ a countable subring with a coding $E$ (equality, addition and
multiplication computable on codes). Hilbert's tenth problem over $R$ with coefficients in $A$ is
decidable (has a positive answer) when some Turing machine halts on every instance (a number
$n \ge 1$ and a polynomial $f \in A[x_1, \dots, x_n]$ given by the codes of its coefficients) and
accepts exactly the yes-instances, those $f$ with a zero in $R^n$; nothing is required of the
machine on inputs that are not instances.

The machine is the repository's multi-stack machine model, used through `TM2Decidable` on the
step-bounded runs: a multi-stack machine decides the relation $V(I, t, b)$, read as "the run on $I$
has stopped within $t$ steps with answer $b$", every instance $I$ has some $V(I, t, b)$, and every
such $b$ is true exactly when $I$ is a yes-instance. Searching $(t, b)$ in order gives a machine
halting on every instance with the right answer, and conversely the step-bounded runs of such a
machine give such a relation, so the machine need not halt on non-instances.

## Sources

- B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42, introduction; K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem over function fields of positive characteristic not containing the algebraic closure of a finite field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction; J. Koenigsmann, *Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111, Springer, 2014, §§3, 5.
