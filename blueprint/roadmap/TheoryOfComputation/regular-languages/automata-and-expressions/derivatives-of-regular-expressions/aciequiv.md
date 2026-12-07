# ACI equivalence of regular expressions

For regular expressions over an alphabet
$\alpha$, ACI equivalence $\sim$ is the least binary relation such that
$r + (s + t) \sim (r + s) + t$, $r + s \sim s + r$ and $r + r \sim r$ for all regular expressions
$r, s, t$, which is reflexive, symmetric and transitive, and which is closed under sum,
concatenation and star: $r_1 \sim s_1$ and $r_2 \sim s_2$ give $r_1 + r_2 \sim s_1 + s_2$ and
$r_1 \cdot r_2 \sim s_1 \cdot s_2$, and $r \sim s$ gives $r^* \sim s^*$. It is the least
congruence on regular expressions that makes $+$ associative, commutative and idempotent.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer, 2014, Section 4.1 (the inductive definition of ACI equivalence).
