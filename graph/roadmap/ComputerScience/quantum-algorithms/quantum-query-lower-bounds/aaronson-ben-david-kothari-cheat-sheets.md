# Aaronson–Ben-David–Kothari: cheat-sheet separations of quantum and classical query complexity

Aaronson, Ben-David and Kothari introduced cheat-sheet functions and used them to construct total Boolean functions whose deterministic query complexity is about the fourth power, and whose randomized query complexity about the $5/2$ power, of their quantum query complexity.

**Theorem (Aaronson–Ben-David–Kothari, 2016).** There exist families of total Boolean functions $f$ with

$$
D(f) = \tilde\Omega\bigl(Q(f)^4\bigr) \quad \text{and} \quad R_0(f) = \tilde\Omega\bigl(Q(f)^3\bigr),
$$

and families with $R(f) = \tilde\Omega\bigl(Q(f)^{5/2}\bigr)$, where $D$, $R_0$, $R$ and $Q$ denote deterministic, zero-error randomized, bounded-error randomized and bounded-error quantum query complexity, and $\tilde\Omega$ hides polylogarithmic factors.

## Expansion

Given a function $f$ on $n$ bits and a large number $c$ of copies, the cheat-sheet function $f_{\mathrm{CS}}$ takes $c$ inputs to $f$ and a table of $2^c$ cells, each of which may contain certificates for the values of $f$ on all copies; the output is $1$ exactly when the cell indexed by those values contains valid certificates. A quantum algorithm uses Grover search and the evaluation of $f$ to find and verify the right cell, so its complexity is about that of computing $f$ plus verifying certificates, while classical lower bounds transfer from lower bounds for the partial function underlying $f$. Applying the construction to functions with large separations for partial inputs (such as $k$-fold Forrelation-type or pointer functions) gives the stated powers.

Key unstated prerequisites needed before this node is ready for formalization:

- Certificate complexity, and the classical and quantum query complexity measures.
- The cheat-sheet construction and its upper bound via quantum search and certificate verification.
- Lower bound transfer to cheat-sheet functions and the base functions providing the separations.

## Depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Sources

- S. Aaronson, S. Ben-David and R. Kothari, “Separations in query complexity using cheat sheets”, *Proceedings of the forty-eighth annual ACM symposium on Theory of Computing* (2016), 863–876, [doi:10.1145/2897518.2897644](https://doi.org/10.1145/2897518.2897644) (main theorems, stated in Section 1).
