# Beta-eta reduction and conversion of F-omega types

On raw types $A,B$ of $F_\omega$ modulo renaming bound variables, a step
$\to_{\mathrm{ty}}$ contracts one occurrence of either of the following forms, where $t$ is
a type variable and $K$ is a kind:

$$
\begin{aligned}
(\lambda t{:}K.\,A)\,B &\to_{\mathrm{ty}} A[B/t] && (\beta),\\
\lambda t{:}K.\,(A\,t) &\to_{\mathrm{ty}} A && (\eta,\ t\text{ not free in }A).
\end{aligned}
$$

Substitution avoids capture. The occurrence may be at the root, in either operand of a type
application or under a type abstraction, at any depth. Type conversion $A\equiv_{\beta\eta} B$
means that a finite sequence of steps in either direction connects $A$ to $B$; the sequence
may be empty.

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), §14, Definition 14.5 and the passage to equivalence classes on p. 51.
