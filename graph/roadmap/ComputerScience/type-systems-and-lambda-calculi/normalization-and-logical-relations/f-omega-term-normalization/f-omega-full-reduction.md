# Full beta-eta reduction of F-omega terms

Let $M,N$ range over raw terms, $A,B$ over raw types, $x$ over term variables, $t$ over type
variables and $K$ over kinds. Work up to renaming bound variables and use capture-avoiding
substitution. A full step $\to_{F_\omega}$ makes one of the following contractions:

$$
\begin{aligned}
(\lambda x{:}A.\,M)\,N &\to_{F_\omega} M[N/x],\\
(\Lambda t{:}K.\,M)[B] &\to_{F_\omega} M[B/t],\\
\lambda x{:}A.\,(M\,x) &\to_{F_\omega} M && (x\text{ not free in }M),\\
\Lambda t{:}K.\,(M[t]) &\to_{F_\omega} M && (t\text{ not free in }M).
\end{aligned}
$$

The first two are $\beta$-steps and the last two are $\eta$-steps. A full step can also
perform one type reduction $A\to_{\mathrm{ty}} B$ in an annotation or type argument:

$$
\lambda x{:}A.\,M\to_{F_\omega}\lambda x{:}B.\,M,
\qquad M[A]\to_{F_\omega} M[B].
$$

All these steps are allowed at any depth: in either operand of term application, in the term
being applied to a type, and in the body of either form of abstraction.

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)
- [Beta-eta reduction and conversion of F-omega types](f-omega-type-conversion.md)

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), Definitions 14.5 and 15.1, pp. 51 and 54–55.
