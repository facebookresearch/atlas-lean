# Specification Logic for Algol-like languages

*Specification Logic* is a higher-order intuitionistic program logic for Idealized Algol that combines Hoare triples with an explicit *non-interference* assertion $P \# Q$ to reason modularly about higher-order procedures, call-by-name parameters, and block-structured local variables.

Formulas of Specification Logic include atomic Hoare triples $\{p\}\, c\, \{q\}$, *non-interference assertions* $e_1 \# e_2$ (stating that assigning via $e_1$ cannot alter the meaning of $e_2$, and vice versa), and *good-variable* assertions $\mathrm{gv}(x)$, closed under intuitionistic connectives $\land, \Rightarrow, \forall$. Semantically, formulas are interpreted in a Kripke possible-worlds model indexed by store shapes $W \in \mathcal{W}$:

- world extension $W \to W'$ models allocation of fresh local variables, so validity is monotone under store expansion;
- the *constancy axiom* allows framing an assertion $r$ across a command $c$ whenever $c \# r$ holds: $(c \# r) \land \{p\}\, c\, \{q\} \Rightarrow \{p \land r\}\, c\, \{q \land r\}$;
- procedures are specified conditionally via intuitionistic implication, quantifying over all future worlds in which the procedure may be invoked.

## Depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Syntactic Control of Interference](syntactic-control-of-interference.md)

## Proof depends on

None.

## Sources

- J. C. Reynolds, "Idealized Algol and its Specification Logic", in *Tools and Notions for Program Construction*, Cambridge University Press, 1982, pp. 121–161, [CMU SCS Archive](https://www.cs.cmu.edu/~jcr/ia-speclog.pdf), Sections 2–5.
- F. J. Oles, *A Category-Theoretic Approach to the Semantics of Programming Languages*, PhD thesis, Syracuse University, 1982, [Surface Archive](https://surface.syr.edu/eecs_techreports/), Chapter 6.
