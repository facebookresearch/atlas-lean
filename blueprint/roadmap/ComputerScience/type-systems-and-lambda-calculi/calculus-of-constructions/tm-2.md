# Pseudo-terms of pure type systems

For a type $C$ of constants and a natural number $n$,
the pseudo-terms in scope $n$ are generated as follows: every de Bruijn index $i < n$ is a
variable; every constant $c \in C$ is a pseudo-term; if $f$ and $a$ are pseudo-terms, so is the
application $f\,a$; and if $A$ is a pseudo-term in scope $n$ and $b$ and $B$ are pseudo-terms in
scope $n + 1$, then the abstraction $\lambda x{:}A.\,b$ and the product $\Pi x{:}A.\,B$ are
pseudo-terms in scope $n$, whose bound variable $x$ is the index $0$ of $b$ and of $B$
(Barendregt, *Lambda calculi with types*, Definition 5.1.10(1), with de Bruijn indices for the
variables).
