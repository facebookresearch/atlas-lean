# Definite initialization of IMP commands

For sets $A,B$ of variable names and an IMP command $c$, the judgment
$D(A,c,B)$ checks $c$ with input set $A$ and returns the set $B$ of variables
classified as definitely initialized. Define it by the following inductive
rules, where $d$ is another command, $C$ a set of names and $V(e)$ the names
in an expression $e$.

- $D(A,\mathtt{skip},A)$ holds for every $A$.
- For a variable $x$ and arithmetic expression $a$ with $V(a)\subseteq A$,
  the judgment is $D(A,x:=a,A\cup\{x\})$.
- From $D(A,c,B)$ and $D(B,d,C)$ obtain $D(A,c;d,C)$.
- For a Boolean guard $b$ with $V(b)\subseteq A$, if $D(A,c,B)$ and
  $D(A,d,C)$ hold, the conditional with branches $c,d$ has input $A$
  and output $B\cap C$.
- For a Boolean guard $b$ with $V(b)\subseteq A$, if $D(A,c,B)$ holds,
  then $D(A,\mathtt{while}\ b\ \mathtt{do}\ c,A)$ holds.

The check accepts a whole program $c$ exactly when $D(\varnothing,c,B)$
holds for some $B$.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.1, Figure 10.1 and pp. 147–148.
