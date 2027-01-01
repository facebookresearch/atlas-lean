# Kill set of an IMP command

The kill set $\mathit{kill}(c)$ of an IMP [command](../../operational-semantics-of-imp/cmd.md)
$c$ is a set of natural-number variable identifiers, defined by recursion on $c$
without evaluating guards. Let $x$ be an identifier, $a$ an arithmetic expression,
$b$ a Boolean expression, and $c_1$ and $c_2$ commands.

- Skip has kill set $\emptyset$.
- The assignment $x := a$ has kill set $\{x\}$.
- The sequence $c_1 ; c_2$ has kill set $\mathit{kill}(c_1) \cup \mathit{kill}(c_2)$.
- The conditional $\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2$ has
  kill set $\mathit{kill}(c_1) \cap \mathit{kill}(c_2)$.
- The loop $\mathtt{while}\ b\ \mathtt{do}\ c_1$ has kill set $\emptyset$.

## Sources

- T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014; revised version of January 21, 2026, <http://concrete-semantics.org/concrete-semantics.pdf>, Section 10.3.1, the definitions of $\mathit{kill}$ and $\mathit{gen}$ and of gen/kill analyses.
