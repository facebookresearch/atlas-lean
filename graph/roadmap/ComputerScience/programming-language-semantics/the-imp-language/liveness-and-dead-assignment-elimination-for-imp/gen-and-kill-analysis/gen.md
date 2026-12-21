# Gen set of an IMP command

The gen set $\mathit{gen}(c)$ of an IMP [command](../../operational-semantics-of-imp/cmd.md)
$c$ is a set of natural-number variable identifiers, defined by recursion on $c$
without evaluating guards. Let $x$ be an identifier, $a$ an arithmetic expression,
$b$ a Boolean expression, and $c_1$ and $c_2$ commands. Write $\mathrm{vars}(e)$ for
the identifiers occurring syntactically in an [arithmetic](../occurs.md) or
[Boolean](../occurs-2.md) expression $e$, and $\mathit{kill}(c_1)$ for the
[kill set](kill.md) of $c_1$.

- Skip has gen set $\emptyset$.
- The assignment $x := a$ has gen set $\mathrm{vars}(a)$.
- The sequence $c_1 ; c_2$ has gen set
  $\mathit{gen}(c_1) \cup (\mathit{gen}(c_2) \setminus \mathit{kill}(c_1))$.
- The conditional $\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2$ has gen set
  $\mathrm{vars}(b) \cup \mathit{gen}(c_1) \cup \mathit{gen}(c_2)$.
- The loop $\mathtt{while}\ b\ \mathtt{do}\ c_1$ has gen set
  $\mathrm{vars}(b) \cup \mathit{gen}(c_1)$.

## Sources

- T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014; revised version of January 21, 2026, <http://concrete-semantics.org/concrete-semantics.pdf>, Section 10.3.1, the definitions of $\mathit{kill}$ and $\mathit{gen}$ and of gen/kill analyses.
