# Gen/kill analysis

Let $\alpha$ be a type and let $G$ and $K$ be two maps sending each IMP
[command](../../operational-semantics-of-imp/cmd.md) to a set of elements of $\alpha$.
The gen/kill analysis of these maps sends a command $c$ and a set $S$ of
elements of $\alpha$ to the set

$$
A(c,S) = G(c) \cup (S \setminus K(c)).
$$

In particular, taking $\alpha = \mathbb{N}$ and using the command's
[gen](gen.md) and [kill](kill.md) sets as the maps gives
$A(c,S) = \mathit{gen}(c) \cup (S \setminus \mathit{kill}(c))$.

## Sources

- T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014; revised version of January 21, 2026, <http://concrete-semantics.org/concrete-semantics.pdf>, Section 10.3.1, the definitions of $\mathit{kill}$ and $\mathit{gen}$ and of gen/kill analyses.
