# The nullary unit of a symmetric monoidal n-fold Segal space

For $n\geq 1$, let $A$ be a symmetric monoidal $n$-fold Segal space, possibly complete. Use $\Gamma$ for the category of sets $\langle m\rangle=\lbrace 0,\ldots,m\rbrace$ pointed at $0$, with pointed maps. Thus $A$ is a strict covariant functor on $\Gamma$ with values in $n$-fold Segal spaces. For each $m\geq 0$ its comparison

$$
A\langle m\rangle \longrightarrow (A\langle 1\rangle)^m
$$

is an equivalence. Its component at $i$ comes from the pointed map that sends $i$ to $1$ and everything else to $0$, for $1\leq i\leq m$.

At $m=0$ the product is the point $\ast$. For each $m\geq 0$, let $j_m$ be the unique pointed map from $\langle 0\rangle$ to $\langle m\rangle$. The distinguished object $\mathbf{1}_{\langle m\rangle}$ is selected by

$$
\ast \simeq A\langle 0\rangle \xrightarrow{A(j_m)} A\langle m\rangle .
$$

In particular the unit of the underlying $n$-fold Segal space $A\langle 1\rangle$ is $\mathbf{1}_{\langle 1\rangle}$.

## Depends on

- [Functor](../../../../categories-and-functors/functor.md)
- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)

## Remarks

The source's claims beyond the statement above. Calaque–Scheimbauer, Example 3.10, identify the space of choices of $\mathbf{1}_{\langle m\rangle}$ as contractible.

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=34), *Algebraic & Geometric Topology* 19 (2019), 533–655. Published version: Definitions 3.1 and 3.3 and Remarks 3.2, 3.4–3.5 (pp. 566–567), Example 3.8 (p. 568) and Example 3.10 (p. 569).
