# The binary tensor span for a one-fold Segal space

Let $A$ be a symmetric monoidal Segal space in the covariant convention. Write $\langle m\rangle$ for $\lbrace 0,\ldots,m\rbrace$ pointed at $0$, and put $X=A\langle 1\rangle$. There are three pointed maps $\langle 2\rangle\to\langle 1\rangle$ used for the tensor. The map $\gamma_i$ sends only $i$ to $1$ for $i=1,2$, whereas the fold $\mu$ sends both $1$ and $2$ to $1$.

The binary correspondence is

$$
X\times X \xleftarrow{(A(\gamma_1),A(\gamma_2))}
A\langle 2\rangle \xrightarrow{A(\mu)} X .
$$

The left leg is the Segal equivalence. Passing to the homotopy category gives the tensor $h_1(X)\times h_1(X)\to h_1(X)$.

## Depends on

- [Functor](../../../../categories-and-functors/functor.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [The nullary unit of a symmetric monoidal n-fold Segal space](gamma-unit.md)
- [The homotopy category of an n-fold Segal space](segal-homotopy-category.md)

## Remarks

The source's claims beyond the statement above. In Example 3.8, Calaque–Scheimbauer describe the symmetric monoidal structure on $h_1(X)$: the unit comes from $A\langle 0\rangle$, associativity uses $A\langle 3\rangle$, and the transposition of $1$ and $2$ in $\langle 2\rangle$ supplies the symmetry.

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=36), *Algebraic & Geometric Topology* 19 (2019), 533–655. Published version: Definitions 3.1 and 3.3, Remarks 3.2 and 3.5 (pp. 566–567), and Example 3.8 (p. 568) for the span and its interpretation at height one.
