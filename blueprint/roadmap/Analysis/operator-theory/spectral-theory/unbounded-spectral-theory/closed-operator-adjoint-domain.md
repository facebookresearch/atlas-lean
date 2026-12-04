# Adjoints and double adjoints of a closed operator

If T:H→K is a densely defined closed operator between complex Hilbert spaces, then T* is
densely defined and closed and T**=T, with equality of both domains and values.

## Proof sketch

The orthogonal complement of graph(T) in H⊕K is {(−T*y,y):y∈D(T*)}. Taking its
orthogonal complement again recovers graph(T), since that graph is closed. A vector
orthogonal to D(T*) would then yield a vertical vector in graph(T), which must be zero;
hence the adjoint domain is dense. The same graph identity makes the adjoint graph
closed and identifies the double adjoint.

## Depends on

- [Closedness of a partial linear map](../partial-hilbert-operators/closed-partial-linear-map.md)
- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), Proposition I.7.2.3 and full graph-orthogonal proof, printed p.31.
