# Self-adjointness of the closed-operator adjoint square

For a densely defined closed operator T:H→K between arbitrary complex Hilbert spaces,
T*T on D(T*T)={x∈D(T):Tx∈D(T*)} is densely defined, nonnegative and self-adjoint. The
bounded resolvent (I+T*T)^(-1) maps H onto this domain, and D(T*T) is a core for T.

## Proof sketch

Decompose (z,0) orthogonally against the closed graph of T in H⊕K and its complement
{(T*y,−y):y∈D(T*)}. This gives z=x+T*Tx and bounded positive inverse Rz=x. Its
injectivity and self-adjointness give dense range and self-adjointness of I+T*T. For the
core, graph projection of vectors (z,0) has range {(Rz,TRz)}; a vector in graph(T)
orthogonal to all these projections is orthogonal to all (z,0), hence zero. The graph
argument is identical for two Hilbert spaces.

## Depends on

- [Closedness of a partial linear map](../partial-hilbert-operators/closed-partial-linear-map.md)
- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md)
- [Adjoints and double adjoints of a closed operator](closed-operator-adjoint-domain.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), Theorem I.7.3.5 and its graph-projection proof, printed p.33.
