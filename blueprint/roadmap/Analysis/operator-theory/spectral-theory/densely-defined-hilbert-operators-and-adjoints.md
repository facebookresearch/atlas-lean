# Densely defined Hilbert operators and their adjoints

Let $H$ and $K$ be complex Hilbert spaces, with inner products conjugate-linear in the first variable and linear in the second. A densely defined linear operator $T:H\to K$ consists of a dense linear subspace $D(T)\subseteq H$ and a linear map $T:D(T)\to K$. Its graph is $\{(x,Tx):x\in D(T)\}\subseteq H\oplus K$; it is closed when this graph is closed in the product norm topology.

The adjoint domain consists of those $y\in K$ for which there is $z\in H$ satisfying

$$\langle Tx,y\rangle_K=\langle x,z\rangle_H\quad\text{for every }x\in D(T).$$

Density makes $z$ unique; define $T^*y=z$ on this domain. The adjoint need not have dense domain for an arbitrary densely defined $T$. An operator $A$ on $H$ is self-adjoint when $D(A)=D(A^*)$ and the two operators have the same value on that domain. For composable operators, the domain of the composition contains exactly the vectors whose image lies in the next domain.

## Depends on

- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Cauchy–Schwarz](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Counterparts in Mathlib and ATLAS

`LinearPMap` represents a linear map on a specified submodule. Its graph is
`LinearPMap.graph`, and `LinearPMap.IsClosed` means that this graph is closed
in the product topology. For complete $H$, `LinearPMap.adjoint` has domain
consisting of $y$ for which $x\mapsto\langle y,Tx\rangle$ is continuous on $D(T)$.
When $D(T)$ is dense, Hilbert-space Riesz representation identifies this with
exactly the domain above and gives the same adjoint values. When the domain
is not dense, Mathlib retains this continuity domain but assigns the zero
map on it; that junk case is not the densely defined adjoint described above.

For an operator on $H$, `LinearPMap.isSelfAdjoint_def` states self-adjointness
as $A\dagger=A$, equality of both domains and values. ATLAS's
`LinearPMap.naturalComp` has domain exactly
$\{x\in D(B):Bx\in D(A)\}$, with that equivalence given by
`LinearPMap.mem_domain_naturalComp`. These counterparts supply the existing
objects and their domain conventions; no single declaration is claimed to
state this whole overview.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
