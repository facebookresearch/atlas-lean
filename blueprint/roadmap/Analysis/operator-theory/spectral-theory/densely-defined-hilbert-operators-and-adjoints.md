# Densely defined Hilbert operators and their adjoints

Let $H$ and $K$ be complex Hilbert spaces, with inner products conjugate-linear in the first variable and linear in the second. A densely defined linear operator $T:H\to K$ consists of a dense linear subspace $D(T)\subseteq H$ and a linear map $T:D(T)\to K$. Its graph is $\{(x,Tx):x\in D(T)\}\subseteq H\oplus K$; it is closed when this graph is closed in the product norm topology.

The adjoint domain consists of those $y\in K$ for which there is $z\in H$ satisfying

$$\langle Tx,y\rangle_K=\langle x,z\rangle_H\quad\text{for every }x\in D(T).$$

Density makes $z$ unique; define $T^*y=z$ on this domain. The adjoint need not have dense domain for an arbitrary densely defined $T$. An operator $A$ on $H$ is self-adjoint when $D(A)=D(A^*)$ and the two operators have the same value on that domain. For composable operators, the domain of the composition contains exactly the vectors whose image lies in the next domain.

## Depends on

- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Cauchy–Schwarz](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Definitions

- [The adjoint of a partial linear map](partial-hilbert-operators/adjoint-of-a-partial-linear-map.md) gives its full domain and its values for dense and non-dense domains.
- [Closedness of a partial linear map](partial-hilbert-operators/closed-partial-linear-map.md) is closedness of the graph in the product topology.

The natural composition of $A$ and $B$ has domain $\{x\in D(B):Bx\in D(A)\}$.

## Closability on one Hilbert space

For $K=H$, give $H\oplus H$ the sum inner product, with each summand still
conjugate-linear in the first variable. Write $G(T)$ for the graph, and let
$U(x,v)=(v,-x)$. For the densely defined $T$, the signed graph formula is

$$G(T^*)=(U G(T))^\perp.$$

The sign comes from the pairing: for $x\in D(T)$ and $(y,z)\in H\oplus H$,
$\langle U(x,Tx),(y,z)\rangle=\langle Tx,y\rangle-\langle x,z\rangle$.

A densely defined $T$ is **closable** when the norm closure of $G(T)$ is
itself the graph of an operator. Taking orthogonal complements in the graph
formula shows that $(0,w)$ lies in $\overline{G(T)}$ exactly when
$w\in D(T^*)^\perp$. Thus the graph closure has no nonzero vertical vector
exactly when $D(T^*)$ is dense in $H$, which is the closability criterion.
Density of $D(T)$ is instead the hypothesis ensuring that the adjoint is
well-defined. Closedness of $T$ means that $G(T)$ itself is already closed.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §§2.2 and 3.1, Theorem 3.1 (operator and spectral definitions).
- G. Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), Graduate Studies in Mathematics 157, AMS, 2014, §2.2, p. 72 (graph closure) and Lemma 2.4(i)–(ii), pp. 73–74, equations (2.44)–(2.45) (signed graph formula and density criterion for one Hilbert space).
- Pinned Mathlib: [signed graph formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L260-L309).
