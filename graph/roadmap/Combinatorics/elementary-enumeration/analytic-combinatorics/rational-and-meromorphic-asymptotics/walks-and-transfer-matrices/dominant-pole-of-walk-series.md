# Dominant pole of the walk series of an irreducible matrix

Let $T$ be a square matrix with nonnegative real entries, indexed by a nonempty finite set, that is irreducible in the sense of the [Perron–Frobenius theorem](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md): any two indices are joined by a path of positive length along entries $T_{ij}>0$. Let $F(z)=(I-zT)^{-1}$ be its matrix of [walk length generating functions](walk-length-resolvent.md).

**Theorem.** All entries $F_{ij}$ have the same radius of convergence $\rho$. It equals $\lambda_1^{-1}$, where $\lambda_1$ is the largest positive eigenvalue of $T$, and it is also the smallest positive root of $\det(I-zT)=0$. The point $\rho$ is a simple pole of each $F_{ij}$.

If $T$ is moreover aperiodic, meaning that its dependency graph (with an edge $i\to j$ whenever $T_{ij}>0$) is aperiodic in the sense of [irreducible and aperiodic sized graphs](irreducible-aperiodic-sized-graph.md), then $\rho$ is the unique [dominant singularity](../poles-and-periodicity/dominant-singularity.md) of each $F_{ij}$, and there are constants $\phi_{ij}>0$ and a number $\varpi$ with $0\le\varpi<\lambda_1$ such that

$$
[z^n]F_{ij}(z)=\phi_{ij}\lambda_1^n+O(\varpi^n)\qquad(n\longrightarrow\infty).
$$

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Irreducible and aperiodic sized graphs](irreducible-aperiodic-sized-graph.md)
- [Dominant singularities of a Taylor series](../poles-and-periodicity/dominant-singularity.md)

## Proof depends on

- [Pringsheim's theorem for nonnegative Taylor coefficients](../poles-and-periodicity/pringsheim.md)
- [Rooted circuit generating function](rooted-circuit-logarithmic-derivative.md)
- [Meromorphic coefficient expansion on a disc](../poles-and-periodicity/meromorphic-disc-coefficients.md)

## Proof outline

The source proceeds in stages. Each $F_{ij}$ is rational with nonnegative coefficients, so by Pringsheim's theorem it has a pole at its radius of convergence; the identities $F=I+zTF=I+zFT$ and irreducibility relate every entry positively to every other, so all entries share the radius $\rho$ and the order of their pole there. The series of rooted circuits is a logarithmic derivative, which has only simple poles, so the common order is $1$ and $F_{ij}(z)\sim\phi_{ij}/(1-z/\rho)$ with $\phi_{ij}>0$. The residues give positive right and left eigenvectors for the eigenvalue $\rho^{-1}$, and a Jordan-form comparison with them shows that this eigenvalue is simple and, in the aperiodic case, the only one of its modulus. The coefficient estimate then follows from the expansion of a rational function by its poles.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §V.5.2, Definitions V.5 and V.6, printed pp. 341–342; Theorem V.7 and its proof, (85)–(90), printed pp. 343–345. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
