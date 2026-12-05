# A contractible pair of free generators

For $m\geq0$, put $P_m=\Lambda(u,v)$ with $|u|=m$, $|v|=m+1$, $du=v$ and $dv=0$. The augmentation $\epsilon:P_m\to\mathbb Q$ kills $u,v$, and its section $\eta$ includes the constants. If $m$ is even, $u$ is polynomial and $v$ exterior; if $m$ is odd, $u$ is exterior and $v$ polynomial. In particular $P_0=\mathbb Q[u]\otimes\Lambda(v)$ has a degree-zero polynomial variable.

## Proof sketch

Use the nonnegative-generator version of the free graded-commutative algebra. The degree-one derivation with the stated generator values has square zero on its generators and hence on the algebra. The augmentation respects the differential. This includes the degree-zero variable needed when a degree-one Sullivan generator is suspended down by one.

## Depends on

- [Free graded-commutative algebras in positive degrees](../algebra-and-generators/free-graded-commutative-algebra.md)
- [Nonnegative commutative cochain algebras](../algebra-and-generators/nonnegative-commutative-cochain-algebra.md)

## Proof depends on

- [Derivations on a free graded-commutative algebra](../algebra-and-generators/derivation-extension-from-generators.md)
- [The square of a degree-one derivation](../algebra-and-generators/odd-derivation-square.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Theorem 2.2 p282, factors Λ(x,dx); Proposition 3.2 pp283–284, suspension generators have degree one less than the original generator.
