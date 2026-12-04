# The graded Dirac-insertion double bracket

Use even residue-admissible data, with $\Delta=D^2$ and grading $\Gamma$. Let $p\in\mathbb N$ and let $X_0,\ldots,X_p$ be homogeneous elements of the selected differential calculus. Write $d_j\in\{0,1\}$ for their degrees, so that $\Gamma X_j=(-1)^{d_j}X_j\Gamma$ on $H_\infty$. Define

$$\langle\langle X_0,\ldots,X_p\rangle\rangle_z
=\sum_{j=0}^{p}(-1)^{d_0+\cdots+d_j}
\langle X_0,\ldots,X_j,D,X_{j+1},\ldots,X_p\rangle_z.$$

The brackets on the right are the specified scalar meromorphic continuations. This definition uses the degree of every actual input tuple, including any replacement operator in a later identity. Identities of these meromorphic functions are understood away from their poles and at removable points by holomorphic continuation.

## Construction

The sum is finite. Each term inserts the order-one operator $D$ into a tuple from the selected calculus, so the existing trace-order and continuation theorem defines its meromorphic function. In particular no cochain coefficient space or tensor currying is needed to define this scalar bracket.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-bracket.md)

## Proof depends on

- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition 7.3, p.110; order-one insertion and continuation from Proposition 4.14 and Remark 4.22, pp.98–99.
