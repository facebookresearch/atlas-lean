# Translation signs of the Jacobi auxiliaries

For a lattice with basis $2\omega_1,2\omega_2$, let $(S,C,D)$ be a triple of Jacobi auxiliaries defined by the half-period quotients, with $C(0)=D(0)=1$. Translation by either basis period of the Weierstrass function gives the following identities of meromorphic functions:

$$
\begin{aligned}
S(z+2\omega_1)&=-S(z), & S(z+2\omega_2)&= S(z),\\
C(z+2\omega_1)&=-C(z), & C(z+2\omega_2)&=-C(z),\\
D(z+2\omega_1)&= D(z), & D(z+2\omega_2)&=-D(z).
\end{aligned}
$$

In particular $4\omega_1$ and $2\omega_2$ are a primitive period pair for $S$: its full period lattice is $4\mathbb Z\omega_1+2\mathbb Z\omega_2$.

## Depends on

- [The three Jacobi auxiliary functions](the-three-jacobi-auxiliary-functions.md): the three squared quotients and the normalization at the origin.
- [Lattice-periodic functions](../../is-lattice-periodic.md): the periods $2\omega_1,2\omega_2$ generate the original lattice.

## Proof depends on

- [Parity of the Jacobi auxiliaries](parity-of-the-jacobi-auxiliaries.md): reflection about zero fixes the signs in the comparison at opposite half-periods.
- [$\wp - c$ is elliptic](../is-elliptic-function-weierstrass-p-sub.md): the squares are invariant under both translations of the original lattice.
- [When two values of $\wp$ agree](../weierstrass-p-eq-weierstrass-p-iff.md): the half-period fibres locate the zero or pole used to determine each sign.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): equality on a neighborhood propagates across the connected plane with the isolated poles removed.

## Expansion

Attach the local orders of the auxiliary roots at the half-periods, the reflection sign test there and the exclusion of further periods of $S$ from its defining square in §9.6, Lemma 9.15 and the following translation formulas, printed p. 104.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [section 9, “Elliptic Functions”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=19), §9.6, Lemma 9.15 and the four translation identities immediately after its proof, printed p. 104.
