# Translation characters and full period lattices of the Jacobi auxiliaries

Let $2\omega_1,2\omega_2$ be an ordered basis of a lattice $\Lambda\subset\mathbb C$, with $\omega_1,\omega_2$ linearly independent over $\mathbb R$. Let $S,C,D$ be meromorphic Jacobi auxiliaries for this basis, defined by the half-period quotients with $C(0)=D(0)=1$. Either choice of sign for $S$ is allowed.

For any integers $m,n$ put $t_{m,n}=2m\omega_1+2n\omega_2$. Translation acts by the following signs, as identities of meromorphic functions on $\mathbb C$:

$$
\begin{aligned}
S(z+t_{m,n})&=(-1)^m S(z),\\
C(z+t_{m,n})&=(-1)^{m+n} C(z),\\
D(z+t_{m,n})&=(-1)^n D(z).
\end{aligned}
$$

Write $P(F)$ for the set of all $t\in\mathbb C$ such that $F(z+t)=F(z)$ as meromorphic functions. The full period lattices are

$$
\begin{aligned}
P(S)&=4\mathbb Z\omega_1+2\mathbb Z\omega_2,\\
P(C)&=\{t_{m,n}:m,n\in\mathbb Z,\ m+n\text{ even}\},\\
P(D)&=2\mathbb Z\omega_1+4\mathbb Z\omega_2.
\end{aligned}
$$

In particular, $4\omega_1,2\omega_2$ form a primitive period pair for $S$.

## Depends on

- [The three Jacobi auxiliary functions](the-three-jacobi-auxiliary-functions.md)
- [Lattice-periodic functions](../../is-lattice-periodic.md)

## Proof depends on

- [Parity of the Jacobi auxiliaries](parity-of-the-jacobi-auxiliaries.md)
- [Half-period reflections of the Jacobi auxiliaries](half-period-reflections-of-the-jacobi-auxiliaries.md)
- [Zeros and poles of the Jacobi auxiliaries](orders-of-the-jacobi-auxiliaries.md)

## Expansion

Distinguish the sign character on the original lattice from the exclusion of periods outside that lattice.

## Sources

- Half-period conventions: David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.6, p. 103](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=18) (not read; unverified). The character formulas and the three full period lattices are derived here.
- Roadmap pointers for the two basis translations and the primitive periods of $S$: David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.6, Lemma 9.15 and the four subsequent identities, p. 104](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=19), and p. 90 for the terminology (not read; unverified).
