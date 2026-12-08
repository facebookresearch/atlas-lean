# The occupation shifts realize the bosonic ladder relations

The square roots in the normalized shifts make the difference between lowering after raising and raising after lowering exactly one, independently of occupation.

**Lemma.** For a nonempty finite $K$, take the [occupation shifts](occupation-domain-ladders.md) on $\mathcal D_K$, not arbitrary operators assumed to satisfy commutation relations. For all $k,j\in K$, as complex linear endomorphisms of that domain,

$$
[a_k,a_j^\dagger]=\delta_{kj}I,\qquad [a_k,a_j]=0,\qquad [a_k^\dagger,a_j^\dagger]=0,
$$

where $[A,B]=AB-BA$ and $\delta_{kj}$ is one for $k=j$ and zero otherwise. In particular any enumeration of the modes makes these concrete shifts an instance of the bosonic ladder relations, rather than imposing those relations as axioms.

## Proof on a basis

For $k=j$, $a_ka_k^\dagger|n\rangle=(n_k+1)|n\rangle$ and $a_k^\dagger a_k|n\rangle=n_k|n\rangle$. The second equality also holds for $n_k=0$, since then the first operation is zero. For $k\ne j$, neither shift changes the coordinate read by the other. In either order the same zero case or the same final occupation and scalar product of weights results. Two copies of the same operator commute with themselves. Extend the equalities by linearity over a finite superposition. Compressing the shifts to occupations at most $M$ destroys the first calculation on $|M\rangle$; such a compression is not this representation.

## Depends on

- [Occupation kets and ladder maps](occupation-domain-ladders.md)

## Proof depends on

- [Occupation kets and ladder maps](occupation-domain-ladders.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.1.1, Eqs. (2.84)–(2.92)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1) (one oscillator), and [§2.2, Eq. (2.95)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2) (independent modes).
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (3)–(4)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the box's Kronecker normalization.
