# The equal-time commutator projects onto the retained modes

Two probes of a cutoff field can detect only wavelengths the model retains. Their canonical commutator pairs one probe with the Fourier projection of the other, not with its full spatial profile.

**Theorem.** Use the [finite-mode real scalar field](finite-mode-scalar-field.md) with $L>0$, $V=L^3$, $m>0$, $K=-K$ finite and nonempty, and its finite-particle domain $\mathcal D$. For all positions $x,y$ on the periodic cube at the same time $t$,

$$
[\phi_K(t,x),\pi_K(t,y)]=iD_K(x-y)I,\qquad D_K(z)=\frac{1}{V}\sum_{k\in K}e^{ik\cdot z}.
$$

The field-field and momentum-momentum commutators vanish at equal time. For real smooth periodic functions $f,g$, set $\Phi_t(f)=\int_V f(x)\phi_K(t,x)\,d^3x$ and $\Pi_t(g)=\int_V g(y)\pi_K(t,y)\,d^3y$. These symmetric operators on $\mathcal D$ satisfy

$$
[\Phi_t(f),\Pi_t(g)]=i\!\int_V f(x)(P_Kg)(x)\,d^3x\,I,\qquad (P_Kg)(x)=\int_V D_K(x-y)g(y)\,d^3y.
$$

Here $P_K$ is orthogonal projection onto the span of the retained Fourier waves. $D_K$ is a finite trigonometric polynomial, not a Dirac delta.

## Derivation

Only a creation operator paired with the annihilator of the same mode contributes. Their two contributions to the mixed commutator are $i e^{ik\cdot(x-y)}/(2V)$ and $i e^{-ik\cdot(x-y)}/(2V)$. They sum to the stated kernel because $K=-K$. For two fields or two momenta the contributions subtract and cancel after $k\mapsto-k$. The time phases cancel only because the two times agree in this calculation. Integrating the finite sum gives the smeared formula. Orthogonality on the box sends a wave $e^{iq\cdot x}$ to itself if $q\in K$, and to zero for every other box momentum $q$.

## A probe the cutoff cannot see

Choose a nonzero box momentum $q\notin K$, and put $f(x)=g(x)=\cos(q\cdot x)$. Both $q$ and $-q$ are missing. The commutator is zero even though $\int_V f^2\,d^3x=V/2$. Using an unprojected delta would incorrectly give $iV I/2$. With a nonzero retained $q$ the same probes instead give $iV I/2$.

## Depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)

## Proof depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.2, Eqs. (2.93)–(2.95) and the commutator calculation immediately after them](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2); [§2.4, “Operator Valued Distributions”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx2) explains smearing in the unregulated notation.
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (3)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), gives the box expansion and Fourier orthogonality. Keeping just the modes in $K$ in that calculation gives the kernel above.
