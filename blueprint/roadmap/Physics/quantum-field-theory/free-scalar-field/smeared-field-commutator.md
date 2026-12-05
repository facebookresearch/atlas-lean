# Smearing the equal-time field commutator

A spatial probe pairs the field with a real test function. The integral can be defined one scalar coefficient at a time before any unbounded operator is considered.

**Theorem.** Use the [finite-mode field and momentum](finite-mode-scalar-field.md) on $\mathcal D_K$ and the [box projection](fourier-probe-projection.md). For each $t\in\mathbb R$ and real smooth periodic $f,g:T_L^3\to\mathbb R$, set $\Phi_t(f)=\int f(x)\phi_K(t,x)\,d^3x$ and $\Pi_t(g)=\int g(y)\pi_K(t,y)\,d^3y$. In these integrals over $T_L^3$, integrate the scalar coefficient of each ladder operator in the finite field sum. Then, as an identity of endomorphisms of $\mathcal D_K$,

$$
[\Phi_t(f),\Pi_t(g)]=i\left(\int_{T_L^3} f(x)(P_Kg)(x)\,d^3x\right) I.
$$

## Proof

Bilinearity and finiteness permit the two scalar integrations of the [pointwise equal-time commutator](projected-equal-time-commutator.md). The inner integral against $g$ has kernel $D_K(x-y)$, hence equals $(P_Kg)(x)$. Reality of the probes makes the creation and annihilation coefficients in each smeared operator complex conjugates: both operators are symmetric on the common domain. This does not identify them as everywhere-defined self-adjoint operators.

## A probe the cutoff cannot see

Take $f(x)=g(x)=\cos(q\cdot x)$ with a nonzero box momentum $q$. The projection keeps the cosine if $q\in K$ and kills it otherwise, since $K=-K$. The commutator is respectively $i(V/2)I$ or zero. The probe has squared norm $V/2$ in both cases. For the constant probe $f=g=1$ the factor is $V$, not $V/2$, if zero momentum is retained, and zero otherwise.

## Depends on

- [The finite-mode field and momentum](finite-mode-scalar-field.md)
- [The finite Fourier kernel](fourier-probe-projection.md)

## Proof depends on

- [The pointwise equal-time commutator](projected-equal-time-commutator.md)
- [The finite Fourier kernel](fourier-probe-projection.md)
- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.2, calculation following Eq. (2.95)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2) and [§2.4, “Operator Valued Distributions”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx2), for the field commutator and smearing. Here the integrations are of finite sums, not a distributional limit.
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (3)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the periodic box normalization.
