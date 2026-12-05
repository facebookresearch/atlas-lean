# Quantum field theory foundations: the free real scalar field

What distinguishes a quantum field from a single oscillator? A field probe samples a superposition of modes, while an energy measurement counts their occupations with different weights. A periodic box and a finite list of allowed modes let us see both facts without multiplying distributions or subtracting infinities.

## Before starting

Use natural units $\hbar=c=1$. You should be able to solve $\ddot q+\omega^2q=0$, expand a periodic function in complex exponentials, and apply a commutator to a ket. Review [Tong §2.1.1, the oscillator ladder](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1) and the [orthonormal oscillator eigenstates](../../quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md) if needed. We take the classical scalar field equation as input; for its variational origin, see [Tong §1.1, “The Dynamics of Fields”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1).

## Reading order

### 1. Build the field

Pass from periodic classical waves to independent traveling-wave oscillators. Identify the vacuum, the occupation basis, and the common domain on which products make sense.

- [Periodic box data for a massive scalar mode](box-mode-data.md)

- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

- [Fourier waves are orthonormal in a periodic box](box-wave-orthonormality.md)

- [Klein–Gordon evolution of a finite box wave](classical-box-mode-equation.md)

- [Occupation kets and ladder maps on the finite-particle domain](occupation-domain-ladders.md)

- [The occupation shifts realize the bosonic ladder relations](occupation-ladder-relations.md)

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)

### 2. Test it with a probe

Smear the field against a real probe. Predict which cosine probe the cutoff cannot see, then compare its commutator with that of a retained probe.

- [The finite Fourier kernel for a spatial field probe](fourier-probe-projection.md)

- [The equal-time commutator projects onto the retained modes](projected-equal-time-commutator.md)

- [Smearing the equal-time field commutator](smeared-field-commutator.md)

### 3. Count the energy

Derive the Hamiltonian from the field integral. Work through the three-mode capstone, including two quanta in the same mode, and diagnose the failure at the top of an occupation-truncated ladder.

- [Creating a quantum raises the normal-ordered field energy](creation-energy-step.md)

- [Energy accounting for a free scalar field in a box](energy-of-field-quanta.md)

## From the free Hamiltonian to perturbative notation

Write $H_0$ for the normal-ordered free Hamiltonian of the capstone. Split a *formal* Hamiltonian as $H_0+gW$, where $g$ counts powers of the perturbation. For example, take $W$ to be a polynomial in the finitely many ladder operators that is symmetric in the inner-product sense on the finite-particle domain. With $t_0$ as the reference time, $W_I(s)=e^{iH_0(s-t_0)}W e^{-iH_0(s-t_0)}$ is the interaction-picture perturbation **without** the coefficient $g$. This conjugation makes sense on the domain: free evolution only multiplies each occupation ket by a phase.

For $t\ge t_0$, iteration of the formal equation $i\partial_t U_I=gW_I(t)U_I$, $U_I(t_0,t_0)=I$, gives the first three coefficients:

$$
U_I(t,t_0)\equiv I-ig\int_{t_0}^t W_I(s)\,ds
-g^2\int_{t_0}^t ds\int_{t_0}^{s}du\,W_I(s)W_I(u)\pmod{g^3}.
$$

Read this between finite-particle kets, coefficient by coefficient. The later operator is on the **left**; the triangular integration region already accounts for ordering, so there is no extra $1/2!$. As a check, when $W=N_q$, it commutes with $H_0$ and the triangle has area $(t-t_0)^2/2$. On a ket with occupation $n_q$, the displayed coefficients are precisely the first three of $e^{-ig(t-t_0)n_q}$. This check does not assert convergence for general $W$, existence of its interacting evolution, or removal of any regulator. See [Tong §3.1, Eqs. (3.211)–(3.215)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html#SS1) and [§3.1.1, Dyson’s formula](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html#SS1.SSS1).

For what changes when the field content or symmetry changes, continue to [quantum electrodynamics](../quantum-electrodynamics/README.md) or [partons and quantum chromodynamics](../partons-and-quantum-chromodynamics/README.md). A free neutral scalar is neither a photon nor a quark. The calculation here supplies notation, not either theory’s dynamics or an experimental prediction.
