# The nilpotence theorem

For a homotopy-associative unital ring spectrum $R$, a homogeneous element of $\pi_*R$ is nilpotent if and only if its image under the $MU$-Hurewicz map to $MU_*R$ is nilpotent. In particular, if its image is zero then some power of the original element is zero. The theorem makes a map into a generalized homology theory a test for a property of multiplication in stable homotopy.

A finite-spectrum form uses the height theories: if a map $f:X\to Y$ of finite $p$-local spectra induces zero on $K(n)_*$ for every finite height $n\ge0$, then some smash power $f^{\wedge N}$ is null. Because both spectra are finite, the periods of sufficiently high $K(n)$ exceed their cell ranges, so the cellular homology spectral sequence detects the ordinary mod-$p$ map as well. For a self-map of a finite $p$-local spectrum, nilpotence under composition is detected by nilpotence of its actions on all the $K(n)$-homology groups. Smash powers and iterated composition are separate assertions; neither criterion says that the original map must already be null.

## Depends on

- [Complex cobordism](../complex-oriented-cohomology/complex-cobordism.md)
- [Morava K-theory](morava-k-theory.md)
- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md).
- [Homotopy groups of a spectrum](../stable-homotopy-theory/stable-homotopy-groups.md)
- [The smash product of spectra](../stable-homotopy-theory/smash-product-of-spectra.md)

## Expansion

Separate the $MU$ detection theorem from its finite-spectrum
consequences. For the $MU$ theorem, record the Thom spectra $X(k)$
and the intermediate nilpotence steps in the Devinatz–Hopkins–Smith
argument, including the passage from their telescope calculation
to smash nilpotence. For the finite Morava $K$-theory form, include
the $K(\infty)=H\mathbb F_p$ detection step before using the
large-period cellular spectral sequence to remove that extra
test on maps between finite spectra. For composition, pass through
the endomorphism ring of a finite spectrum and compare powers
with the induced graded endomorphisms on Morava $K$-homology.

## Sources

- Ethan S. Devinatz, Michael J. Hopkins, and Jeffrey H. Smith, [*Nilpotence and Stable Homotopy Theory I*](https://doi.org/10.2307/1971440), *Annals of Mathematics* **128** (1988), 207–241, for the $MU$-detection theorem.
- Michael J. Hopkins and Jeffrey H. Smith, [*Nilpotence and Stable Homotopy Theory II*](https://doi.org/10.2307/120991), *Annals of Mathematics* **148** (1998), 1–49, for the Morava $K$-theory forms.
- Jacob Lurie, [*The Nilpotence Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture25.pdf), Lecture 25, Proposition 2 and Theorems 3 and 5.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Chapter 9, for the $MU$ proof.
