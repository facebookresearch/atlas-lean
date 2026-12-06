# Real points and light rays from null twistors

**Theorem.** A point $x$ of complexified Minkowski space is real if and only if its twistor line $L_x$ lies in the null hypersurface $\mathbb{PN}$. Each null twistor $[Z]$ with $\pi_{A'} \neq 0$ is incident with exactly the points of one light ray of real Minkowski space, and this gives a bijection from $\mathbb{PN} \setminus I$ onto the set of light rays.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md) and of the [Klein correspondence](klein-correspondence.md): $x \in \mathbb{CM}$ is real when the matrix $x^{AA'}$ is Hermitian, and a light ray is a set $\{x_0 + \lambda k : \lambda \in \mathbb{R}\}$ with $x_0$ real and $k \neq 0$ real and null.

1. For $x \in \mathbb{CM}$: $L_x \subset \mathbb{PN}$ if and only if $x$ is Hermitian.
2. Let $Z = (\omega^A, \pi_{A'})$ with $\pi \neq 0$ and $\Sigma(Z) = 0$. Then the set of real points incident with $Z$ is nonempty and equals $\{x_0 + \lambda\, \bar\pi^A \pi^{A'} : \lambda \in \mathbb{R}\}$ for any one of them, $x_0$.
3. If $\pi \neq 0$ and $\Sigma(Z) \neq 0$, no real point is incident with $Z$.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [The sign of the twistor form on projective twistor space](mem-proj-twistor-iff-twistor-form.md)
- [Hermitian parametrisation of real Minkowski space](minkowski-hermitian-parametrisation.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Proof depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [The sign of the twistor form on projective twistor space](mem-proj-twistor-iff-twistor-form.md)
- [Hermitian parametrisation of real Minkowski space](minkowski-hermitian-parametrisation.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Expansion

On $L_x$, $\Sigma = 2\,\mathrm{Re}(i\, x^{AA'} \pi_{A'} \bar\pi_A)$. For Hermitian $x$ the number $x^{AA'} \pi_{A'} \bar\pi_A$ is real, so $\Sigma$ vanishes on $L_x$; conversely, if this vanishes for all $\pi$, the anti-Hermitian part of $x$ has zero quadratic form and so is zero. This gives part 1 and part 3. For part 2, a real incident point exists because the condition $\mathrm{Re}(\omega^A \bar\pi_A) = 0$ is exactly the solvability condition for $\omega = i x \pi$ with $x$ Hermitian; two Hermitian solutions differ by a Hermitian $h$ with $h \pi = 0$, which is a real multiple of $\bar\pi^A \pi^{A'}$, a real null vector. Under the same conventions $\mathbb{PT}^{+}$ is swept out by the lines of the points $x = u - i v$ with $u, v$ Hermitian and $v$ positive definite, the forward tube discussed with the [Penrose transform](penrose-transform.md).

## Sources

- R. Penrose, "Twistor algebra", Journal of Mathematical Physics 8 (1967), 345–366. https://doi.org/10.1063/1.1705200
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press, 1986, Chapter 6. https://doi.org/10.1017/CBO9780511524486
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.1 (null twistors and light rays). https://doi.org/10.1098/rspa.2017.0530
