# A free coefficient resolution is realized by an exact cofiber tower

Let $E$ be a commutative $S$-algebra and choose a finite-length free
resolution $F_\bullet\to\pi_*M$ of the graded coefficients of an
$E$-module $M$. Write $C_0=\pi_*M$ and $C_{s+1}=\ker(F_s\to C_s)$.
There is a tower starting at $Y_0=M$ with cofiber sequences
$K_s\to Y_s\to Y_{s+1}\to\Sigma K_s$. The free suspension module $K_s$
has homotopy $\Sigma^sF_s$, and $\pi_*Y_s=\Sigma^s C_s$. The first map
induces the specified surjection, the second induces zero, and the
boundary induces the suspended inclusion $C_{s+1}\hookrightarrow F_s$.
The last $Y_{s+1}$ is zero.

## Proof sketch

Choose representatives for the images of the homogeneous basis of
$\Sigma^sF_s$, using $[\Sigma^dE,Y_s]_E=\pi_dY_s$. Take the cofiber
of their wedge map; surjectivity and the long exact sequence give the
suspended kernel and boundary formula. At the last step the kernel
vanishes. Arbitrary homogeneous basis cardinalities are allowed.

## Depends on

- [Module spectra over a ring spectrum](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Homotopy groups of a spectrum](../../../../stable-homotopy-theory/stable-homotopy-groups.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell, and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, Chapter IV, §5, equations (5.1)–(5.2) and conditions (i)–(v), p. 83.
