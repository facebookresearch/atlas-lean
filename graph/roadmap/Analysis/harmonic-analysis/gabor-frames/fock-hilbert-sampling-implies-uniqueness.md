# Gaussian supremum uniqueness from Hilbert Fock sampling off two points

Fix a real parameter $\alpha>0$. Let $\mathcal F_\alpha^2$ consist of the entire functions $f:\mathbb C\to\mathbb C$ with finite Hilbert norm given by

$$
\|f\|_{\alpha,2}^2=\frac{\alpha}{\pi}\int_{\mathbb C}|f(x+iy)|^2 e^{-\alpha|x+iy|^2}\,dx\,dy.
$$

Let $\Gamma\subseteq\mathbb C$ be locally finite, meaning that its intersection with every compact subset of $\mathbb C$ is finite. Suppose $\Gamma$ is a sampling set for $\mathcal F_\alpha^2$ and remains a sampling set after removal of two distinct points $\zeta_1,\zeta_2\in\Gamma$. Explicitly, for each $E\in\{\Gamma,\Gamma\setminus\{\zeta_1,\zeta_2\}\}$ there are constants $A_E,B_E>0$ such that, for every $f\in\mathcal F_\alpha^2$,

$$
A_E\|f\|_{\alpha,2}^2\le \sum_{\gamma\in E}e^{-\alpha|\gamma|^2}|f(\gamma)|^2\le B_E\|f\|_{\alpha,2}^2.
$$

Then the only $g\in\mathcal F_\alpha^\infty$ that vanishes at every point of $\Gamma$ is the zero function.

## Depends on

- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Gaussian supremum Bargmann–Fock space](fock-gaussian-supremum-space.md)

## Proof depends on

None.

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*, Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §2, arXiv p. 4, the two-factor division argument following Lemma 2.3.
