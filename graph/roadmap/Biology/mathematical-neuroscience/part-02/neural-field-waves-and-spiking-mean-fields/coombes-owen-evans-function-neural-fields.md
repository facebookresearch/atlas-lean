# Coombes-Owen Evans function for integral neural field equations

For integral neural field equations with Heaviside firing, an Evans function built from perturbations of the threshold crossings has zeros exactly at the eigenvalues of a travelling pulse in a right half-plane; for exponential kernels it is explicit, the slow pulse is unstable and no unstable zero is found on the computed fast branch.

Let $u_t = -u + \int_{\mathbb{R}} w(x - y) H\big(u(y,t) - \theta\big) dy - g a$, $a_t = \varepsilon(u - a)$, with $w$ even, integrable and bounded uniformly continuous on $\mathbb{R}$ (for example $w(x) = e^{-|x|}/2$), $\theta > 0$, $g \ge 0$, $\varepsilon > 0$, and let $q(\xi)$, $\xi = x - ct$, be a travelling pulse crossing the threshold transversally at exactly two points $\xi_1 > \xi_2$. Consider the spectral problem of Coombes and Owen obtained by linearizing the motion of the two threshold-crossing positions (an interface linearization), with perturbations in the space of bounded uniformly continuous functions; it is not the Frechet derivative of the threshold nonlinearity on that space, which is not differentiable there. Let $M = \begin{pmatrix} -1 & -g \\ \varepsilon & -\varepsilon \end{pmatrix}$ and define the kernel $\eta(s, \lambda) = \int_0^\infty e^{-\lambda t} [e^{tM}]_{11}\, w(s + ct)\, dt$ for $\operatorname{Re}\lambda > \max \operatorname{Re}\,\mathrm{spec}(M)$.

**Theorem (Coombes and Owen, 2004).** Under the hypotheses above, eigenvalues $\lambda$ of the linearization with $\operatorname{Re}\lambda > \max \operatorname{Re}\,\mathrm{spec}(M)$ are exactly the zeros of the Evans function

$$
\mathcal E(\lambda) = \det\big(I - \mathcal A(\lambda)\big), \qquad \mathcal A_{jk}(\lambda) = \frac{\eta(\xi_j - \xi_k, \lambda)}{|q'(\xi_k)|} \quad (j, k \in \{1, 2\}) ,
$$

the slope divisor belonging to the source column $k$. $\mathcal E$ is analytic in this half-plane, real for real $\lambda$, and $\mathcal E(0) = 0$ by translation invariance. For the exponential kernel the authors compute $\mathcal E$ explicitly and track its zeros along the fast and slow pulse branches: the slow pulse has a positive real zero and is unstable, and no zero with positive real part is found on the tracked fast branch in the parameter ranges computed; this is not a certificate excluding all complex unstable zeros elsewhere.

## Depends on

- [Pinto-Ermentrout travelling pulses in synaptically coupled excitable networks](pinto-ermentrout-neural-field-travelling-pulses.md)

## Proof depends on

- [Argument principle for a simple closed curve](../../../../Analysis/complex-analysis/cauchy-theory/argument-principle/argument-principle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linearization of the integral neural field about a travelling wave with Heaviside firing.
2. Construction of the Evans function from threshold-crossing perturbations and its analyticity.
3. Explicit Evans functions for exponential kernels and the stability of fast and slow pulses.

## Sources

- [S. Coombes and M. R. Owen, *Evans functions for integral neural field equations with Heaviside firing rate function*, SIAM J. Appl. Dyn. Syst. 3 (2004), 574-600](https://doi.org/10.1137/040605953)
