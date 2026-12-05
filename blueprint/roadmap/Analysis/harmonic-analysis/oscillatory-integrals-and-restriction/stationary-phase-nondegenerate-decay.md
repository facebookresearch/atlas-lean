# Higher-dimensional stationary phase estimate

An oscillatory integral in $\mathbb{R}^d$ with smooth compactly supported amplitude and a smooth real phase having only nondegenerate critical points decays at the sharp rate $\lambda^{-d/2}$ as $\lambda \to \infty$.

Let $d \ge 1$, let $\Omega \subseteq \mathbb{R}^d$ be open, let $\phi \in C^\infty(\Omega; \mathbb{R})$, and let $\psi \in C_c^\infty(\Omega; \mathbb{C})$. Suppose that $\phi$ has a unique critical point $x_0 \in \mathrm{supp}(\psi)$ (so $\nabla \phi(x_0) = 0$ and $\nabla \phi(x) \neq 0$ for all $x \in \mathrm{supp}(\psi) \setminus \{x_0\}$) and that its Hessian matrix $H = D^2 \phi(x_0)$ is nondegenerate, i.e., $\det H \neq 0$.

Then there exists a constant $C > 0$ depending only on $d$, $\phi$, and $\psi$ such that for all real $\lambda \ge 1$,

$$\left| \int_{\mathbb{R}^d} e^{i \lambda \phi(x)} \psi(x)\,dx \right| \le C \lambda^{-d/2}.$$

More precisely, writing $\mathrm{sgn}(H)$ for the signature (number of positive eigenvalues minus number of negative eigenvalues) of $H$, the integral satisfies the asymptotic expansion

$$\int_{\mathbb{R}^d} e^{i \lambda \phi(x)} \psi(x)\,dx = \left(\frac{2\pi}{\lambda}\right)^{d/2} |\det H|^{-1/2} e^{i\lambda\phi(x_0) + i \frac{\pi}{4} \mathrm{sgn}(H)} \psi(x_0) + O(\lambda^{-d/2 - 1})$$

as $\lambda \to \infty$. By a finite partition of unity, the same $\lambda^{-d/2}$ decay bound holds whenever every critical point of $\phi$ in $\mathrm{supp}(\psi)$ is nondegenerate.

## Depends on

None.

## Proof depends on

- [Van der Corput oscillatory integral lemma](van-der-corput-oscillatory-integral-lemma.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. VIII, §2.3, Proposition 6, pp. 344–346, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
