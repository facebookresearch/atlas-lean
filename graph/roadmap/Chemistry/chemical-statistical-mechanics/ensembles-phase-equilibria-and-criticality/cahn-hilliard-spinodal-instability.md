# Cahn-Hilliard Spinodal Instability Criterion

A uniform composition evolving by the linearised Cahn-Hilliard equation is unstable exactly when the bulk free-energy density is locally concave there. Fluctuations with wavenumbers below a cutoff grow, and the fastest-growing wavenumber is the cutoff divided by $\sqrt{2}$.

Let $d \ge 1$, $f \in C^2(\mathbb{R})$, $\kappa > 0$, mobility $M > 0$ and $c_0 \in \mathbb{R}$. The Cahn-Hilliard equation

$$
\partial_t c = M \, \Delta \big( f'(c) - 2\kappa \Delta c \big)
$$

is the conserved gradient flow of $F[c] = \int \big( f(c) + \kappa |\nabla c|^2 \big) \, dx$, and its linearisation at the uniform state $c_0$ is $\partial_t u = M \Delta \big( f''(c_0) u - 2\kappa \Delta u \big)$. For $u_0 \in L^2(\mathbb{R}^d)$, its solution has Fourier transform $\hat u(k, t) = e^{t \omega(|k|)} \hat u_0(k)$ with dispersion relation

$$
\omega(k) = - M k^2 \big( f''(c_0) + 2\kappa k^2 \big) .
$$

1. If $f''(c_0) \ge 0$, then $\omega(k) \le 0$ for all $k \ge 0$ and $\|u(t)\|_{L^2} \le \|u_0\|_{L^2}$ for all $t \ge 0$.
2. If $f''(c_0) < 0$, put $k_c = \sqrt{-f''(c_0)/(2\kappa)}$. Then $\omega(k) > 0$ exactly for $0 < k < k_c$, the maximum of $\omega$ over $k \ge 0$ is attained only at $k_m = k_c / \sqrt{2}$ with value

$$
\omega(k_m) = \frac{M f''(c_0)^2}{8 \kappa},
$$

$\|u(t)\|_{L^2} \le e^{t \omega(k_m)} \|u_0\|_{L^2}$, and $\|u(t)\|_{L^2} \to \infty$ as $t \to \infty$ whenever $\hat u_0$ does not vanish almost everywhere on $\{ k : 0 < |k| < k_c \}$.

On a periodic box of side $L$ the allowed wavenumbers are $2\pi |n| / L$ with $n \in \mathbb{Z}^d$, so the uniform state is linearly unstable if and only if $f''(c_0) < 0$ and $L > 2\pi / k_c$.

## Context

The criterion defines the spinodal region of a binary mixture or alloy, inside the coexistence region of the phase diagram, where phase separation proceeds by spontaneous growth of composition waves instead of nucleation. The predicted characteristic wavelength $2\pi/k_m$ explains the periodic microstructures seen in spinodally decomposed glasses, alloys and polymer blends.

## Depends on

None.

## Proof depends on

None.

## Expansion

The variational derivative of $F$ is $f'(c) - 2\kappa \Delta c$, and conserved gradient flow means $\partial_t c = M \Delta (\delta F / \delta c)$. Linearising $f'(c_0 + u) = f'(c_0) + f''(c_0) u + o(u)$ and taking the Fourier transform turns the linear equation into the family of scalar ODEs $\partial_t \hat u(k) = \omega(|k|) \hat u(k)$. The sign analysis of the quartic $\omega$ is elementary: its derivative vanishes at $k^2 = -f''(c_0)/(4\kappa) = k_c^2/2$, where the value is $M f''(c_0)^2/(8\kappa)$. Plancherel's theorem converts pointwise Fourier bounds into $L^2$ bounds, and growth to infinity follows by monotone convergence over the set where $\omega > 0$ and $\hat u_0 \neq 0$. Prerequisites are the Fourier transform and Plancherel theorem on $L^2(\mathbb{R}^d)$, Fourier multipliers solving constant-coefficient linear evolution equations, and the variational derivative of the gradient free-energy functional.

## Sources

- [J. W. Cahn and J. E. Hilliard, Free energy of a nonuniform system. I. Interfacial free energy, J. Chem. Phys. 28 (1958) 258-267](https://doi.org/10.1063/1.1744102)
- [J. W. Cahn, On spinodal decomposition, Acta Metall. 9 (1961) 795-801](https://doi.org/10.1016/0001-6160%2861%2990182-1)
