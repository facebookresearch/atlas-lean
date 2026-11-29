# Jeans instability of a uniform self-gravitating medium

Linearizing the Euler–Poisson equations about a uniform static medium, with the Jeans swindle, gives the dispersion relation $\omega^2 = c_s^2 k^2 - 4\pi G\rho_0$: perturbations of wavelength longer than the Jeans length $\sqrt{\pi c_s^2/(G\rho_0)}$ grow exponentially.

Let $G, \rho_0, c_s > 0$. Consider the linearized equations for a density perturbation $\rho_1$, velocity $v_1$ and potential $\Phi_1$ of a barotropic fluid with sound speed $c_s$ about the uniform static state $\rho = \rho_0$, $v = 0$, taking the background potential to vanish (the Jeans swindle, which is inconsistent with Poisson's equation for $\rho_0 \ne 0$):

$$\partial_t\rho_1 + \rho_0\nabla\cdot v_1 = 0, \qquad \partial_t v_1 = -\frac{c_s^2}{\rho_0}\nabla\rho_1 - \nabla\Phi_1, \qquad \nabla^2\Phi_1 = 4\pi G\rho_1 .$$

For $k \in \mathbb R^3 \setminus \{0\}$, $\omega \in \mathbb C$ and $C \ne 0$, there are $V \in \mathbb C^3$ and $P \in \mathbb C$ such that $\rho_1 = C e^{i(k\cdot x - \omega t)}$, $v_1 = V e^{i(k\cdot x - \omega t)}$, $\Phi_1 = P e^{i(k\cdot x - \omega t)}$ solve the system if and only if

$$\omega^2 = c_s^2 |k|^2 - 4\pi G\rho_0 .$$

Then $P = -4\pi GC/|k|^2$, and $V = (\omega C/(\rho_0|k|^2))\, k$ when $\omega \ne 0$. Consequently, with $k_J = \sqrt{4\pi G\rho_0}/c_s$: for $|k| > k_J$ the modes oscillate; for $|k| < k_J$ there is a mode growing as $e^{\gamma t}$ with $\gamma = \sqrt{4\pi G\rho_0 - c_s^2|k|^2}$. The Jeans length is $\lambda_J = 2\pi/k_J = \sqrt{\pi c_s^2/(G\rho_0)}$, and the Jeans mass in the convention $M_J = \tfrac43\pi\rho_0\lambda_J^3$ is $\tfrac43\pi\rho_0(\pi c_s^2/(G\rho_0))^{3/2}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute the plane waves: Poisson's equation gives $-|k|^2P = 4\pi GC$, continuity gives $\omega C = \rho_0\, k\cdot V$, and the momentum equation gives $\omega V = k\,(c_s^2C/\rho_0 + P)$. For $\omega \ne 0$, $V$ is parallel to $k$ and eliminating it gives the dispersion relation. For $\omega = 0$ the momentum equation forces $c_s^2 C/\rho_0 + P = 0$, which is the dispersion relation at $\omega = 0$, and continuity forces $k\cdot V = 0$. Conventions for the Jeans mass differ by numerical factors (a sphere of radius $\lambda_J$ or $\lambda_J/2$); for a collisionless system $c_s$ is replaced by the velocity dispersion and the dispersion relation changes, though the scale does not.

## Sources

- MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, [lecture notes, Section 1.12, “Stability: Jeans mass and spiral structure”](https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/), Eqs. (1.174)–(1.186).
