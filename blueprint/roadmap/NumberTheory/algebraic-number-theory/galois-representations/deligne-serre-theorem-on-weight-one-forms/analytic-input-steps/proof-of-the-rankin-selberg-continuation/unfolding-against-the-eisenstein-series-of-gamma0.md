# Unfolding against the Eisenstein series of Γ₀(N)

Let $N \ge 1$, let $D$ be a fundamental set for $\Gamma_0(N)$ in the upper half-plane, with the hyperbolic measure
$d\mu = dx\, dy / y^2$, and let $E_N(z, s)$ be the Eisenstein series of $\Gamma_0(N)$ at the cusp $\infty$. Let $F$ be a measurable
function on the upper half-plane with $F(\gamma z) = F(z)$ for $\gamma \in \Gamma_0(N)$, and let $s \in \mathbb{C}$ with
$\sigma = \operatorname{Re}(s) > 1$ be such that $\int_{\mathrm{strip}} |F(z)|\, y^\sigma\, d\mu < \infty$, the strip being
$0 \le \operatorname{Re}(z) < 1$. Then $F(z) E_N(z, s)$ is integrable on $D$, and

$$\int_D F(z)\, E_N(z, s)\, d\mu = \int_{\mathrm{strip}} F(z)\, y^s\, d\mu.$$

The proof writes $E_N(z, s)$ as $\sum_{\gamma \in \Gamma_\infty \backslash \Gamma_0(N)} \operatorname{Im}(\gamma z)^s$, applies Tonelli's theorem
to $|F(z)| \operatorname{Im}(\gamma z)^\sigma$ for the integrability, and then exchanges the sum and the integral, moves each term to
$\gamma D$, integrates over the union of the translates, and uses $1$-periodicity to equate that integral with the strip integral.

## Sources

- H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 21 (notes by B. Mirza): the
  unfolding of the integral over $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$ into the integral over
  $U \backslash \mathbb{H} = \{x + iy : 0 \le x \le 1, y > 0\}$ (formula (2)), for level one.
