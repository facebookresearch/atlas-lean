# Falk-Bruch Inequality for Quantum Thermal Correlations

The symmetrised thermal fluctuation of a quantum observable is bounded by an explicit function of its Duhamel (Kubo) susceptibility and a double-commutator sum rule, with equality for the position of a harmonic oscillator.

Let $\mathcal{H}$ be a finite-dimensional Hilbert space, $H$ a self-adjoint operator on $\mathcal{H}$, $\beta > 0$, and $\langle X \rangle = \operatorname{Tr}(X e^{-\beta H}) / \operatorname{Tr}(e^{-\beta H})$ the Gibbs state. For an operator $A \neq 0$ on $\mathcal{H}$ define

$$
b = \tfrac12 \langle A^\ast A + A A^\ast \rangle, \qquad g = \int_0^1 \big\langle e^{s \beta H} A^\ast e^{-s \beta H} A \big\rangle \, ds, \qquad c = \beta \, \langle [A^\ast, [H, A]] \rangle .
$$

Then $g > 0$ and $c \ge 0$. If $c > 0$,

$$
b \le \frac12 \sqrt{g c} \, \coth \sqrt{\frac{c}{4 g}} ,
$$

and if $c = 0$ then $b = g$, which is the limit of the right-hand side as $c \downarrow 0$. For $H = \tfrac12 P^2 + \tfrac12 \omega^2 X^2$ with $\omega > 0$ and $A = X$, interpreted through the oscillator's spectral decomposition, equality holds: $b = (2\omega)^{-1} \coth(\beta\omega/2)$, $g = (\beta\omega^2)^{-1}$ and $c = \beta$.

## Context

The inequality controls quantum fluctuations by linear-response quantities and is the step that converts infrared bounds on the Duhamel two-point function into long-range order for quantum lattice systems, as in the Dyson-Lieb-Simon proof of antiferromagnetic order. It also gives rigorous fluctuation-susceptibility relations for quantum many-body chemistry models.

## Depends on

None.

## Proof depends on

None.

## Expansion

In an eigenbasis of $H$ with energies $E_m$ and Gibbs weights $p_m$, all three quantities are sums over pairs $(m, n)$ with nonnegative weights $|A_{mn}|^2$: $b$ involves $\tfrac12 (p_m + p_n)$, $g$ involves $(p_n - p_m)/(\beta(E_m - E_n))$ (read as $p_m$ when $E_m = E_n$), and $c$ involves $(E_m - E_n)(p_n - p_m)$, which is nonnegative termwise. Writing $u = \beta(E_m - E_n)/2$, each pair contributes to $b$, $g$, $c$ in the ratio $u \coth u : 1 : 4u^2$ up to a common positive factor, so with a probability measure $\nu$ on $u$ one has $b/g = \int u \coth u \, d\nu$ and $c/(4g) = \int u^2 \, d\nu$. The function $\phi(t) = \sqrt{t} \coth \sqrt{t}$ is concave on $[0, \infty)$, so Jensen's inequality gives $b/g \le \phi(c/(4g))$, which is the claimed bound; the oscillator case is a single-frequency measure. Prerequisites are the spectral decomposition of Hermitian matrices, the Duhamel inner product and its positivity, concavity of $\sqrt{t}\coth\sqrt{t}$, and Jensen's inequality for finite measures.

## Sources

- [H. Falk and L. W. Bruch, Susceptibility and Fluctuation, Phys. Rev. 180 (1969), 442-444](https://doi.org/10.1103/PhysRev.180.442)
