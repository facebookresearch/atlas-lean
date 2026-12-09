# Action of a free relativistic particle

The action of a free particle of mass $m > 0$ is $-mc^2$ times its proper time. The Legendre transform of its Lagrangian $-mc^2\sqrt{1 - |v|^2/c^2}$ yields exactly the relativistic momentum and energy of the particle, its critical paths are the uniform motions, and the action is Lorentz invariant.

Let $c > 0$ and $m > 0$, and let $B_c = \{ v \in \mathbb{R}^3 : |v| < c \}$. For a $C^2$ path $x \colon [t_0, t_1] \to \mathbb{R}^3$ with $\dot x(t) \in B_c$, the action is

$$
S[x] = -m c^2 \int_{t_0}^{t_1} \sqrt{1 - \frac{|\dot x|^2}{c^2}}\, dt = -m c^2\, \Delta \tau ,
$$

where $\Delta\tau$ is the proper time along the worldline $(t, x(t))$. Write $L(v) = -m c^2 \sqrt{1 - |v|^2/c^2}$ and $\gamma(v) = (1 - |v|^2/c^2)^{-1/2}$.

1. The canonical momentum $p(v) = \nabla L(v)$ equals the relativistic momentum $\gamma(v)\, m v$ of [the energy–momentum page](relativistic-energy-and-momentum.md), and $v \mapsto p(v)$ is a $C^\infty$ diffeomorphism from $B_c$ onto $\mathbb{R}^3$ with inverse $p \mapsto p c / \sqrt{|p|^2 + m^2 c^2}$.
2. The Legendre energy $p \cdot v - L$ equals the relativistic energy $E = \gamma(v)\, m c^2$ of that page, so by its energy–momentum relation the Hamiltonian is $H(p) = \sqrt{|p|^2 c^2 + m^2 c^4}$.
3. A path is a critical point of $S$ among paths with the same endpoints if and only if $\dot x$ is constant.
4. For $0 < v_0 < c$, uniformly for $|v| \le v_0$, $L(v) = -m c^2 + \tfrac12 m |v|^2 + \tfrac18 m |v|^4 / c^2 + O(|v|^6 / c^4)$, so up to the constant $-mc^2$ the Lagrangian reduces to the Newtonian kinetic energy.
5. $S$ is invariant under Lorentz transformations of the worldline that preserve the time orientation, since proper time is.

For $m = 0$ the Lagrangian vanishes identically and the statements above degenerate; massless particles need a different action.

## Depends on

- [Relativistic energy and momentum of a particle](relativistic-energy-and-momentum.md): the momentum and energy that parts 1 and 2 identify

## Proof depends on

- [Relativistic energy and momentum of a particle](relativistic-energy-and-momentum.md): the relation $E^2 - |\mathbf p|^2c^2 = m^2c^4$ used to write the Hamiltonian

## Expansion

Part 1: differentiate $L$; the inverse map follows by solving $|p|^2 = m^2 |v|^2 / (1 - |v|^2/c^2)$ for $|v|$. Part 2: $p \cdot v - L = \gamma m |v|^2 + m c^2 / \gamma = \gamma m c^2$; the Hamiltonian then follows from the energy–momentum relation. Part 3: $L$ does not depend on $x$, so the Euler–Lagrange equation says $p(\dot x)$ is constant, and by part 1 so is $\dot x$. Part 4 is the binomial series of $\sqrt{1 - u}$ with a remainder bound on $u \le v_0^2 / c^2 < 1$. Part 5 is the invariance of $c^2\,dt^2 - |dx|^2$. A good expansion separates the proper-time functional, the Legendre map, and the nonrelativistic limit; coupling the action to a four-potential gives the relativistic form of [the charged-particle Lagrangian](../hamiltonian-and-lagrangian-mechanics/lorentz-force-from-a-charged-particle-lagrangian.md).

## Sources

- D. Tong, *String Theory*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/string/string.pdf), University of Cambridge, §1.1, Eqs. (1.1) (the action, with momentum and energy), (1.2) (the action as proper time) and (1.6) (Lorentz invariance), in units with $c = 1$.
- L. Susskind and A. Friedman, *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Lecture 3 (relativistic laws of motion; the action of a free particle and $E = mc^2$). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Special Relativity and Electrodynamics (Spring 2012), lecture 3, "Relativistic laws of motion and E = mc^2". [lecture page](https://theoreticalminimum.com/courses/special-relativity-and-classical-field-theory/2012/spring/lecture-3)
