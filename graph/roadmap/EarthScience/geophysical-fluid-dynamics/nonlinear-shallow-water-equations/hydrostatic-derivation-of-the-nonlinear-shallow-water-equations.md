# Hydrostatic derivation of the nonlinear shallow-water equations

Let $I,J\subseteq\mathbb R$ be nonempty open intervals of time $t$ and horizontal position $x$, respectively. In a straight rectangular channel, measure height $z$ upwards from the flat bed. The liquid occupies $0<z<h(t,x)$, where the total depth $h:I\times J\to(0,\infty)$ is $C^1$. The flow is planar, inviscid and nonrotating, with constant density $\rho>0$ and no body force except gravity of constant magnitude $g>0$ directed downwards.

Let the horizontal and vertical velocity components $U,w$ and the pressure $p$ be real-valued $C^1$ functions of $(t,x,z)$ up to the bed and surface. Assume incompressibility and horizontal momentum balance in the liquid:

$$
U_x+w_z=0,\qquad \rho(U_t+U U_x+w U_z)=-p_x.
$$

The bed is impermeable and the surface moves with the liquid:

$$
w(t,x,0)=0,\qquad w(t,x,h(t,x))=h_t(t,x)+U(t,x,h(t,x))\,h_x(t,x).
$$

Suppose that throughout each column the horizontal velocity is independent of height and the [pressure is hydrostatic](../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md), with constant surface pressure $p_0\in\mathbb R$. That is, for some $u\in C^1(I\times J;\mathbb R)$,

$$
U(t,x,z)=u(t,x),\qquad p(t,x,z)=p_0+\rho g\bigl(h(t,x)-z\bigr).
$$

Then $(h,u)$ satisfies the [primitive form](shallow-water-primitive-iff-quasilinear.md) of the [one-dimensional nonlinear shallow-water equations](shallow-water-conservative-iff-primitive.md) pointwise on $I\times J$, with gravity $g$.

## Depends on

- [Euler equations in Kelvin's circulation theorem](../../../Physics/fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md): only incompressibility and the horizontal momentum equation for planar flow with gravitational potential $gz$.
- [Hydrostatic pressure profile in depth coordinates](../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)
- [Conservative and primitive shallow-water forms agree at positive depth](shallow-water-conservative-iff-primitive.md)
- [Primitive equations as a quasilinear system](shallow-water-primitive-iff-quasilinear.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Remarks

The source's claims beyond the statement above. Lamb motivates hydrostatic pressure by estimating the effect of vertical acceleration for a gently sloping wave whose horizontal scale greatly exceeds the depth. Lamb distinguishes this approximation from linearisation in the wave amplitude (Art. 172, (21) and discussion, pp. 258–259). Tong takes the horizontal velocity to be uniform in each column (§4.3.1, p. 127). Lamb uses the [characteristic speeds](shallow-water-characteristic-speeds.md) and [Riemann invariants](shallow-water-riemann-invariant-transpor.md) to explain why the front of a travelling elevation steepens until vertical acceleration matters (Art. 187, (5)–(13), pp. 279–280).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 169, (1)–(2), p. 254, the horizontal equation preceding (3) and (6)–(7), p. 255; Art. 172, (21), pp. 258–259; Art. 187, (1)–(3), p. 278, and (5)–(13) with the discussion on pp. 279–280. Here $h$ denotes the sum of Lamb's mean depth and surface elevation $\eta$. The hydrostatic profile and uniformity of $U$ in $z$ are separate hypotheses, and the derivatives are classical.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF dated 10 June 2026, §4.3, (4.28), p. 126, and §4.3.1, (4.30)–(4.33), pp. 127–128. The vertical integration and pressure substitution here use one horizontal coordinate, no rotation and $h=H+\eta$ with Tong's bed shifted to $z=0$. Lamb supplies the finite-amplitude setting.
