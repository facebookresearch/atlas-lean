# Alexander Theorem on Hard-Sphere Dynamics and Liouville Measure

For finitely many elastic hard spheres, initial data leading to multiple collisions or to infinitely many collisions in finite time form a Lebesgue-null set; off it the collision dynamics is globally defined and preserves energy, momentum and Liouville measure.

Fix $N\ge2$ and a diameter $a>0$. The phase space of $N$ identical hard spheres in $\mathbb{R}^3$ is

$$
\mathcal D=\{(x,v)\in\mathbb{R}^{3N}\times\mathbb{R}^{3N}: |x_i-x_j|\ge a\ \text{for all}\ i\ne j\}.
$$

Spheres move freely, $\dot x_i=v_i$, $\dot v_i=0$, until a pair $i\ne j$ comes into contact, $|x_i-x_j|=a$, with incoming relative velocity, $(v_i-v_j)\cdot n<0$ for $n=(x_i-x_j)/a$. At such a binary collision the velocities are updated by the elastic rule

$$
v_i'=v_i-\bigl((v_i-v_j)\cdot n\bigr)n,\qquad v_j'=v_j+\bigl((v_i-v_j)\cdot n\bigr)n,
$$

and all other velocities are unchanged.

Theorem. There is a Lebesgue-null Borel set $\mathcal N\subset\mathcal D$ such that every $z\in\mathcal D\setminus\mathcal N$ has a unique trajectory $t\mapsto T_tz\in\mathcal D$, defined for all $t\in\mathbb{R}$, whose collision times form a subset of $\mathbb{R}$ with no finite accumulation point, at each of which exactly one pair of spheres is in contact and collides by the elastic rule, with free motion in between. The maps $T_t$ send $\mathcal D\setminus\mathcal N$ bijectively onto itself, satisfy $T_{t+s}=T_t\circ T_s$, preserve Lebesgue measure on $\mathcal D$, and conserve the kinetic energy $\tfrac12\sum_i|v_i|^2$, the momentum $\sum_iv_i$ and the angular momentum $\sum_ix_i\times v_i$.

## Context

This is the mathematical foundation of event-driven molecular dynamics, the first molecular dynamics method, and of rigorous kinetic theory for hard spheres such as derivations of the Boltzmann equation.

## Depends on

None.

## Proof depends on

None.

## Expansion

The elastic rule is a linear involution in velocity space with determinant of absolute value one that preserves energy and momentum and maps incoming to outgoing velocities; angular momentum is conserved because the impulse is along $x_i-x_j$. The core estimate shows that, for initial data in a bounded set, the measure of the set of data that experience, within a short time $\delta$, a collision involving three spheres simultaneously or a grazing near-triple configuration is $o(\delta)$, so covering $[0,T]$ by $T/\delta$ intervals and letting $\delta\to0$ shows that the bad set on $[0,T]$ is null; a countable union over $T$ and over bounded sets of initial data gives $\mathcal N$. Infinitely many collisions in finite time force an accumulation of collisions, which is excluded off a null set by the same estimate. Liouville invariance follows because free flight and the collision map preserve Lebesgue measure and the boundary-crossing change of variables has unit Jacobian. Needed sub-lemmas are the geometric measure estimate for triple encounters, measurability of collision times, and the gluing of free flows across the collision boundary.

## Sources

- R. K. Alexander, Time evolution for infinitely many hard spheres, Commun. Math. Phys. 49 (1976) 217-232. [doi:10.1007/BF01608728](https://doi.org/10.1007/BF01608728)
- B. J. Alder, T. E. Wainwright, Studies in molecular dynamics. I. General method, J. Chem. Phys. 31 (1959) 459-466. [doi:10.1063/1.1730376](https://doi.org/10.1063/1.1730376)
