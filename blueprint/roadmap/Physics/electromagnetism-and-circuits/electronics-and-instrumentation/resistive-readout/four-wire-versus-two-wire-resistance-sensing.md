# Two-wire and four-wire resistance readings

On the three-branch force path described below, number the four force terminals 0 through 3 in path order. For any two terminals $a\le b$, the potential at $a$ minus the potential at $b$, divided by the nonzero path current, equals the sum of the branch resistances from $a$ to $b$ (zero if $a=b$). A two-wire reading includes the force leads; a four-wire reading excludes them when the separate sense leads carry zero current.

A known signed DC current $I\ne0$ passes through a force lead of resistance $r_1$, an ohmic specimen of resistance $R_x>0$, and a return force lead of resistance $r_2$, in series. Both lead resistances are finite and nonnegative. Orient voltage as the potential on the current-entry side minus that on the return side for positive $I$. Assume no leakage or offset voltages in the leads or specimen.

- **Two wires:** sense the drop $V_2$ across the outer force terminals. The branch drops add: $V_2=Ir_1+IR_x+Ir_2$.
- **Four wires:** connect separate sense leads directly to the two specimen terminals, inside the force-lead drops. An ideal voltmeter draws zero current. Both sense leads therefore have zero drop for any finite resistance, and the meter sees the specimen drop $V_4=IR_x$.

Consequently

$$
\frac{V_2}{I}=R_x+r_1+r_2,\qquad \frac{V_4}{I}=R_x.
$$

The excess in the two-wire reading is strictly positive exactly when $r_1+r_2>0$. The four-wire equality is an ideal-input result: a finite meter input can draw current and is not covered by it. Moving either sense contact outside a current-carrying connection includes that connection's drop again.

## Expansion

Statement prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)

Proof prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)

## Sources

- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Kelvin (4-wire) Resistance Measurement](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/kelvin-resistance-measurement/), comparison of the two-wire loop with separate potential leads.
