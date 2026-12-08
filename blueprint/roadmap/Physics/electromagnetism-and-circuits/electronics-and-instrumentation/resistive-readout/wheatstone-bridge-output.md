# Wheatstone bridge and its oriented output voltage

A Wheatstone bridge compares the midpoints of two voltage dividers driven by the same source. The ordered pair of detector terminals matters: exchanging those terminals reverses the sign of the reading.

An ideal DC source sets the top rail to $E\in\mathbb R$ and the bottom rail to zero. The left leg runs from the top rail through resistor $A$ to midpoint $L$, then through $B$ to the bottom rail. The right leg runs through $C$, midpoint $M$, and $D$ in that order. All four resistors are positive, linear and ohmic. An open-circuit voltage detector draws no current between the midpoints. Define the output as the potential at $L$ minus the potential at $M$.

Current balance makes the current in the left leg $E/(A+B)$ and the current in the right leg $E/(C+D)$. The midpoint potentials are the drops across the two bottom resistors. Applying the unloaded divider rule to each leg gives

$$
V_{\rm out}=E\left(\frac{B}{A+B}-\frac{D}{C+D}\right).
$$

For example, with four equal arms both midpoints sit at $E/2$, so the detector reads zero even when the source is on. A detector that draws appreciable current couples the legs; treating them as independent dividers then gives the wrong model.

## Expansion

Statement prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)
- [Voltage and current at a resistively loaded port](../../circuit-theory/kron-reduction-and-thevenin-norton-equivalents/one-port-resistive-load.md)

Proof prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)
- [Voltage and current at a resistively loaded port](../../circuit-theory/kron-reduction-and-thevenin-norton-equivalents/one-port-resistive-load.md)

## Sources

- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §1, figures 1-2 and 1-3, for the progression from a single divider to two branches read differentially.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.3.
- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/), the standard Wheatstone bridge and its null detector.
