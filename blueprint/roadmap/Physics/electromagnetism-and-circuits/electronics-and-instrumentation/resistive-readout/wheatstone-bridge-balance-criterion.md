# When a Wheatstone bridge balances

A null reading determines a resistance ratio without requiring the magnitude of the supply voltage. The supply must still be on: zero excitation gives a null for every choice of arms.

Take an open-detector DC bridge with positive ohmic arms $A,B$ (left, top to bottom) and $C,D$ (right, top to bottom), with output measured left minus right. Let the common top-to-bottom excitation be $E\ne0$. The detector reads zero if and only if

$$
BC=AD,\qquad\text{equivalently}\qquad \frac{A}{B}=\frac{C}{D}.
$$

Indeed, the bridge output is $E$ times the difference of $B/(A+B)$ and $D/(C+D)$. Divide by the nonzero excitation and clear the positive denominators. The equality becomes $B(C+D)=D(A+B)$; canceling $BD$ leaves $BC=AD$. Every step is reversible.

If $B$ is unknown and the other three arms are known, a null therefore identifies $B=AD/C$. Equal arms are sufficient but not necessary: arms $2,4$ on the left and $3,6$ on the right, in the same resistance units, balance at a common midpoint potential of $2E/3$.

## Depends on

- [Wheatstone bridge and its oriented output voltage](wheatstone-bridge-output.md)

## Proof depends on

- [Wheatstone bridge and its oriented output voltage](wheatstone-bridge-output.md)

## Sources

- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/), the standard Wheatstone bridge and its null detector.
- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §1, figure 1-3, for the two resistive branches. The general ratio criterion is given by Kuphaldt and Kester.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.3.
