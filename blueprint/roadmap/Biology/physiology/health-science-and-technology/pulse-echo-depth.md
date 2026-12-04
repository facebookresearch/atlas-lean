# Reflector depth from diagnostic pulse-echo time

In a homogeneous medium, the delay between transmitting a pulse and receiving its echo at the same transducer measures a round trip. Depth along the beam is half the distance traveled, not the full distance.

Let $c>0$ be the constant speed of sound and $t\ge0$ the travel time after any instrument delay has been removed. Assume a stationary reflector, a straight outgoing path of length $d\ge0$ and a return along the same path at the same speed.

**Lemma.** The one-way reflector depth is

$$
d=\frac{ct}{2}.
$$

**Derivation.** Each leg takes $d/c$, so $t=2d/c$. For $c=1540$ m/s and $t=80$ microseconds the depth is 0.0616 m, or 6.16 cm. Time alone does not identify a depth without a speed assumption. A path through layers with different speeds need not obey the formula with any one layer's speed.

## Depends on

None; the propagation model is specified above.

## Proof depends on

None beyond constant-speed travel time and arithmetic.

## Sources

- P. P. Urone and R. Hinrichs, [College Physics 2e, §17.7, Ultrasound](https://openstax.org/books/college-physics-2e/pages/17-7-ultrasound), “Ultrasound in Medical Diagnostics,” Figure 17.42 (echo return time and reflector distance).
- J. C. Lacefield, “Ultrasound Imaging,” in [Diagnostic Radiology Physics: A Handbook for Teachers and Students](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1564webNew-74666420.pdf), IAEA, §§13.1 and 13.2.3, pp. 311 and 317 (arrival-time mapping at assumed speed; round-trip travel to and from depth).
