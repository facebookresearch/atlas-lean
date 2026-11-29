# Field of charged sheets and the parallel-plate capacitance

A uniformly charged plane of surface density $\sigma$ has field of magnitude $\sigma/(2\epsilon_0)$ on each side; two parallel planes with densities $\sigma$ and $-\sigma$ have field $\sigma/\epsilon_0$ between them and none outside, which gives a capacitance $\epsilon_0 A/d$ per area $A$.

Let $\sigma \in \mathbb R$ and $\epsilon_0 > 0$. For a uniform surface charge $\sigma$ on the plane $x_3 = c$, take its field at a point $x$ off the plane to be the limit, as $R \to \infty$, of the Coulomb field of the disk of radius $R$ in that plane centred at the foot $(x_1, x_2, c)$ of $x$. The limit exists and equals

$$E(x) = \frac{\sigma}{2\epsilon_0}\, \operatorname{sgn}(x_3 - c)\, e_3 .$$

Hence for densities $\sigma$ on $x_3 = 0$ and $-\sigma$ on $x_3 = d$, $d > 0$, the superposed field is $(\sigma/\epsilon_0) e_3$ for $0 < x_3 < d$ and $0$ for $x_3 < 0$ or $x_3 > d$. The potential difference between the plates is $V = \sigma d/\epsilon_0$, so the charge per area $A$ of a plate, $Q = \sigma A$, satisfies $Q = CV$ with

$$C = \frac{\epsilon_0 A}{d}.$$

For finite plates this is the idealization that neglects the fringing field at the edges.

## Depends on

None.

## Proof depends on

None.

## Expansion

By symmetry the disk field at a point on its axis is normal; integrating rings gives $(\sigma/2\epsilon_0)\operatorname{sgn}(z)\,(1 - |z|/\sqrt{z^2 + R^2})$ at height $z$ above the centre, which tends to $\sigma/(2\epsilon_0)$. Superpose the two sheets with opposite signs and integrate $E_3$ across the gap. The source obtains the sheet field from Gauss's law on a pillbox.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 5-6, Eqs. (5.3)–(5.6); free online edition, California Institute of Technology, [Chapter 5](https://www.feynmanlectures.caltech.edu/II_05.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 6-10, Eqs. (6.33)–(6.34); free online edition, California Institute of Technology, [Chapter 6](https://www.feynmanlectures.caltech.edu/II_06.html).
