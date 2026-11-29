# Larmor's theorem

Viewed from a frame rotating about the field direction with the Larmor angular velocity $-qB/(2m)$, a charge in an axially symmetric force field plus a uniform magnetic field moves as if the magnetic field were absent, apart from a centrifugal correction of second order in $B$.

Let $q \ne 0$, $m > 0$, $B \in \mathbb R^3$ constant and $\omega_L = -qB/(2m)$. Let $F : \mathbb R^3 \to \mathbb R^3$ be continuous and equivariant under rotations about the axis $\mathbb R B$ through the origin ($F(Rr) = RF(r)$ for each such rotation $R$; every central force $F(r) = f(|r|)\, r/|r|$ qualifies). Let $R(t) = \exp(t[\omega_L]_\times)$ be the rotation by angle $|\omega_L| t$ about $\omega_L$, and $r(t) = R(t) r'(t)$. Then $r$ solves the nonrelativistic equation

$$m\ddot r = F(r) + q\,\dot r\times B$$

if and only if $r'$ solves

$$m\ddot r' = F(r') + m\,\omega_L\times(\omega_L\times r') .$$

The extra term has magnitude $q^2 |B|^2 |r'_\perp|/(4m)$, where $r'_\perp$ is the component perpendicular to $B$. Hence, to first order in $B$, every motion in the field is a field-free motion with a uniform rotation at the Larmor frequency $|q|\,|B|/(2m)$ superposed. For an electron, $q = -q_e$ and $\omega_L = q_e B/(2m)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $R(t)$ commutes with the rotations about $\omega_L$ and fixes $B$, differentiate twice: $\ddot r = R(\ddot r' + 2\omega_L\times\dot r' + \omega_L\times(\omega_L\times r'))$ and $\dot r = R(\dot r' + \omega_L\times r')$. Use $R(a)\times B = R(a\times B)$ and $F(Rr') = RF(r')$, cancel $R$. The Coriolis term $-2m\omega_L\times\dot r'$ cancels $q\dot r'\times B$ because $qB = -2m\omega_L$, and $q(\omega_L\times r')\times B - m\omega_L\times(\omega_L\times r') = m\,\omega_L\times(\omega_L\times r')$. The same argument applies to several charges with equal $q/m$ and mutually rotation-invariant interactions, such as the electrons of an atom.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 34-5, Eqs. (34.18)–(34.22); free online edition, California Institute of Technology, [Chapter 34](https://www.feynmanlectures.caltech.edu/II_34.html).
