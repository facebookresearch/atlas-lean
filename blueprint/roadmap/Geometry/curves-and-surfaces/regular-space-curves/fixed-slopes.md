# Fixed slopes, circular helices and tangent offsets

A line of sight along which the unit tangent has constant projection detects a fixed slope. The path need not wind around a circular cylinder: the slope fixes one ratio, whereas a circular helix has two constant invariants. The same line of sight explains a different observation. Unwinding a taut tangent line along a constant-slope curve keeps its free end in one plane.

## Expansion

- A unit-speed curve has fixed slope if $\langle T,w\rangle$ is constant for some fixed unit vector $w$. Equivalently its spherical tangent stays at one height above the equator perpendicular to $w$.
- On a connected arc with $\kappa>0$, fixed slope implies a constant ratio $\tau/\kappa$: $w$ has no normal component, its binormal component is constant and nonzero, and $\kappa\langle T,w\rangle=\tau\langle B,w\rangle$.
- Conversely, for constant $c=\tau/\kappa$, the nonzero vector $cT+B$ is fixed and defines an axis. This includes $c=0$. Prescribing a varying positive $\kappa$ and $\tau=c\kappa$ gives fixed-slope examples that are not circular helices.
- If $\tau$ is nowhere zero as well, a fixed nonzero direction makes a constant angle with $B$ exactly when it is perpendicular to every $N$: differentiate its scalar product with $B$ and use $B'=-\tau N$. Perpendicularity to $N$ is in turn equivalent to constant angle with $T$, by $T'=\kappa N$.
- For $h(u)=(a\cos u,a\sin u,bu)$, $a>0$, $b\in\mathbb R$, put $d=\sqrt{a^2+b^2}$. Its speed is $d$, its curvature is $a/d^2$, and its torsion in the convention $B'=-\tau N$ (arc-length derivative) is $b/d^2$.
- The spherical tangent of $h$ traverses the latitude of height $b/d$ and radius $a/d$. Its length, and hence the total curvature for one full turn in $u$, is $2\pi a/d$.
- Given constants $k>0$ and $q\in\mathbb R$, take $a=k/(k^2+q^2)$ and $b=q/(k^2+q^2)$. Up to proper motion the curve with these invariants is the corresponding arc of $h$ with $u=(s-s_0)/d$ in distance time, or angular speed $v/d$ in a constant-speed parameter of speed $v>0$. At $q=0$ it is circular.
- If a smooth regular curve on $\mathbb R$ has chord lengths $\|r(t+h)-r(t)\|$ independent of $t$ for each $h$, it traces a line, a circle or a circular helix at constant speed. The quadratic coefficient of squared chord length fixes speed; at that speed the fourth fixes curvature, and for constant positive curvature the sixth fixes $\tau^2$. Continuity then gives a constant signed torsion, but the chord data cannot distinguish reflected helices.
- For unit-speed $r$ the tangent offset $j(s)=r(s)+(s_0-s)T(s)$ is an involute. Its velocity is $(s_0-s)T'(s)$; on an arc of positive curvature it is regular except at $s_0$ if that parameter belongs to the arc.
- For fixed slope, $\langle j(s),w\rangle$ is constant, so the whole involute lies in a plane normal to $w$, even at a stationary point of the offset.

## Depends on

- [The frame of a bending arc](frame.md)
- [Recovering a curve up to proper motion](reconstruction.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Ex. 3.9, p. 31; Ex. 5.1, p. 48; Th. 5.9 and Exs. 5.10–5.11, p. 50; Exs. 5.15–5.16, p. 53 and hints pp. 190–191.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.2, Th. 8.5, pp. 307–308 (classification for nonzero torsion); Ex. E.91, p. 311 (the nonzero-ratio case). The sign of the displayed helix invariant here follows the ordered triple product, rather than importing a sign from the classification.
