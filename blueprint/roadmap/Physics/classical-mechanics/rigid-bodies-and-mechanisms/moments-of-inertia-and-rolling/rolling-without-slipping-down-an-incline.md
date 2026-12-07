# Rolling without slipping down an inclined plane

A round rigid body of mass $m$, radius $R$ and axial moment of inertia $I$ rolling without slipping down a plane of inclination $\alpha$ has constant acceleration $a = g\sin\alpha/(1+k)$ with $k = I/(mR^2)$; after descending a height $h$ from rest its speed is $\sqrt{2gh/(1+k)}$.

Assume: a rigid body symmetric about an axis, with centre of mass on the axis, contact circle of radius $R>0$, mass $m>0$ and moment of inertia $I\ge0$ about that axis; the axis stays horizontal and perpendicular to the line of steepest descent of a fixed plane inclined at $0<\alpha<\pi/2$; uniform gravity $g>0$; the contact point has zero velocity (rolling without slipping, $v = R\omega$); no rolling resistance. Then:

1. The centre moves down the slope with constant acceleration $a = g\sin\alpha/(1+k)$, $k = I/(mR^2)$.
2. The friction force needed is $f = k\,mg\sin\alpha/(1+k)$ up the slope, and the motion is possible with static friction coefficient $\mu_s$ iff $\mu_s \ge k\tan\alpha/(1+k)$.
3. Starting from rest, after the centre descends height $h\ge0$, $v^2 = 2gh/(1+k)$.

For a thin hoop $k=1$, a uniform solid cylinder $k=1/2$, a uniform solid sphere $k = 2/5$.

## Depends on

None.

## Proof depends on

- [Work of a conservative force equals the potential decrease](../../particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md)

## Expansion

Along the slope $ma = mg\sin\alpha - f$, and about the centre $I\dot\omega = fR$ with $\dot\omega = a/R$; eliminating $f$ gives items 1 and 2, with normal force $mg\cos\alpha$. For item 3, the contact force does no work because the contact point is at rest, so the kinetic energy $\tfrac12 mv^2 + \tfrac12 I\omega^2 = \tfrac12(1+k)mv^2$ equals the decrease $mgh$ of gravitational potential energy.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 19-4 (rotational kinetic energy $\tfrac12I\omega^2$, used in item 3): [Chapter 19](https://www.feynmanlectures.caltech.edu/I_19.html).
- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016, Section 11.1 "Rolling Motion": Example 11.1 and Eq. (11.4) (acceleration and the static-friction condition for a cylinder rolling without slipping down an incline), and the subsection "Conservation of Mechanical Energy in Rolling Motion" ([section page](https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion)).
