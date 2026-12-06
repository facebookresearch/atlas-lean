# Paraxial refraction at a spherical surface

In the paraxial limit, a spherical refracting surface of radius $R$ between media of indices $n_1$ and $n_2$ images an axial object at distance $s$ to an image at distance $s'$ with $n_1/s + n_2/s' = (n_2-n_1)/R$.

Light travels toward $+x$ along the axis; the surface has vertex at the origin and centre of curvature at $x = R$, $R\ne0$ ($R>0$: centre on the outgoing side). Indices $n_1,n_2>0$, $n_1\ne n_2$. An axial point object at $x = -s$, $s>0$, sends a ray meeting the surface at height $h$, which refracts by $n_1\sin\theta_1 = n_2\sin\theta_2$ (angles to the normal) and crosses the axis at $x = s'(h)$. If $P := (n_2-n_1)/R - n_1/s\ne0$, then $s'(h)\to s'_0 := n_2/P$ as $h\to0$, that is

$$\frac{n_1}{s} + \frac{n_2}{s'_0} = \frac{n_2-n_1}{R};$$

if $P = 0$ the refracted rays become parallel to the axis as $h\to0$. A negative $s'_0$ means a virtual image on the incoming side. The paraxial transverse magnification is $-n_1s'_0/(n_2s)$, and the focal lengths are $f' = n_2R/(n_2-n_1)$ (object at infinity) and $f = n_1R/(n_2-n_1)$.

## Depends on

None.

## Proof depends on

- [Snell's law from stationary travel time](../../../EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Expansion

Snell's law is the stationarity of travel time with speeds $c/n_i$, the principle of least time. At height $h$ the normal makes angle $\varphi$ with $\sin\varphi = h/R$; to first order in $h$ the incidence angle is $h/s + h/R$ and the refraction angle $h/R - h/s'$, so $n_1(1/s+1/R) = n_2(1/R-1/s')$ up to $O(h^2)$, which is the stated relation in the limit.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 26-2 and 26-3: [Chapter 26](https://www.feynmanlectures.caltech.edu/I_26.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 27-2: [Chapter 27](https://www.feynmanlectures.caltech.edu/I_27.html).
- University of Alberta, PHYS 130 lecture notes (Fall 2010), Lecture 29, "Reflection and Refraction from Spherical Surfaces", section "Images by refraction on spherical surfaces" ($n_a/s + n_b/s' = (n_b-n_a)/R$ and lateral magnification $m = -(s'/s)(n_a/n_b)$): [Lecture 29](https://sites.ualberta.ca/~pogosyan/teaching/PHYS_130/FALL_2010/lectures/lect29/lecture29.html).
