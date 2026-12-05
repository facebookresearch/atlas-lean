# Angular sampling of a telescope detector

The angle sampled by a detector pixel is not the telescope's resolving power. It depends on the focal-plane scale and pixel spacing; diffraction and the point-spread function determine which details the optics can distinguish.

Use an ideal rectilinear projection for a distant source. Along one detector axis the offset $x$ from the optical axis and the sky angle $\theta$ satisfy $x=f\tan\theta$, with effective focal length $f>0$ and $-\pi/2<\theta<\pi/2$. Pixels have pitch $p>0$ in the same units as $f$. The **on-axis angular sampling** is $p/f$ radians per pixel: it is $p$ times the derivative at zero of $\theta(x)=\arctan(x/f)$.

## Finite angular span

An interval of one pitch centered on the axis spans exactly

$$
\theta(p/2)-\theta(-p/2)=2\arctan\!\left(\frac{p}{2f}\right).
$$

Thus $p/f$ is a first-order scale, not an exact finite angle. For $N\ge 1$ adjacent pitches centered on the axis, replace $p$ by $Np$ in the exact formula. Neither expression for a centered interval is generally the angular width of a pixel elsewhere in a distorted field. A calibrated star field can test the adopted projection.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. T. Wallace, *SLALIB: Positional Astronomy Library*, Starlink User Note 67 (2000), [“Focal-Plane Astrometry”](https://irtfweb.ifa.hawaii.edu/~tcs3/tcs3/Misc/slalib_html/node226.html), tangent-plane projection, scale by focal length, and its distortion limits.
- S. Spangler, *General Astronomy*, [Lecture 18](https://homepage.physics.uiowa.edu/~spangler/2961_12/Lec18_notes.pdf), image scale and angular size, equations (10)–(11).
- Swarthmore College, *Astronomy 121*, Spring 2014, [week 8, “Telescopes and imaging”](https://hven.swarthmore.edu/astro121/astro121_week8.pdf), problem 1(a–c), distinguishing plate scale, pixel sampling and field of view.
