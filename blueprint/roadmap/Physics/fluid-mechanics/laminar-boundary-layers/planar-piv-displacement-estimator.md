# Planar particle-image velocimetry from two frames

Two images of tracers in a water channel can give an estimate of the velocity in an illuminated plane. The measured quantity is an image displacement; calibration and exposure timing turn it into a physical velocity estimate.

Let $\Delta t>0$ be the time between frames. In a small interrogation window let $d\in\mathbb R^2$ be the estimated displacement of the tracer pattern in pixels, expressed in axes aligned with the object plane. Suppose the local calibration has one constant scale $s>0$ in units of physical length per pixel. The planar estimate is

$$
\widehat u=\frac{s\,d}{\Delta t}.
$$

## Interpretation

For example, with a scale of $0.1$ millimeters per pixel, a three-pixel displacement in ten milliseconds gives an estimated mean velocity of magnitude $0.03$ meters per second in the displacement direction. The speed averaged along a curved path can be larger. A projective or spatially varying calibration cannot in general be reduced to this one scalar.

Even an exact displacement of a single tracer gives the tracer's velocity *averaged along its path* during the interval, not the instantaneous velocity at a fixed point. A real window estimates pattern displacement, commonly by cross-correlation. Nonuniform displacement across the window, tracers leaving the plane, and tracer slip can all prevent this estimate from representing a local fluid velocity. Uncertainty in image scale, displacement and timing must be distinguished from this model discrepancy.

## Depends on

None.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate each component of the tracer velocity to recover displacement.

## Sources

- NPTEL, [Module 7, Lecture 4, “Particle Image Velocimetry (PIV)”](https://archive.nptel.ac.in/content/storage2/courses/101103004/module7/lec4/6.html), two recorded positions in a plane over a measured interval.
- J. Westerweel, [“Fundamentals of digital particle image velocimetry”](https://doi.org/10.1088/0957-0233/8/12/002), *Measurement Science and Technology* **8** (1997), 1379–1392, on displacement estimation by spatial correlation.
