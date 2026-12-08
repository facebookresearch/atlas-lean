# Planar particle-image velocimetry from two frames

Two images of tracers in a water channel can give an estimate of the velocity in an illuminated plane. The measured quantity is an image displacement; calibration and exposure timing turn it into a physical velocity estimate.

Let $\Delta t>0$ be the time between frames. In a small interrogation window let $d\in\mathbb R^2$ be the estimated displacement of the tracer pattern in pixels, expressed in axes aligned with the object plane. Suppose the local calibration has one constant scale $s>0$ in units of physical length per pixel. The planar estimate is

$$
\widehat u=\frac{s\,d}{\Delta t}.
$$

## Sources

- NPTEL, [Module 7, Lecture 4, “Particle Image Velocimetry (PIV)”](https://archive.nptel.ac.in/content/storage2/courses/101103004/module7/lec4/6.html), two recorded positions in a plane over a measured interval.
- J. Westerweel, [“Fundamentals of digital particle image velocimetry”](https://doi.org/10.1088/0957-0233/8/12/002), *Measurement Science and Technology* **8** (1997), 1379–1392, on displacement estimation by spatial correlation.
