# Background-corrected integrated fluorescence

A bright region of a calibration-bead image includes light and detector offset that would be present without the bead. Subtracting an estimated background per pixel accounts for different sizes of the measurement and background regions.

Fix disjoint pixel sets $R$ (object) and $B$ (background), of sizes $n,m\ge1$, independently of the observed readings. For raw intensities $I_k$ in the same linear detector units, define the integrated estimate by

$$
\widehat F=\sum_{i\in R} I_i - \frac{n}{m}\sum_{j\in B} I_j.
$$

The subtraction removes $n$ copies of the background mean, not one copy of the background total. Adding the same constant to every reading changes neither the estimate nor its units. A negative result is possible and is not clipped to zero.

**What does it estimate?** Suppose the detector is linear and unsaturated and the intensities have finite expectations. Write $\mathbb E I_k=s_k+b_k$, with deterministic signal $s_k\ge0$ and background $b_k$. Assume no bead light enters $B$. For $F=\sum_{i\in R}s_i$, linearity of expectation gives

$$
\mathbb E\widehat F-F=n(\bar b_R-\bar b_B),
$$

where each bar is the arithmetic mean of the background over its indicated set. Thus equal mean backgrounds suffice for an unbiased estimate; independence of the pixel noises is not necessary. If the background set also contains bead light, the right side gains the term $-(n/m)\sum_{j\in B}s_j$. The target is the signal *inside the chosen region*, not the brightness of the entire bead in three dimensions.

## Depends on

None.

## Proof depends on

None beyond linearity of finite sums and expectation.

## Sources

- J. C. Waters, [“Accuracy and precision in quantitative fluorescence microscopy”](https://doi.org/10.1083/jcb.200903097), *Journal of Cell Biology* (2009), “Background fluorescence reduces dynamic range and decreases SNR,” equation for object fluorescence. The section recommends nearby background measurements when background is inhomogeneous. The bias identity above is the finite-sum form of that warning.
