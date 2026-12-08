# Relativistic Doppler shift and aberration of light

The frequency and wave vector of a plane wave transform under a boost like time and position; for light travelling at angle $\theta$ to the boost axis this gives $\omega' = \gamma\omega(1-\beta\cos\theta)$ and $\cos\theta' = (\cos\theta-\beta)/(1-\beta\cos\theta)$, with $\beta = v/c$.

Use the standard boost of [the boost page](time-dilation-length-contraction-and-simultaneity.md), $|v|<c$, $\beta = v/c$. A plane wave with phase $\omega t - \mathbf k\cdot\mathbf r$ in $S$ has phase $\omega' t' - \mathbf k'\cdot\mathbf r'$ in $S'$ with

$$\omega' = \gamma(\omega - vk_x),\qquad k'_x = \gamma\left(k_x - \frac{v\omega}{c^2}\right),\qquad k'_y = k_y,\qquad k'_z = k_z.$$

For light, $\omega = c|\mathbf k|>0$; writing $k_x = |\mathbf k|\cos\theta$, also $\omega' = c|\mathbf k'|$ and

$$\omega' = \gamma\omega(1-\beta\cos\theta),\qquad \cos\theta' = \frac{\cos\theta-\beta}{1-\beta\cos\theta}.$$

Special cases: $\theta=0$ gives $\omega' = \omega\sqrt{(1-\beta)/(1+\beta)}$; $\theta=\pi$ gives $\omega' = \omega\sqrt{(1+\beta)/(1-\beta)}$; light received at right angles in $S'$ ($\cos\theta' = 0$) has $\omega' = \omega/\gamma$.

## Expansion

Substitute the inverse boost $t = \gamma(t'+vx'/c^2)$, $x = \gamma(x'+vt')$ into $\omega t - k_xx$ and compare coefficients of $t'$ and $x'$. Then $|\mathbf k'|^2 - \omega'^2/c^2 = |\mathbf k|^2-\omega^2/c^2 = 0$, so $\omega' = c|\mathbf k'|$, and $\cos\theta' = ck'_x/\omega'$ simplifies to the aberration formula. The factor $1-\beta\cos\theta$ is positive because $|\beta|<1$.

Statement prerequisites:

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

Proof prerequisites:

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 34-6 to 34-8: [Chapter 34](https://www.feynmanlectures.caltech.edu/I_34.html).
- A. Einstein, Zur Elektrodynamik bewegter Körper, *Annalen der Physik* 322 (1905) 891–921, [doi:10.1002/andp.19053221004](https://doi.org/10.1002/andp.19053221004), §7 ("Theory of Doppler's principle and of aberration" in the [English translation of 1923, e-text](https://www.fourmilab.ch/etexts/einstein/specrel/www/)): $\omega' = \omega\beta(1 - lv/c)$ and $l' = (l - v/c)/(1 - lv/c)$ for the direction cosine $l$ along the boost, with Einstein's $\beta$ the factor written $\gamma$ here, and the case $\phi = 0$.
