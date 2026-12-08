# Three-component Gaussian mixture density

For weights $\pi_0,\pi_1,\pi_2$, component
means $\delta_k,\delta_k+l_1,\delta_k+l_2$ and variances $\nu_0,\nu_1,\nu_2$,

$$f(x)=\sum_{r=0}^{2}\pi_r\,\varphi(x;m_r,\nu_r),$$

where $\varphi(x;m,\nu)$ is the normal density with mean $m$ and variance $\nu$ (for $\nu=0$
Mathlib's convention gives the zero function). In the source it is the working model for the
coefficients $\beta_{jk}^*$, $j=1,\dots,d$, of one covariate, which are treated as independent
across taxa.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (13).
