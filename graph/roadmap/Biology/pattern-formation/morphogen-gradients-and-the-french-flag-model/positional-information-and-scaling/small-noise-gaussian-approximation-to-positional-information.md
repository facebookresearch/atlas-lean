# Small-noise Gaussian approximation to positional information

The small-noise Gaussian approximation to positional information subtracts from $\log_2 L$ the average, over $[0, L]$, of the differential entropy of a Gaussian error whose standard deviation is the local positional error.

Let $L$ be a real number and let $\bar g, \sigma_g : \mathbb{R} \to \mathbb{R}$ be the mean profile and the noise of a readout. Let $\sigma_x(x) = \sigma_g(x) / |\bar g'(x)|$ be the [linearized positional error](linearized-positional-error.md), which is $0$ where $\bar g'(x) = 0$ or $\bar g$ is not differentiable at $x$, and let $h(\sigma)$ be the [differential entropy, in bits, of a centered Gaussian error](local-gaussian-error-entropy.md) with standard deviation $\sigma$. The **small-noise Gaussian approximation to positional information** is

$$I_{\mathrm{Gauss}} = \log_2 L - \frac{1}{L} \int_{[0, L]} h\bigl(\sigma_x(x)\bigr)\, dx,$$

where $\log_2 t$ means $\log_2 |t|$ for $t \ne 0$ and $\log_2 0 = 0$, $1/0 = 0$, and the integral of a non-integrable function is $0$.

## Remarks

**The source's claims beyond the statement above.** Dubuis, Tkačik, Wieschaus, Gregor and Bialek, section "Decoding the Information Carried by Multiple Genes", after Eq. 12: if position-estimation errors are indeed Gaussian (Eq. 10), substituting into Eq. 4 gives $I = \langle \log_2[L/(\sigma_x\sqrt{2\pi e})] \rangle$, with L the embryo's length and $\langle \cdots \rangle$ averaging over positions. Tkačik and Gregor, Box 6, before Eqn 5: a second case in which the approximation is valid is when every combination g of the morphogens' concentrations met at a true location x is decoded into one peak of the posterior X*, whose width is the positional error, $\sigma_x(x) \ll L$; and after Eqn 5: L is the stretch of x along which the cells being patterned are spread uniformly.

## Related topics

- [Information-theoretic positional information of a morphogen readout](mutual-information-of-positional-information.md)

## Sources

- J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor, and W. Bialek, "Positional information, in bits", *Proceedings of the National Academy of Sciences* 110(41) (2013), 16301–16308, section "Decoding the Information Carried by Multiple Genes", the paragraph after Eq. 12; the elided formula read in the arXiv copy, arXiv:1201.0198. <https://doi.org/10.1073/pnas.1315642110>
- G. Tkačik and T. Gregor, "The many bits of positional information", *Development* 148(2) (2021), dev176065, Box 6 and Eqn 5. <https://doi.org/10.1242/dev.176065>
