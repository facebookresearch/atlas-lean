# Linear predictive (all-pole source–filter) model of speech

Linear prediction models a short segment of sampled speech as the output of an all-pole filter driven by an excitation. The excitation is quasi-periodic impulses for voiced sounds and random noise for unvoiced ones. The filter is estimated by choosing the predictor that best predicts each sample from the preceding $p$ samples.

**Model.** Over a short interval the vocal-tract system is modelled by the all-pole system function

$$H(z) = \frac{G}{1 - \sum_{k=1}^{p} a_k z^{-k}},$$

so the speech samples obey $s[n] = \sum_{k=1}^{p} a_k s[n-k] + G\, e[n]$ for an excitation $e[n]$ and gain $G$. A *linear predictor of order $p$* with coefficients $\alpha_1, \dots, \alpha_p$ outputs $\tilde s[n] = \sum_{k=1}^{p} \alpha_k s[n-k]$. The *prediction error*

$$d[n] = s[n] - \sum_{k=1}^{p} \alpha_k s[n-k]$$

is the output of the FIR *prediction-error filter* $A(z) = 1 - \sum_{k=1}^{p} \alpha_k z^{-k}$. If the signal follows the model exactly and $\alpha_k = a_k$, then $d[n] = G e[n]$ and $H(z) = G / A(z)$.

**Analysis.** For an analysis time $\hat n$, the predictor coefficients are chosen to minimize the short-time squared prediction error

$$E_{\hat n} = \sum_m \Big( s_{\hat n}[m] - \sum_{k=1}^{p} \alpha_k s_{\hat n}[m-k] \Big)^2$$

over a segment $s_{\hat n}$ of the signal selected near $\hat n$. The analysis is repeated about $50$ to $100$ times per second to track the phonetic variation of speech. In the *autocorrelation method*, the segment is $s_{\hat n}[m] = s[\hat n + m]\, w[m]$ for $-M_1 \le m \le M_2$ and $0$ otherwise, for a window $w$ that tapers the edges of the segment, and the sum runs over all $m$. With the short-time autocorrelation $\varphi_{\hat n}[k] = \sum_m s_{\hat n}[m]\, s_{\hat n}[m+k]$, the minimizing coefficients satisfy the normal equations

$$\sum_{k=1}^{p} \alpha_k\, \varphi_{\hat n}[|i - k|] = \varphi_{\hat n}[i], \qquad i = 1, \dots, p .$$

In the *covariance method* the squared error is summed over the fixed range $-M_1 \le m \le M_2$ without windowing, using the samples $s[\hat n + m]$ for $-M_1 - p \le m \le M_2$. Its matrix of correlations $\varphi_{\hat n}[i, k] = \sum_{m=-M_1}^{M_2} s_{\hat n}[m-i]\, s_{\hat n}[m-k]$ is only symmetric positive semidefinite, the minimal error can be zero, and $A(z)$ need not have its zeros inside the unit circle.

The all-pole form is a modelling choice. In detailed models of speech production the system function is sometimes given zeros as well, to model nasal and fricative sounds; many applications keep only poles because this simplifies estimating the parameters from the speech signal.

## Depends on

- [The z-transform: region of convergence, shifts and convolution](../../../Analysis/harmonic-analysis/integral-transforms/z-transform-region-of-convergence-shift-and-convolution.md)

## Proof depends on

None.

## Sources

- L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Section 2.2 (equation (2.1) and the remark on zeros for nasal and fricative sounds, pp. 22–23); Chapter 6: Section 6.1 (equations (6.1)–(6.8) and Figure 6.1, pp. 73–76), Section 6.2 (equations (6.9)–(6.13), pp. 76–77), Section 6.2.1 (covariance method, equations (6.14)–(6.16) and properties (C.1)–(C.4), pp. 78–80), Section 6.2.2 (autocorrelation method, equations (6.17)–(6.21), pp. 80–81). A readable copy with the journal's pagination is posted on a course page of RWTH Aachen University: [PDF](https://www-i6.informatik.rwth-aachen.de/web/Teaching/Lectures/WS09_10/asr/literature/Introduction_to_Digital_Speech_Processing_Lawrence_R_Rabiner_and_Ronald_W_Schafer/Introduction_to_Digital_Speech_Processing_Lawrence_R_Rabiner_and_Ronald_W_Schafer.pdf).
