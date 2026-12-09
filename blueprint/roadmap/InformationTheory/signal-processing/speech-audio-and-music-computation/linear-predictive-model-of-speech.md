# Linear predictive (all-pole source–filter) model of speech

Linear prediction models a short segment of sampled speech as the output of an all-pole filter driven by an excitation. The excitation is quasi-periodic impulses for voiced sounds and random noise for unvoiced ones. The filter is estimated by choosing the predictor that best predicts each sample from the preceding $p$ samples.

**Model.** Over a short interval the vocal-tract system is modelled by the all-pole system function

$$H(z) = \frac{G}{1 - \sum_{k=1}^{p} a_k z^{-k}},$$

so the speech samples obey $s[n] = \sum_{k=1}^{p} a_k s[n-k] + G\, e[n]$ for an excitation $e[n]$ and gain $G$. A *linear predictor of order $p$* with coefficients $\alpha_1, \dots, \alpha_p$ outputs $\tilde s[n] = \sum_{k=1}^{p} \alpha_k s[n-k]$. The *prediction error*

$$d[n] = s[n] - \sum_{k=1}^{p} \alpha_k s[n-k]$$

is the output of the FIR *prediction-error filter* $A(z) = 1 - \sum_{k=1}^{p} \alpha_k z^{-k}$. If the signal follows the model exactly and $\alpha_k = a_k$, then $d[n] = G e[n]$ and $H(z) = G / A(z)$.

**Analysis.** For an analysis time $\hat n$, the predictor coefficients are chosen to minimize the short-time squared prediction error

$$E_{\hat n} = \sum_m \Big( s_{\hat n}[m] - \sum_{k=1}^{p} \alpha_k s_{\hat n}[m-k] \Big)^2$$

over a segment $s_{\hat n}$ of the signal selected near $\hat n$. The analysis is repeated on short frames to track the phonetic variation of speech; Delgutte describes typical frame durations of $10$ to $40$ milliseconds. In the *autocorrelation method*, the segment is $s_{\hat n}[m] = s[\hat n + m]\, w[m]$ for $-M_1 \le m \le M_2$ and $0$ otherwise, for a window $w$ that tapers the edges of the segment, and the sum runs over all $m$. With the short-time autocorrelation $\varphi_{\hat n}[k] = \sum_m s_{\hat n}[m]\, s_{\hat n}[m+k]$, the minimizing coefficients satisfy the normal equations

$$\sum_{k=1}^{p} \alpha_k\, \varphi_{\hat n}[|i - k|] = \varphi_{\hat n}[i], \qquad i = 1, \dots, p .$$

In the *covariance method* the squared error is summed over the fixed range $-M_1 \le m \le M_2$ without windowing. Write $x[m]=s[\hat n+m]$ for the unwindowed samples, including the $p$ samples before that range. The correlation matrix $\varphi_{\hat n}[i,k]=\sum_{m=-M_1}^{M_2} x[m-i] x[m-k]$ is a Gram matrix, hence positive semidefinite. The minimal error can be zero without a stable model: for order one, samples $x[m]=2^m$ on the finite range and its one-sample history give zero residual at $\alpha_1=2$, while $1/A(z)$ has a pole at $2$.

The all-pole form is a modelling choice. In detailed models of speech production the system function is sometimes given zeros as well, to model nasal and fricative sounds; many applications keep only poles because this simplifies estimating the parameters from the speech signal.

## Depends on

- [The z-transform: region of convergence, shifts and convolution](../../../Analysis/harmonic-analysis/integral-transforms/z-transform-region-of-convergence-shift-and-convolution.md)

## Proof depends on

None.

## Sources

- B. Delgutte, [“Linear Prediction,” Chapter 8 of *Biomedical Signal and Image Processing*](https://ocw.mit.edu/courses/hst-582j-biomedical-signal-and-image-processing-spring-2007/2196bd20e45d3935fd34e6442f1217bd_ch8_lpc.pdf), MIT OpenCourseWare, Spring 2007. §§8.1.1–8.1.2, equations (8.1a–b), (8.3)–(8.6): voiced and unvoiced excitation, the all-pole model and its inverse prediction-error filter; §§8.2.1–8.2.2, equations (8.9), (8.17)–(8.20): finite frames, tapering and the normal equations.
- P. De Leon, EE589 *Digital Speech Processing*, [Lecture 7](https://phillip-deleon.com/Teaching/DigitalSpeechProcessing/Lecture_Notes/Lecture7.pdf), §2, p. 1 (nasal and fricative antiresonances), §3, eqs. (10) and (15), p. 3 (all-pole system function $H(z)$ and its difference equation), and §4, pp. 5–6 (zero extension and Toeplitz equations).
- J. O. Smith III, *Spectral Audio Signal Processing*, W3K Publishing, 2011, [“Computation of Linear Prediction Coefficients”](https://ccrma.stanford.edu/~jos/sasp/Computation_Linear_Prediction_Coefficients.html), equations (10.11)–(10.12) and the final paragraph: autocorrelation versus unwindowed covariance. Smith uses the opposite sign for the coefficients of the predictor polynomial.
- The positive semidefiniteness of the covariance-method matrix (it is a Gram matrix) and the order-one example $x[m]=2^m$, $\alpha_1=2$ (zero residual, pole of $1/A(z)$ at $2$) are derived here; the cited sources do not state them.
- Further reading, not checked for this page: L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Section 2.2 (equation (2.1) and the remark on zeros for nasal and fricative sounds, pp. 22–23); Chapter 6: Section 6.1 (equations (6.1)–(6.8) and Figure 6.1, pp. 73–76), Section 6.2 (equations (6.9)–(6.13), pp. 76–77), Section 6.2.1 (covariance method, equations (6.14)–(6.16) and properties (C.1)–(C.4), pp. 78–80), Section 6.2.2 (autocorrelation method, equations (6.17)–(6.21), pp. 80–81).
