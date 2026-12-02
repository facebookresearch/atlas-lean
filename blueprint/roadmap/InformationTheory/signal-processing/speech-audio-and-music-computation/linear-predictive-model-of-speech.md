# Linear predictive (all-pole source–filter) model of speech

Linear prediction models a short segment of sampled speech as the output of an all-pole filter driven by an excitation. The excitation is quasi-periodic impulses for voiced sounds and noise for unvoiced ones. The filter is estimated by choosing the predictor that best predicts each sample from the preceding $p$ samples.

**Model.** Over a short interval the vocal-tract system is modelled by the all-pole system function

$$H(z) = \frac{G}{1 - \sum_{k=1}^{p} a_k z^{-k}},$$

so the speech samples obey $s[n] = \sum_{k=1}^{p} a_k s[n-k] + G\, e[n]$ for an excitation $e[n]$ and gain $G$. A *linear predictor of order $p$* with coefficients $\alpha_1, \dots, \alpha_p$ outputs $\tilde s[n] = \sum_{k=1}^{p} \alpha_k s[n-k]$. The *prediction error*

$$d[n] = s[n] - \sum_{k=1}^{p} \alpha_k s[n-k]$$

is the output of the FIR *prediction-error filter* $A(z) = 1 - \sum_{k=1}^{p} \alpha_k z^{-k}$. If the signal follows the model exactly and $\alpha_k = a_k$, then $d[n] = G e[n]$ and $H(z) = G / A(z)$.

**Analysis.** For an analysis time $\hat n$, the predictor coefficients are chosen to minimize the short-time mean-squared prediction error

$$E_{\hat n} = \sum_m \Big( s_{\hat n}[m] - \sum_{k=1}^{p} \alpha_k s_{\hat n}[m-k] \Big)^2$$

over a segment $s_{\hat n}$ near $\hat n$. The analysis is repeated about $50$ to $100$ times per second to track the changing vocal tract. In the *autocorrelation method*, the segment is $s_{\hat n}[m] = s[\hat n + m]\, w[m]$ for $-M_1 \le m \le M_2$ and $0$ otherwise, for a tapering window $w$. With the short-time autocorrelation $\varphi_{\hat n}[k] = \sum_m s_{\hat n}[m]\, s_{\hat n}[m+k]$, the minimizing coefficients satisfy the normal equations

$$\sum_{k=1}^{p} \alpha_k\, \varphi_{\hat n}[|i - k|] = \varphi_{\hat n}[i], \qquad i = 1, \dots, p .$$

In the *covariance method* the error is summed over a fixed interval without windowing. The resulting matrix is only positive semidefinite, and $A(z)$ need not have its zeros inside the unit circle.

The all-pole, slowly time-varying source–filter form is a model of speech production. Its adequacy for a given sound, for instance for nasals, whose spectra also have zeros, is an empirical matter, not a theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Chapter 6: Section 6.1 (equations (6.1)–(6.8), the source/system model and Figure 6.1, pp. 73–76), Section 6.2.1 (covariance method and properties (C.1)–(C.4), pp. 77–80), Section 6.2.2 (autocorrelation method, equations (6.17)–(6.21), pp. 80–82).
