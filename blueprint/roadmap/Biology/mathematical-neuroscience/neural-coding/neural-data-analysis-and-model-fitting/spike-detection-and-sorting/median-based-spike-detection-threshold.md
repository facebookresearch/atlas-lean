# Median-based spike-detection threshold

This page is about the detection step of spike sorting. It covers where to put the amplitude threshold that detects spikes in a filtered extracellular recording, and how the noise level behind that threshold is estimated from the median of the rectified signal.

**Setting.** Let $x$ be the band-pass filtered (300–3000 Hz) extracellular signal, and $|x|$ its absolute value. $\mathrm{median}\{\cdot\}$ is the sample median over all recorded samples of the signal. $\mathrm{Thr}$ is the detection threshold and $\sigma_n$ is the estimate of the noise standard deviation defined below.

**Definition.** Spikes are detected where the signal (of the chosen polarity, or $|x|$ for both polarities) crosses
$$\mathrm{Thr} = 5\,\sigma_n, \qquad \sigma_n = \mathrm{median}\Big\{\frac{|x|}{0.6745}\Big\}.$$

## Expansion

Let $\Phi$ be the standard normal distribution function and $\bar\Phi = 1 - \Phi$. For $X \sim \mathcal N(0, \sigma^2)$, the centred Gaussian law with standard deviation $\sigma$, $\Pr(|X| \le c\sigma) = 2\Phi(c) - 1 = \tfrac12$ gives $c = \Phi^{-1}(0.75) \approx 0.6745$. So the population median of $|X|$ is $\Phi^{-1}(3/4)\,\sigma$, and the constant $0.6745$ in $\sigma_n$ is $\Phi^{-1}(3/4)$ rounded to four decimals: the calibration is approximate. For independent, uncontaminated samples from $\mathcal N(0, \sigma^2)$, the sample median of $|x|$ converges to $\Phi^{-1}(3/4)\,\sigma$, so $\sigma_n$ converges to $\frac{\Phi^{-1}(3/4)}{0.6745}\,\sigma \approx \sigma$. The estimator $\mathrm{median}\{|x|\} / \Phi^{-1}(3/4)$, with the exact constant, is consistent for $\sigma$.

For the effect of the spikes, let a fraction $\eta$ of the samples be spikes, with $0 \le \eta < \tfrac12$. Then $|x|$ follows the mixture $(1 - \eta)F + \eta G$, where $F$ is the continuous law of $|x|$ under the noise and $G$ is the law of the spike amplitudes. If $G$ puts all its mass above $q = F^{-1}\big(\tfrac{1}{2(1-\eta)}\big)$, the population median of $|x|$ equals $q$, the noise quantile of level $\tfrac{1}{2(1-\eta)}$. This level tends to $\tfrac12$ as $\eta \to 0$, which is the robustness of the median (breakdown point $\tfrac12$). For $\eta \ge \tfrac12$ no such bound holds, and the median can lie among the spike samples. Under independent sampling, the sample median converges to this population median. The standard deviation of the mixture, in contrast, grows with the spike amplitude and with $\eta$ (the firing rate), so a threshold based on it would rise exactly when there are many spikes. For Gaussian noise, the threshold $5\sigma_n$ on $|x|$ puts the false-crossing probability per sample at about $2\bar\Phi(5) \approx 6 \times 10^{-7}$.

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, Eq. (1), <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
