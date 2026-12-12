# Montanaro: quadratic quantum speedup of Monte Carlo estimation

Montanaro showed that the mean of the output of a quantum algorithm whose output has variance at most $\sigma^2$ can be estimated to additive error $\varepsilon$ with about $\sigma/\varepsilon$ uses of the algorithm and its inverse, up to polylogarithmic factors, quadratically fewer than the order $\sigma^2/\varepsilon^2$ samples needed classically.

**Theorem (Montanaro, 2015).** Let $\mathcal{A}$ be a quantum algorithm on $n$ qubits that makes no measurements until its end, starts from $|0^n\rangle$, and ends with a computational-basis measurement of some of its qubits whose outcome $x$ is mapped to a real number $v(x)$; let $v(\mathcal{A})$ be the resulting random variable, with mean $\mu$. A use of $\mathcal{A}$ means one application of $\mathcal{A}$ or of $\mathcal{A}^{-1}$, so that one reflection $2|\psi\rangle\langle\psi| - I$ about $|\psi\rangle = \mathcal{A}|0^n\rangle$ costs two uses. For $x \ge 0$ write $\ell(x) = \log_2(2 + x) \ge 1$ and $\ell\ell(x) = \log_2 \log_2(4 + x) \ge 1$.

1. (Bounded output.) There is an absolute constant $C_1$ such that if $v(\mathcal{A}) \in [0, 1]$ almost surely, then for all $\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$ there is a quantum algorithm with at most $C_1 \varepsilon^{-1} \log_2(2/\delta)$ uses of $\mathcal{A}$ that outputs $\tilde\mu$ with $\Pr[|\tilde\mu - \mu| \le \varepsilon] \ge 1 - \delta$.
2. (Bounded variance, the source's regime.) There is an absolute constant $C_2$ such that if $\operatorname{Var} v(\mathcal{A}) \le \sigma^2$ for a known $\sigma > 0$, then for every $\varepsilon$ with $0 < \varepsilon < 4\sigma$ there is a quantum algorithm with at most $C_2 (\sigma/\varepsilon)\, \ell(\sigma/\varepsilon)^{3/2}\, \ell\ell(\sigma/\varepsilon)$ uses of $\mathcal{A}$ that outputs $\tilde\mu$ with $\Pr[|\tilde\mu - \mu| \le \varepsilon] \ge 2/3$.
3. (Uniform statement.) There is an absolute constant $C_3$ such that for every known $\sigma \ge 0$ with $\operatorname{Var} v(\mathcal{A}) \le \sigma^2$, every $\varepsilon > 0$ and every $\delta \in (0, 1)$ there is a quantum algorithm with at most

$$
C_3 \Bigl(1 + \frac{\sigma}{\varepsilon}\, \ell\Bigl(\frac{\sigma}{\varepsilon}\Bigr)^{3/2} \ell\ell\Bigl(\frac{\sigma}{\varepsilon}\Bigr)\Bigr) \log_2 \frac{2}{\delta}
$$

uses of $\mathcal{A}$ that outputs $\tilde\mu$ with $\Pr[|\tilde\mu - \mu| \le \varepsilon] \ge 1 - \delta$. Outside the regime of part 2, that is when $\sigma = 0$ or $\varepsilon \ge 4\sigma$, one run suffices for each repetition: a single output $v$ of $\mathcal{A}$ satisfies $\Pr[|v - \mu| \ge \varepsilon] \le \sigma^2/\varepsilon^2 \le 1/16$ by Chebyshev's inequality (and $v = \mu$ almost surely when $\sigma = 0$). In every case the confidence is boosted from a constant to $1 - \delta$ by taking the median of $O(\log(2/\delta))$ independent repetitions.

## Expansion

For outputs in $[0, 1]$ (the source's Algorithm 1 and Theorem 3), attach an ancilla and apply the controlled rotation $W|x\rangle|0\rangle = |x\rangle(\sqrt{1 - v(x)}\,|0\rangle + \sqrt{v(x)}\,|1\rangle)$ after $\mathcal{A}$; the probability that the ancilla reads $1$ is exactly $\mu$, so amplitude estimation with $t = O(1/\varepsilon)$ reflections gives error at most $C(\sqrt{\mu}/t + 1/t^2) \le \varepsilon$ with constant probability. For bounded variance (the source's Algorithms 2 and 3, Lemma 4 and Theorem 5), rescale by $\sigma$, subtract one classical sample $\tilde m$ (which is within $3$ of the rescaled mean with probability at least $8/9$ by Chebyshev), split the recentred output into its positive and negative parts, and estimate each with the bounded-$\ell_2$-norm routine of Lemma 4. That routine estimates the contributions of the dyadic ranges $[2^{\ell - 1}, 2^{\ell})$ separately by bounded-output estimation with geometrically allocated precision, using $O((1/\varepsilon')\log^{3/2}(1/\varepsilon') \log\log(1/\varepsilon'))$ reflections at accuracy $\varepsilon' = \varepsilon/(32\sigma)$. The powering lemma (the source's Lemma 1) turns any estimator that is accurate except with probability below $1/2$ into one accurate except with probability $\delta$, by taking a median of $O(\log(1/\delta))$ runs.

Key unstated prerequisites needed before this node is ready for formalization:

- Amplitude estimation with its additive error bound and its endpoint behaviour.
- The powering (median) lemma for boosting confidence.
- Chebyshev's inequality for the classical recentring step and for the small-$\sigma/\varepsilon$ case.
- The dyadic decomposition of a random variable with bounded second moment and the associated tail estimates.

## Depends on

- [Brassard–Høyer–Mosca–Tapp: quantum amplitude estimation](brassard-hoyer-mosca-tapp-amplitude-estimation.md)

## Proof depends on

- [Brassard–Høyer–Mosca–Tapp: quantum amplitude estimation](brassard-hoyer-mosca-tapp-amplitude-estimation.md)
- [Amplitude amplification](../amplitude-amplification.md)

## Sources

- A. Montanaro, “Quantum speedup of Monte Carlo methods”, *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 471(2181) (2015), 20150301, [doi:10.1098/rspa.2015.0301](https://doi.org/10.1098/rspa.2015.0301) (Section 2: Lemma 1 (powering lemma), Algorithm 1 and Theorem 3 for outputs in $[0, 1]$, Algorithm 2 and Lemma 4, Algorithm 3 and Theorem 5 for bounded variance with $\varepsilon < 4\sigma$; numbering of the author version [arXiv:1504.06987](https://arxiv.org/abs/1504.06987)).
