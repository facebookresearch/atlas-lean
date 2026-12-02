# Autocorrelation-method linear prediction: Levinson–Durbin recursion and minimum phase

Linear-predictive analysis by the autocorrelation method always produces a stable all-pole model. The Levinson–Durbin recursion that solves its Toeplitz normal equations exhibits this through reflection coefficients of modulus less than one.

**Theorem.** Let $s$ be a real sequence of finite support that is not identically zero. Let $\varphi[k] = \sum_m s[m]\, s[m+k]$ be its autocorrelation, and let $p \ge 1$.

1. The Toeplitz matrix $\Phi = (\varphi[|i-k|])_{i,k=1}^{p}$ is symmetric positive definite. The normal equations $\Phi\alpha = (\varphi[1], \dots, \varphi[p])^{\mathsf T}$ therefore have a unique solution, and the minimal prediction error is strictly positive.
2. The *Levinson–Durbin recursion* is: $E^{(0)} = \varphi[0]$, and for $i = 1, \dots, p$,

    $$k_i = \Big(\varphi[i] - \sum_{j=1}^{i-1} \alpha_j^{(i-1)} \varphi[i-j]\Big) \Big/ E^{(i-1)}, \qquad \alpha_i^{(i)} = k_i, \qquad \alpha_j^{(i)} = \alpha_j^{(i-1)} - k_i\, \alpha_{i-j}^{(i-1)} \ (1 \le j < i),$$

    $$E^{(i)} = (1 - k_i^2)\, E^{(i-1)} .$$

    All $E^{(i)} > 0$, so every step is defined. The recursion returns $\alpha_j = \alpha_j^{(p)}$, the solution of the normal equations, and $E^{(i)}$ is the minimal error of the order-$i$ predictor.

3. The reflection (PARCOR) coefficients satisfy $-1 < k_i < 1$ for every $i$. The prediction-error filters obey

    $$A^{(i)}(z) = A^{(i-1)}(z) - k_i\, z^{-i} A^{(i-1)}(z^{-1}),$$

    and every zero of $A^{(p)}(z) = 1 - \sum_{j=1}^{p} \alpha_j z^{-j}$ lies strictly inside the unit circle. Hence the all-pole model $G / A^{(p)}(z)$ is a causal, stable filter.

Positivity in part 1 holds because, for $c \ne 0$, $c^{\mathsf T}\Phi c$ is the energy of the convolution of the nonzero finite sequences $c$ and $s$, which is nonzero. A windowed segment always gives a strictly positive error, because at least one of the first and one of the last $p$ error samples is nonzero. The covariance method gives no such guarantee.

## Depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)

## Proof depends on

- [Linear predictive (all-pole source–filter) model of speech](linear-predictive-model-of-speech.md)
- [Bounded-input bounded-output stability of discrete-time convolution with a summable kernel](../signals-and-linear-time-invariant-systems/bounded-input-bounded-output-stability-of-discrete-time-convolution.md)

## Expansion

Missing substeps: (1) Correctness of the recursion: show by induction that α^(i) solves the order-i normal equations, using the Toeplitz exchange symmetry (reversing a solution vector solves the reversed system), and that E^(i) = φ[0] − Σ_j α_j^(i) φ[j] is the order-i minimal error. (2) E^(i) > 0 follows from positive definiteness (E^(i) is a ratio of consecutive leading principal minors), which gives |k_i| < 1 by (D.5). (3) Zeros inside the unit circle: induct on i with (6.23). On |z| = 1 the function z^{-i} A^{(i−1)}(z^{-1}) / A^{(i−1)}(z) has modulus 1, because the coefficients are real and A^{(i−1)} has no zeros on the circle. Since |k_i| < 1, Rouché's theorem (applied to z^i A^{(i)}(z)) shows that A^{(i)} has all i zeros inside. Rabiner–Schafer state this step with a reference ('it can be shown'). (4) Stability: the impulse response of 1/A decays geometrically, so it is absolutely summable and BIBO stability follows.

## Sources

- L. R. Rabiner and R. W. Schafer, "Introduction to digital speech processing", *Foundations and Trends in Signal Processing* 1(1–2) (2007), 1–194, [doi:10.1561/2000000001](https://doi.org/10.1561/2000000001). Chapter 6: Section 6.2.2 (properties (A.1)–(A.4) of the autocorrelation method: E > 0, symmetric positive-definite Toeplitz matrix, zeros of A(z) strictly inside the unit circle, pp. 81–82); Section 6.3 (Levinson–Durbin algorithm (D.1)–(D.6), recursion (6.23), PARCOR coefficients (6.24) and the bound −1 < kᵢ < 1, pp. 82–85).
