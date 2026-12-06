# Bourgain's Fourier tail bound for low-influence Boolean functions

Every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ with $\operatorname{Var}(f) \ge v > 0$ and all degree-$\le k$ influences at most $k^{-O(k)}$ has Fourier tail weight $\mathbf{W}^{\ge k}[f] = \Omega_v(k^{-1/2} (\log k)^{-3/2})$ (improved to $\Omega_v(k^{-1/2})$ via invariance).

## Statement

For every variance lower bound $v \in (0, 1]$, there exist constants $C, c > 0$ depending only on $v$ such that for every integer $k \ge 2$ and every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ satisfying $\operatorname{Var}(f) \ge v$:

1. (Bourgain; refined by Kindler–O'Donnell) If every coordinate's degree-$\le k$ influence $\mathrm{Inf}_i^{\le k}[f] = \sum_{i \in S, |S| \le k} \hat{f}(S)^2$ satisfies $\mathrm{Inf}_i^{\le k}[f] \le k^{-C k}$ for all $i \in [n]$, then

$$
\mathbf{W}^{\ge k}[f] = \sum_{|S| \ge k} \widehat{f}(S)^2 \ge \frac{c}{\sqrt{k} (\log k)^{3/2}}
$$

(Bourgain's original bound gave $k^{-1/2 - o(1)}$).

2. (Kindler–O'Donnell via Gaussian invariance) Assuming only $\mathrm{Inf}_i^{\le k}[f] \le 2^{-C k}$ for all $i \in [n]$, the tail bound improves to the optimal $\mathbf{W}^{\ge k}[f] \ge c / \sqrt{k}$.

## Expansion

Decompose the Bourgain / Kindler–O'Donnell proof into four lemmas:

1. *Low-degree influence regularity*: express the hypothesis $\mathrm{Inf}_i^{\le k}[f] \le k^{-C k}$ as small coordinatewise variance contribution in the degree-$\le k$ truncation $f^{\le k}$.
2. *Elementary noise-sensitivity lower bound* (Kindler–O'Donnell Theorem 1.4): prove that any Boolean function with $\sum_i \widehat{f}(i)^2 = \Omega(1)$ and small individual level-$1$ weights has noise sensitivity $\mathrm{NS}_\delta(f) = \Omega(\sqrt{\delta} / \sqrt{\ln(1/\delta)})$.
3. *From noise sensitivity to Fourier tails*: translate the noise-sensitivity lower bound at $\delta = 1/k$ into $\mathbf{W}^{\ge k}[f] = \Omega(k^{-1/2} (\log k)^{-3/2})$.
4. *Gaussian rotation sensitivity and invariance* (Kindler–O'Donnell Theorem 1.3): combine Gaussian Hermite tail bounds with the Mossel–O'Donnell–Oleszkiewicz invariance principle to sharpen the Boolean tail bound to the optimal $\Omega(k^{-1/2})$.

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [Majority Is Stablest](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md)
- [Talagrand's variance inequality on the Boolean cube](talagrand-variance-inequality-boolean-cube.md)

## Background

- [Friedgut's Junta Theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/friedgut-junta-theorem.md): Friedgut's junta theorem characterizes functions with bounded total influence.
- [KKL inequality with constant $2$ at $p = 1/2$](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/a-damped-kkl-inequality-under-p-biased-measures/fpe-kkl-gain-at-half.md): KKL guarantees a high-influence variable for balanced Boolean functions.

## Sources

- J. Bourgain, "On the distribution of the Fourier spectrum of Boolean functions", *Israel Journal of Mathematics* 131(1):269–276, 2002, [https://doi.org/10.1007/BF02785861](https://doi.org/10.1007/BF02785861).
- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC)*, pp. 137–147, 2012, Section 1, Theorems 1.3–1.4, [https://doi.org/10.1109/CCC.2012.35](https://doi.org/10.1109/CCC.2012.35).
