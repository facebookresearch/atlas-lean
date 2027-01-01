# Spectral estimation and alternating updates for overcomplete dictionaries

For a dictionary $A\in\mathbb R^{n\times m}$ with $m>n$ unit columns, the cluster for column $i$ consists of the samples whose sparse code has $X_i\ne 0$. The spectral approach of Arora, Ge and Moitra estimates the column from a leading singular direction of the empirical second moment in that cluster. The error criterion allows both column permutations and sign changes.

## Expansion

1. State the spectral error and sample bounds in Appendix C, Definitions 31 and 33 and Theorem 36, distinguishing the population direction from its empirical estimate and checking the conditional support probabilities in Lemma 32.
2. For $Y=AX+\eta$ with independent spherical Gaussian noise of standard deviation $\sigma=o(\sqrt n)$, check the factor $\sigma^2/\varepsilon^2$ in Theorem 4 relative to each noiseless sample count at columnwise tolerance $\varepsilon$ against §3.3 and Appendix C.
3. Check the local geometric convergence result cited for alternating sparse decoding and least-squares dictionary updates against the published SIAM theorem, including its initialization radius, sparsity assumptions and error metric.

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](../mutual-coherence-of-a-unit-norm-frame.md)
- [Overcomplete sparse dictionary and sparse autoencoder model](../sparse-autoencoder-and-dictionary-model.md)
- [Sparse coefficient laws and support moments for dictionary learning](sparse-coefficient-laws-and-support-moments.md)
- [Columnwise accuracy up to signs and permutation](columnwise-dictionary-accuracy.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Learning incoherent dictionaries from noiseless samples](learning-incoherent-dictionaries-from-noiseless-samples.md)
- [Multivariate normal distribution](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Real singular value decomposition](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Proof depends on

- [Gerschgorin's circle theorem](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/gerschgorin-circle-theorem.md)
- [Convergence of the power method](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/convergence-of-the-power-method.md)
- The singular-vector perturbation estimate in Appendix C, Theorem 35, and the empirical second-moment estimate used in the proof of Theorem 36.

## Sources

- S. Arora, R. Ge and A. Moitra, [*New Algorithms for Learning Incoherent and Overcomplete Dictionaries*](https://proceedings.mlr.press/v35/arora14.pdf), COLT 2014, PMLR 35, 779–806, §1.2, Theorem 4 (noise clause), §§3.2–3.3 and Appendix C, Algorithm 4, Definitions 31 and 33 and Theorems 35 and 36 (spectral estimation).
- A. Agarwal, A. Anandkumar, P. Jain and P. Netrapalli, [*Learning Sparsely Used Overcomplete Dictionaries via Alternating Minimization*](https://doi.org/10.1137/140979861), SIAM Journal on Optimization 26(4) (2016), 2775–2799, Theorem 1 (not read; unverified).
