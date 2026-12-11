# Regularizers inducing a Gaussian-process prior

For a finite alphabet `A`, a length `ℓ`, a
matrix `Λ` on subsequence features and a kernel `K` on sequences, for every number `t` of
measurements, all training sequences `X : Fin t → (Fin ℓ → A)`, measurements `y : Fin t → ℝ` and
$\sigma^2 > 0$, the landscape $\Phi w$ of the penalized estimate
$w = (\Phi_X^{\mathsf T} \Phi_X + \sigma^2 \Lambda)^{-1} \Phi_X^{\mathsf T} y$ is the posterior mean
$K_{*X} (K_{XX} + \sigma^2 I)^{-1} y$.

## Sources

- introduced here, for Definition 5 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.3, which is stated there for a set of training sequences, with the maximum a posteriori estimate.
