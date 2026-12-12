# Synchronous Hegselmann–Krause bounded-confidence opinion dynamics

For `n ≥ 1`
agents with opinions in `ℝ^d` (`d ≥ 1`) and confidence radius `ε > 0`, the opinion
trajectory starting from `x₀`: `x 0 = x₀`, and each agent's next opinion is the uniform
average of the current opinions within Euclidean distance `ε` of its own — stated
coordinate-wise as one DeGroot step (`degrootOpinion · · 1`) with the state-dependent
weight matrix `confidenceWeights ε (x t)`.

## Sources

- R. Hegselmann and U. Krause, "Opinion dynamics and bounded confidence: models, analysis and simulation", Journal of Artificial Societies and Social Simulation 5 (2002), no. 3, paper 2, https://www.jasss.org/5/3/2.html; V. D. Blondel, J. M. Hendrickx and J. N. Tsitsiklis, "On Krause's multi-agent consensus model with state-dependent connectivity", IEEE Transactions on Automatic Control 54 (2009), no. 11, 2586–2597, Section II, https://doi.org/10.1109/TAC.2009.2024564.
