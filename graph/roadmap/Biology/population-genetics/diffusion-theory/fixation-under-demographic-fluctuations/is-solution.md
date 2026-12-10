# Is Solution

`X` solves the **martingale problem for the competitive Lotka–Volterra diffusion** with
birth rate `β`, death rate `γ`, system size `M` and inverse competition strengths
`a, b, c, d` (`generator`), with respect to the filtration `ℱ` and the measure `μ`: the
process `X t = (x t, y t)` of rescaled numbers of mutant and resident individuals takes values
in the closed quadrant `[0, ∞) × [0, ∞)`, has continuous paths, is adapted to `ℱ`, and for
every compactly supported `C²` function `f : ℝ × ℝ → ℝ` the process
`f (X t) - f (X 0) - ∫₀ᵗ generator β γ M a b c d f (X s) ds` is an `ℱ`-martingale. This is the
martingale-problem form (Ethier and Kurtz 1986, Chapter 5) of the stochastic differential
equations of Czuppon and Traulsen (2018), Eq. (4), with common birth and death rates.
