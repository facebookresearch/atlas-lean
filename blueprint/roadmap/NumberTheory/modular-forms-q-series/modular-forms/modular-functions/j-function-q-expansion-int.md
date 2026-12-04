# The integral `q`-expansion of the `j`-function

For `τ` in the upper half-plane let
`q = e^{2πiτ}` (`Function.Periodic.qParam 1 τ`). There are integers `c₀, c₁, …` with
`c₀ = 196884` such that, for every `τ`, the series `∑ cₙ q^{n+1}` converges absolutely and

$$j(\tau) = \frac{1}{q} + 744 + \sum_{n \ge 0} c_n q^{n+1},$$

where `j = E₄³ / Δ` is `WLight.jFunction`. So `cₙ` is the coefficient of `q^{n+1}`; in the
source's indexing `a_{n+1} = cₙ`. That `j` is also `1728 g₂³ / (g₂³ - 27 g₃²)` for the
lattice `ℤ + ℤτ` is not proved here.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, Lecture 19, Corollary 19.6, p. 3: "With q = e^{2πiτ} we have j(τ) = 1/q + 744 + ∑_{n=1}^∞ aₙqⁿ, where the aₙ are integers", proved from Lemma 19.5; the value `196884` of the first coefficient is in J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Theorem 4.22.
