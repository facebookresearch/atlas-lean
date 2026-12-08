# Parameter vector of the multi-clone model

`θ = (r, K, dᴵ, dᵀ, A, Aᴵ, f, N₀)`: the
logistic growth rates `rᵢ` (`r`), the common carrying capacity `K`, the drug sensitivities `dᴵᵢ`
(`dI`), the turnover rates `dᵀᵢ` (`dT`), the spontaneous and drug-induced switching matrices `A`
and `Aᴵ` (`AI`), whose entry `(i, j)` is the rate of switching from clone `j` to clone `i`, the
initial clone fractions `fᵢ` (`f`) and the initial tumour size `N₀`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (1.3) and Section 2.1.
