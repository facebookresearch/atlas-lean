# Local Hebbian synaptic weight learning from predictive-coding free energy

When top-down generative predictions factor through a synaptic weight matrix and a feature nonlinearity, gradient descent on the predictive-coding free energy yields a purely local Hebbian outer product of error and representation activities.

**Theorem.** In a hierarchical Gaussian generative model where layer $\ell \in \{1, \dots, L\}$ generates top-down predictions of the form

$$
g_\ell(\mu_\ell; W_\ell) = W_\ell\, f_\ell(\mu_\ell),
$$

with weight matrix $W_\ell \in \mathbb{R}^{d_{\ell-1} \times d_\ell}$ and activity vector $f_\ell(\mu_\ell) \in \mathbb{R}^{d_\ell}$, hold inferred modes $\mu^*$ fixed. Then the exact negative gradient of the free-energy objective $\mathcal{E}(\mu^*, W; y)$ with respect to $W_\ell$ is

$$
-\nabla_{W_\ell}\mathcal{E}(\mu^*, W; y) = \varepsilon_{\ell-1}\, f_\ell(\mu_\ell^*)^\top,
$$

where $\varepsilon_{\ell-1} = \Pi_{\ell-1} e_{\ell-1}$ with $e_{\ell-1} = \mu_{\ell-1}^* - W_\ell f_\ell(\mu_\ell^*)$. Each entrywise update $\Delta(W_\ell)_{ij}$ equals the product of $\eta$, $(\varepsilon_{\ell-1})_i$, and $f_\ell(\mu_\ell^*)_j$, so it depends solely on the presynaptic upper-layer activity and the postsynaptic lower-layer precision-weighted prediction error.

**Derivation.** Only the $(\ell - 1)$-th quadratic term $\frac{1}{2} e_{\ell-1}^\top \Pi_{\ell-1} e_{\ell-1}$ depends on $W_\ell$. Differentiating with respect to $W_\ell$ using symmetry of $\Pi_{\ell-1}$ gives $-\Pi_{\ell-1} e_{\ell-1} f_\ell(\mu_\ell^*)^\top$, which equals $-\varepsilon_{\ell-1} f_\ell(\mu_\ell^*)^\top$.

## Depends on

- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)

## Proof depends on

- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects," *Nature Neuroscience* 2(1) (1999), 79–87, Eq. (9). <https://doi.org/10.1038/4580>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211, §2.4, §4.1 Eqs. (47)–(50), & §4.2 Eq. (56). <https://doi.org/10.1016/j.jmp.2015.11.003>
- J. C. R. Whittington and R. Bogacz, "An approximation of the error backpropagation algorithm in a predictive coding network with local Hebbian synaptic plasticity," *Neural Computation* 29(5) (2017), 1229–1262. <https://doi.org/10.1162/NECO_a_00949>
