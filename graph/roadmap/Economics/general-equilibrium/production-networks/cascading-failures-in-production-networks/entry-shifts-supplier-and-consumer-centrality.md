# Entry shifts supplier and consumer centrality

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), assume Dixit–Stiglitz varieties ($\phi = 0$, so $\tilde M_i = M_i^{1/(\varepsilon_i - 1)}$) and constant markups. Write $S = \tilde M^{\sigma-1}\mu^{-\sigma}$ and $D = \mu^{1-\sigma}\tilde M^{\sigma-1}$ (diagonal), $\Psi^s = (I - S\Omega)^{-1}$ and $\Psi^d = (I - D\Omega)^{-1}D$, assumed to exist. Hold all masses but $M_i$ fixed.

**Theorem.** For all industries $i, k$,

$$\frac{\partial\tilde\beta_k}{\partial\log M_i} = \frac{\sigma - 1}{\varepsilon_i - 1}\,\tilde\beta_i\bigl(\Psi^s_{ik} - \mathbf 1(i = k)\bigr), \qquad \frac{\partial\tilde\alpha_k}{\partial\log M_i} = \frac{\sigma - 1}{\varepsilon_i - 1}\,\tilde\alpha_i\,\frac{\Psi^d_{ki}}{D_{ii}}.$$

**Proof.**

- *Derivatives of $S$ and $D$.* Only the $i$-th diagonal entries of $S$ and $D$ depend on $M_i$, each through the factor $M_i^{(\sigma-1)/(\varepsilon_i - 1)}$. So $\partial S/\partial\log M_i = c\, S_{ii}\, e_ie_i^{\top}$ and $\partial D/\partial\log M_i = c\, D_{ii}\, e_ie_i^{\top}$, with $c = (\sigma-1)/(\varepsilon_i - 1)$.
- *Supplier centrality.* Differentiating $\tilde\beta^{\top}(I - S\Omega) = \beta^{\top}$ gives

    $$\partial\tilde\beta^{\top}(I - S\Omega) = \tilde\beta^{\top}(\partial S)\Omega,$$

    so

    $$\partial\tilde\beta^{\top} = c\,\tilde\beta_i\, S_{ii}\, e_i^{\top}\Omega\Psi^s.$$

    Since $S\Omega\Psi^s = \Psi^s - I$ and $S$ is diagonal, $S_{ii}(\Omega\Psi^s)_{ik} = \Psi^s_{ik} - \mathbf 1(i = k)$.

- *Consumer centrality.* With $a = \alpha\circ z^{\sigma-1}$, $\tilde\alpha = D(a + \Omega\tilde\alpha)$. Differentiating,

    $$(I - D\Omega)\,\partial\tilde\alpha = (\partial D)(a + \Omega\tilde\alpha) = c\, e_i\, D_{ii}(a + \Omega\tilde\alpha)_i = c\,\tilde\alpha_i\, e_i.$$

    So

    $$\partial\tilde\alpha_k = c\,\tilde\alpha_i\,[(I - D\Omega)^{-1}]_{ki} = c\,\tilde\alpha_i\,\Psi^d_{ki}/D_{ii}.$$

    ∎

With constant Dixit–Stiglitz markups $\mu_i = \varepsilon_i/(\varepsilon_i - 1)$,

$$1/D_{ii} = \bigl(\frac{\varepsilon_i}{\varepsilon_i - 1}\bigr)^{\sigma-1} M_i^{-(\sigma-1)/(\varepsilon_i - 1)}.$$

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.4.2 (out-of-equilibrium effects), Lemmas 5.5 and 5.6. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Page 23.
