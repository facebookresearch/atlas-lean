# Curvature of inverse demand in third-degree discrimination

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with its
interval $J$, demands $q_k$, profit functions $\pi_k$, elasticities $\varepsilon_k$, Lerner index $L$ and convexities
$\alpha_k$ of direct demand, the *convexity (curvature) of inverse demand* in market $k$ at a price $p \in J$ is

$$\sigma_k(p) = \frac{q_k(p)\,q_k''(p)}{q_k'(p)^2}.$$

It is the measure the source calls the curvature of inverse demand, written as the source writes it in terms of direct
demand.

The two curvatures and the elasticity are related at every price $p \in J$ with $p > 0$ by

$$\sigma_k(p) = \frac{\alpha_k(p)}{\varepsilon_k(p)},$$

since

$$\alpha_k(p)/\varepsilon_k(p) = \bigl(-p\,q_k''/q_k'\bigr)\big/\bigl(-p\,q_k'/q_k\bigr) = q_k q_k''/(q_k')^2,$$

where
$\varepsilon_k(p) > 0$ because $q_k(p) > 0$ and $q_k'(p) < 0$. At such a price
$L(p)\,\alpha_k(p) = -(p - c)\,q_k''(p)/q_k'(p)$, so

$$\pi_k''(p) = 2q_k'(p) + (p - c)\,q_k''(p) = \bigl(2 - L(p)\,\alpha_k(p)\bigr)\,q_k'(p),$$

and strict concavity of $\pi_k$ together with $q_k'(p) < 0$ gives $2 - L(p)\,\alpha_k(p) > 0$. If moreover
$\pi_k'(p) = q_k(p) + (p - c)\,q_k'(p) = 0$, then $L(p) = -q_k(p)/(p\,q_k'(p)) = 1/\varepsilon_k(p)$, the Lerner
condition, so $L(p)\,\alpha_k(p) = \sigma_k(p)$ and $\sigma_k(p) < 2$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)

## Proof depends on

None.

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section I (the curvature of inverse demand
  $\sigma = -qp''/p' = qq''/[q']^2$, the relation $\sigma = \alpha/\eta$ with the elasticity $\eta$, the factorization
  of $\pi''$ giving $2 - L\alpha > 0$ under strict concavity, and the Lerner condition $L^* = 1/\eta^*$ with
  $L^*\alpha^* = \sigma^*$ and $2 - \sigma^* > 0$ at the discriminatory price).
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
