# Leland-Pyle signaling by entrepreneurial retention

A risk-averse entrepreneur can credibly signal project quality by retaining equity; in the separating equilibrium the market value of the firm is an explicit increasing function of the retained share.

**Setting.** An entrepreneur with constant absolute risk aversion $b>0$ owns a project paying $\mu+\tilde{x}$ with $\tilde{x}\sim N(0,\sigma^2)$, $\sigma>0$; she knows $\mu\in[\underline{\mu},\bar{\mu}]$, investors do not. She retains a fraction $\alpha\in[0,1)$ and sells the rest at the market valuation $V(\alpha)$; the riskless rate is zero. Her certainty equivalent is

$$
\alpha\mu-\tfrac{1}{2}b\,\alpha^2\sigma^2+(1-\alpha)V(\alpha).
$$

**Theorem (Leland and Pyle 1977).** There is a separating equilibrium in which the lowest type retains nothing, each type $\mu$ chooses a retained share $\alpha(\mu)$ strictly increasing in $\mu$, and investors value the firm at

$$
V(\alpha)=\underline{\mu}-b\sigma^2\big[\alpha+\log(1-\alpha)\big],\qquad \alpha\in[0,\alpha(\bar\mu)],
$$

$V$ is strictly increasing in $\alpha$, with $V'(\alpha)=b\sigma^2\alpha/(1-\alpha)$, so the retained share fully reveals project quality.

## Expansion

- Write the first-order condition for $\alpha$ and impose consistency $V(\alpha(\mu))=\mu$ to get $(1-\alpha)V'(\alpha)=b\sigma^2\alpha$.
- Integrate with the boundary condition $V(0)=\underline{\mu}$ for the lowest type, who retains the full-information choice $\alpha=0$.
- Verify global incentive compatibility from the single-crossing property, since the marginal value of $\mu$ in the certainty equivalent is $\alpha$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [H. E. Leland, D. H. Pyle, Informational Asymmetries, Financial Structure, and Financial Intermediation, Journal of Finance 32 (1977) 371–387](https://doi.org/10.2307/2326770)
