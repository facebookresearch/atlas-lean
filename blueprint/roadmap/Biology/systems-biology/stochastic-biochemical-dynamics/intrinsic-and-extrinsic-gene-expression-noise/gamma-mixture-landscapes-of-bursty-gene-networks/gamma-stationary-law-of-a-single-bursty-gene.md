# Gamma stationary law of a single bursty gene

This page is about a single gene in the bursty protein model with a burst rate that does not depend on the protein level. It asks which distribution of the protein level is stationary for this one-dimensional process.

**Setting.** One protein level $P \in \mathbb{R}_+$ decays as $P' = -d_1 P$ between bursts, with degradation rate $d_1 > 0$. At constant rate $k > 0$ it jumps by an independent exponential burst size with rate $c > 0$ (mean $1/c$). A stationary density $u$ solves the stationary master equation

$$0 = \frac{d}{dx}\big(d_1 x\, u(x)\big) + \int_0^{x} k\, u(x - h)\, c e^{-c h}\, dh - k\, u(x).$$

$\mathrm{Gamma}(a, c)$ is the law with density proportional to $x^{a-1}e^{-cx}$ on $x > 0$, that is, shape $a$ and rate $c$. The deterministic equilibrium is the equilibrium $k/(c\, d_1)$ of $P' = k/c - d_1 P$.

**Proposition.** For one gene with constant burst rate $k$, the unique stationary distribution is $\mathrm{Gamma}(k/d_1, c)$ (shape $k/d_1$, rate $c$), with mean $k/(c\, d_1)$, matching the deterministic equilibrium.

## Expansion

For one gene with constant $k$, substitute $u(x) \propto x^{a-1}e^{-cx}$ with $a = k/d_1$ into the stationary equation. The inflow integral equals $(k c x/a)\,u(x)$, the transport term equals $d_1(a - cx)\,u(x)$ and the outflow is $-k\,u(x)$. These sum to zero when $a = k/d_1$. Uniqueness follows from the one-dimensional structure.

## Sources

- E. Ventre, "Reverse engineering of a mechanistic model of gene expression using metastability and temporal dynamics", *In Silico Biology* 14(3–4) (2021) 89–113. Section 3.1. <https://doi.org/10.3233/isb-210226>. PMCID: PMC8842760.
