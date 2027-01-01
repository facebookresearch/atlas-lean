# Costinot-Donaldson-Komunjer relative exports and fundamental productivity

In a multi-industry Ricardian model with Fréchet variety productivities around country-industry fundamentals, the double difference of log exports across two exporters and two industries equals the trade elasticity times the double difference of log fundamental productivities.

**Setting.** Countries $i=1,\dots,I$ and industries $k=1,\dots,K$; each industry has a continuum of varieties. Labor is the only factor, with wage $w_i>0$ common to all industries in country $i$. Productivity of country $i$ for a variety of industry $k$ is drawn independently from the Fréchet distribution

$$
F_i^k(z)=\exp\big(-(z/z_i^k)^{-\theta}\big),\qquad z>0,
$$

with fundamental productivity $z_i^k>0$ and common shape $\theta>1$. Trade costs from $i$ to $j$ in industry $k$ are iceberg and separable, $d_{ij}^k=d_{ij}\,d_j^k\ge 1$. Markets are perfectly competitive, each importer $j$ spends $E_j^k>0$ on industry $k$, and spending on each variety depends only on its price (for example CES with elasticity below $1+\theta$). Let $x_{ij}^k>0$ be expected exports from $i$ to $j$ in industry $k$, for one price-only spending rule in each importer and industry with finite positive mean, or realized exports when the cross-section of varieties has the stated joint law, as in the [Eaton-Kortum model](eaton-kortum-source-independent-prices.md).

**Theorem (Costinot, Donaldson & Komunjer 2012).** For all exporters $i,i'$, industries $k,k'$ and importers $j$,

$$
\ln\frac{x_{ij}^k\,x_{i'j}^{k'}}{x_{ij}^{k'}\,x_{i'j}^k}=\theta\,\ln\frac{z_i^k\,z_{i'}^{k'}}{z_i^{k'}\,z_{i'}^k}.
$$

**Proof.** Within industry $k$ the model is the [Eaton-Kortum model](eaton-kortum-source-independent-prices.md) with $T_i=(z_i^k)^{\theta}$, so $x_{ij}^k=(w_id_{ij}d_j^k/z_i^k)^{-\theta}E_j^k/\Phi_j^k$. In the double ratio the wages, the bilateral and importer-industry cost components, the terms $\Phi_j^k$ and the expenditures all cancel.

## Depends on

- [Eaton-Kortum trade shares and source-independent price distribution](eaton-kortum-source-independent-prices.md)

## Proof depends on

- [Eaton-Kortum trade shares and source-independent price distribution](eaton-kortum-source-independent-prices.md)

## Sources

- [Costinot, Donaldson & Komunjer (2012), What goods do countries trade? A quantitative exploration of Ricardo's ideas, Review of Economic Studies](https://doi.org/10.1093/restud/rdr033)
