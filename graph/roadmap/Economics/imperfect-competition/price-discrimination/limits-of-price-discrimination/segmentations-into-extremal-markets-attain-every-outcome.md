# Segmentations into extremal markets attain every outcome

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md) with aggregate market $x^*$. For every segmentation $\sigma$ of $x^*$ with an optimal pricing strategy
$\phi$ there is a segmentation $\sigma'$ of $x^*$ whose support consists of extremal markets $x^S$, with an optimal pricing
strategy $\phi'$, that has the same joint distribution of values and prices: the mass of consumers with value $v_j$
charged $v_k$ is $\sum_x \sigma(x) \phi_k(x) x_j$ in both. In particular it has the same consumer surplus, producer
surplus and output.

## Proof

For each $x \in \operatorname{supp}(\sigma)$, the prices charged with positive probability, those $v_k$ with $k$ in
$P_x = \{k : \phi_k(x) > 0\}$, are all optimal for $x$. Run the induction in the proof of
[the extremal-market decomposition](markets-with-a-given-optimal-price-are-mixtures-of-extremal-markets.md), part 3,
with every $k \in P_x$ at once: each such $k$ has $R_k(x) = \max_i R_i(x)$ and $R_k(x^T) = v_{\min T}$, so the bound there
shows that every $v_k$ with $k \in P_x$ stays optimal for the remaining market, which still contains $P_x$ in its support
by part 2. This writes $x = \sum_S \lambda_{x,S}\, x^S$ as a convex combination over sets $S$ with $P_x \subseteq S$. Put

$$\sigma'(x^S) = \sum_x \sigma(x) \lambda_{x,S}, \qquad \phi_k'(x^S) = \frac{1}{\sigma'(x^S)} \sum_x \sigma(x)
\lambda_{x,S}\, \phi_k(x)$$

for the $S$ with $\sigma'(x^S) > 0$; the markets $x^S$ are distinct for distinct $S$, since $\operatorname{supp}(x^S) = S$.
Then $\sigma'$ has finite support and mean $\sum_x \sigma(x) \sum_S \lambda_{x,S} x^S = x^*$, and each $\phi'(x^S)$ is a
probability vector. If $\phi_k'(x^S) > 0$, then $\phi_k(x) > 0$ for some $x$ with $\lambda_{x,S} > 0$, so
$k \in P_x \subseteq S$ and $v_k$ is optimal for $x^S$; so $\phi'$ is optimal. The mass of value $v_j$ charged $v_k$ is

$$\sum_S \sigma'(x^S) \phi_k'(x^S) x_j^S = \sum_x \sigma(x) \phi_k(x) \sum_S \lambda_{x,S} x_j^S = \sum_x \sigma(x) \phi_k(x) x_j.$$

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

- [Markets with a given optimal price are mixtures of extremal markets](markets-with-a-given-optimal-price-are-mixtures-of-extremal-markets.md)

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IIC, Proposition 2 (Extremal and Direct Segmentation), part (i), and its proof: each segment is decomposed
  into extremal markets whose sets contain $\operatorname{supp}\phi(x)$, with the formulas for $\sigma'$ and $\phi'$,
  p. 941. The sets $S$ here need not contain $i^*$, so $\sigma'$ is supported on extremal markets but is not always
  an extremal segmentation in the sense of the definitions page.
