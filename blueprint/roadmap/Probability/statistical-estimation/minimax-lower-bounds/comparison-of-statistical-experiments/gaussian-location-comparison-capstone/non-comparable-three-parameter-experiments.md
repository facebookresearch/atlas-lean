# Non-comparable three-parameter experiments

Blackwell's informativeness preorder is strictly partial even on finite, mutually equivalent three-parameter Bernoulli experiments: there exist experiments $\mathcal{E}$ and $\mathcal{F}$ on $\Theta = \{1, 2, 3\}$ and $\{0, 1\}$ with exact positive two-sided deficiencies $\delta(\mathcal{E}, \mathcal{F}) = \delta(\mathcal{F}, \mathcal{E}) = 1/2 > 0$.

Let $\Theta = \{1, 2, 3\}$ and $\mathcal{X} = \mathcal{Y} = \{0, 1\}$ with the discrete $\sigma$-algebra $2^{\{0, 1\}}$. Define two mutually equivalent (strictly positive probability) experiments $\mathcal{E} = (\{0, 1\}, 2^{\{0, 1\}}, \{P_1, P_2, P_3\})$ and $\mathcal{F} = (\{0, 1\}, 2^{\{0, 1\}}, \{Q_1, Q_2, Q_3\})$ by

$$
P_1 = \left(\frac{3}{4}, \frac{1}{4}\right), \quad P_2 = P_3 = \left(\frac{1}{4}, \frac{3}{4}\right), \qquad Q_1 = Q_2 = \left(\frac{3}{4}, \frac{1}{4}\right), \quad Q_3 = \left(\frac{1}{4}, \frac{3}{4}\right),
$$

where $(p, 1-p)$ denotes the probability measure assigning mass $p$ to $\{0\}$ and $1-p$ to $\{1\}$. Then:

1. Under the $L^1$-norm convention, both one-sided deficiencies are strictly positive and equal to $1/2$:

$$
\delta(\mathcal{E}, \mathcal{F}) = \frac{1}{2} > 0, \qquad \delta(\mathcal{F}, \mathcal{E}) = \frac{1}{2} > 0, \qquad \Delta(\mathcal{E}, \mathcal{F}) = \frac{1}{2},
$$

and equivalently $\delta_{\mathrm{TV}}(\mathcal{E}, \mathcal{F}) = \delta_{\mathrm{TV}}(\mathcal{F}, \mathcal{E}) = \frac{1}{4} > 0$ under the half-normalized convention.
2. Neither $\mathcal{E} \succeq \mathcal{F}$ nor $\mathcal{F} \succeq \mathcal{E}$ holds: $\mathcal{E}$ and $\mathcal{F}$ are non-comparable in Blackwell's order.

## Proof sketch

*Lower bound for $\delta(\mathcal{E}, \mathcal{F})$:* Let $K$ be any Markov kernel on $\{0, 1\}$. Because $P_2 = P_3$, the output measures coincide: $K P_2 = K P_3 = \mu$. By the triangle inequality,

$$
\max\bigl(\|K P_2 - Q_2\|_1,\, \|K P_3 - Q_3\|_1\bigr) \ge \frac{1}{2}\bigl(\|\mu - Q_2\|_1 + \|\mu - Q_3\|_1\bigr) \ge \frac{1}{2}\|Q_2 - Q_3\|_1 = d_{\mathrm{TV}}(Q_2, Q_3) = \frac{1}{2}.
$$

Taking the infimum over $K$ yields $\delta(\mathcal{E}, \mathcal{F}) \ge 1/2$.

*Attainment for $\delta(\mathcal{E}, \mathcal{F})$:* Define the Markov kernel $K$ on $\{0, 1\}$ by $K(0, \{0\}) = 7/8$, $K(0, \{1\}) = 1/8$, $K(1, \{0\}) = 3/8$, and $K(1, \{1\}) = 5/8$. Direct computation gives

$$
(K P_1)(\{0\}) = \frac{3}{4}\cdot\frac{7}{8} + \frac{1}{4}\cdot\frac{3}{8} = \frac{24}{32} = \frac{3}{4}, \qquad (K P_2)(\{0\}) = (K P_3)(\{0\}) = \frac{1}{4}\cdot\frac{7}{8} + \frac{3}{4}\cdot\frac{3}{8} = \frac{16}{32} = \frac{1}{2},
$$

so $\|K P_1 - Q_1\|_1 = 0$ and $\|K P_2 - Q_2\|_1 = \|K P_3 - Q_3\|_1 = 2 \cdot |1/2 - 3/4| = 1/2$. Thus $\delta(\mathcal{E}, \mathcal{F}) = 1/2$.

*Symmetry:* Relabeling the parameters by the involution $1 \leftrightarrow 3$ (fixing $2$) and swapping the outcomes $0 \leftrightarrow 1$ exchanges $\mathcal{E}$ and $\mathcal{F}$, yielding $\delta(\mathcal{F}, \mathcal{E}) = 1/2$ as well. Since both deficiencies are strictly positive, neither experiment Blackwell dominates the other.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](../le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

- [One-sided Le Cam deficiency](../le-cam-deficiency-and-torgersen-comparison/le-cam-deficiency.md)
- [Triangle inequality for total variation distance](../../../../convergence-of-measures/total-variation-distance/total-variation-dist-triangle.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)

## Sources

- D. Blackwell, "Comparison of experiments", *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability*, University of California Press, 1951, 93–102, Section 4, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Second-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Comparison-of-Experiments/bsmsp/1200500222).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.2 and Chapter 3, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
