# Perelson–Oster immune repertoire shape-space covering theorem

This node covers the theoretical immunology covering theorem of A. S. Perelson and G. F. Oster (1979) quantifying the minimum clonal repertoire size $N$ required for an adaptive immune system to recognize arbitrary foreign antigens. Represent molecular binding configurations (complementary shape, charge, and hydrophobicity) as points in a bounded $d$-dimensional metric *shape space* $S \subset \mathbb{R}^d$ of volume $V$, where each lymphocyte clone $i \in \{1, \dots, N\}$ recognizes all antigens lying within a cross-reactivity ball $B_\varepsilon(x_i)$ of radius $\varepsilon > 0$ and volume $v_\varepsilon = \omega_d \varepsilon^d$ centered at its receptor coordinates $x_i$. Placing $N$ receptor centers independently and uniformly in $S$ (assuming the recognition ball around the antigen lies inside $S$, or taking $S$ to be a flat torus so boundary effects are absent), Perelson and Oster computed that the probability that a foreign antigen escapes recognition by the entire repertoire is

$$
P_{\mathrm{escape}} = \left(1 - \frac{v_\varepsilon}{V}\right)^N \approx \exp\!\left(-N\,\frac{v_\varepsilon}{V}\right),
$$

so achieving a tolerated escape probability at most $\delta \in (0, 1)$ requires a minimum repertoire size $N_{\min} \sim (V / v_\varepsilon)\ln(1/\delta)$ and, under self-tolerance deletion of clones within $\varepsilon$ of $M$ self-antigens, the optimal cross-reactivity radius $\varepsilon^*$ balancing self-tolerance against foreign coverage.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of Perelson–Oster's $d$-dimensional shape space $S$, cross-reactivity recognition ball $B_\varepsilon(x)$, and Poisson random covering model with $N$ clones.
2. Exact computation of the single-antigen escape probability $(1 - v_\varepsilon / V)^N$, exponential approximation $\exp(-N v_\varepsilon / V)$, and covering probability of the entire compact shape space $S$ (Janson / Hall covering bounds).
3. Self-tolerance optimization (incorporating $M$ self-antigen exclusion balls) proving the optimal specificity radius minimizing survival probability of a foreign pathogen.

## Sources

- A. S. Perelson and G. F. Oster, "Theoretical studies of clonal selection: minimal antibody repertoire size and reliability of self–non-self discrimination", *Journal of Theoretical Biology* 81 (1979), 645–670.
- R. J. De Boer and A. S. Perelson, "How diverse should the immune system be?", *Proceedings of the Royal Society of London B* 252 (1993), 171–175.
