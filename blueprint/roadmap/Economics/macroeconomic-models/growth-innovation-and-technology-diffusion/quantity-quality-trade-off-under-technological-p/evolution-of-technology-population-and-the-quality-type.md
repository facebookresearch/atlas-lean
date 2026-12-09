# Evolution of technology, population and the quality type

In the [household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md) with two types $i \in \{a, b\}$, quality valuations
$\beta^b < \beta^a$ and education $e^i_{t+1} = \epsilon(g_{t+1}; \beta^i)$ as in
[technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md), let $L^i_t$ be the number of adults of type $i$ in
generation $t$, $L_t = L^a_t + L^b_t$, and $q_t = L^a_t/L_t \in (0, 1)$. The economy evolves as follows.

- *Technology.* The rate of technological progress depends on average education:

    $$g_{t+1} = \psi(e_t),\qquad e_t = q_te^a_t + (1 - q_t)e^b_t,$$

    with $\psi$ increasing and strictly concave and $\psi(0) = 0$, and $A_{t+1} = (1 + g_{t+1})A_t$.

- *Population.* Each type-$i$ adult has $n^i_t > 0$ children, so $L^i_{t+1} = n^i_tL^i_t$, and $L_{t+1} = n_tL_t$ with average fertility $n_t = q_tn^a_t + (1 - q_t)n^b_t$.

Then:

1. The fraction of the quality type evolves by

    $$q_{t+1} = \frac{n^a_t}{n_t}q_t .$$

    So $q$ rises in period $t$ if and only if $n^a_t > n^b_t$ and falls if and only if $n^a_t < n^b_t$.

2. *Critical fraction.* Under the source's Assumptions A1, A2 and A5, as listed on [loci of the conditional dynamics in the evolutionary growth model](loci-of-the-conditional-dynamics-in-the-evolutionary-growth-model.md), there is a critical level $\hat q \in (0, 1)$ such that $\hat q\,\epsilon(g^b; \beta^a) + (1 - \hat q)\epsilon(g^b; \beta^b) = \psi^{-1}(g^b)$, where $g^b$ is the rate of technological progress up to which type $b$ does not educate.

The source states part 1 as its equation (22) and part 2 as its Lemma 7.

The source's phase-diagram analysis of the three-dimensional system (26), namely the growth rate of efficiency units (Lemma 5), the locally stable steady states (Lemma 6) and the loci of its Appendix 2 (Lemmas 8–10 and Corollary 1), is stated on [loci of the conditional dynamics in the evolutionary growth model](loci-of-the-conditional-dynamics-in-the-evolutionary-growth-model.md); the evolutionary transition and failed takeoffs of Sections V–VI are not stated here.

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)
- [Technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md)

## Proof depends on

None.

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Sections II.E–III.B, equations (12)–(22), and Appendix 1, Lemma 7 (printed pp.1156–1160, 1183).
