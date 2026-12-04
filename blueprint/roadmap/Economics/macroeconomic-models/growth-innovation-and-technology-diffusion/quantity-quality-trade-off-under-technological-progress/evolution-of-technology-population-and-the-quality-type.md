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

    $$q_{t+1} = \frac{n^a_t}{n_t}q_t,\qquad q_{t+1} - q_t = \frac{q_t(1 - q_t)(n^a_t - n^b_t)}{n_t}.$$

    So $q$ rises in period $t$ if and only if $n^a_t > n^b_t$, falls if and only if $n^a_t < n^b_t$, and stays in $(0, 1)$.

2. Let $\bar g > 0$ be such that $e^b = 0$ at $g = \bar g$, and suppose $\psi$ is strictly increasing with $\epsilon(\bar g; \beta^a) > \psi^{-1}(\bar g) > 0$. Then

    $$\hat q = \frac{\psi^{-1}(\bar g)}{\epsilon(\bar g; \beta^a)} \in (0, 1)$$

    is the unique $q \in [0, 1]$ with

    $$q\,\epsilon(\bar g; \beta^a) + (1 - q)\epsilon(\bar g; \beta^b) = \psi^{-1}(\bar g).$$

    That is, at the fraction $\hat q$ average education at $g = \bar g$ exactly
    sustains progress at the rate $\bar g$.

*Proof.* Part 1: $q_{t+1} = L^a_{t+1}/L_{t+1} = n^a_tL^a_t/(n_tL_t)$. Subtracting $q_t = q_tn_t/n_t$ and using $n_t - n^a_t = (1 - q_t)(n^b_t - n^a_t)$ gives the difference formula. Since the
fertility rates are positive, $q_{t+1} \in (0, 1)$.

Part 2: with $\epsilon(\bar g; \beta^b) = 0$, the left-hand side is $q\,\epsilon(\bar g; \beta^a)$, which is linear and strictly increasing in $q$. It equals $\psi^{-1}(\bar g)$ only at $\hat q$, which lies in
$(0, 1)$ by the hypothesis. $\square$

The source states part 1 as its equation (22) and part 2 as its Lemma 7, with $\bar g$ the threshold $g^b$ below which type $b$ does not educate. There, the
inequality $\epsilon(g^b; \beta^a) > \psi^{-1}(g^b)$ is derived from its Assumptions A1, A2 and A5; here it is a hypothesis.

The rest of the paper's dynamics is held, with its phase-diagram analysis of the three-dimensional system (26): the growth rate of efficiency units (Lemma 5), the
locally stable steady states (Lemma 6), the loci of its Appendix 2 (Lemmas 8–10 and Corollary 1), and the evolutionary transition and failed takeoffs of Sections V–VI.
The proofs in the source are stated as following from the properties of the functions, under Assumptions A1–A8. The proofs here are this page's own.

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)
- [Technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md)

## Proof depends on

None.

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Section III.A–B, equations (12)–(22), and Appendix 1, Lemma 7 (printed pp.1156–1160, 1183).
