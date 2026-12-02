# The footloose-entrepreneur model is a twin of the core–periphery model

In the [footloose-entrepreneur model](footloose-entrepreneur-model.md):

**Theorem.**

1. *(Proposition 2.)* For $\lambda \in (0, 1)$, the natural variables satisfy $\phi < \Delta < 1/\phi$, $(\Delta - \phi)/(1 - \phi\Delta) = \lambda/(1 - \lambda)$, and the natural system (26) with parameters $(\phi, x_{FE}, \theta_{FE})$.
2. Suppose $\theta_{FE} < 1$, and let $Q$ be the function of [the closed form of the natural system](closed-form-of-the-natural-system.md) with parameters $(\phi, x_{FE}, \theta_{FE})$. Then:
    - for $\lambda \in (0, 1)$, $\ln(v_1/v_2) = Q(\lambda)$;
    - the map $\lambda \mapsto \eta$ is a continuous, strictly increasing bijection of $(0, 1)$ onto $(0, \infty)$;
    - *(Lemma 4)* $\mathcal L_0^{FO} \cap (0, 1)$ has at most three elements.
3. *(Twin; requires $\mu\sigma < 1$.)* Let a core–periphery economy have parameters $(\mu, \sigma, T)$ with $\theta = \mu\sigma/(\sigma - 1) < 1$.
    - The FE economies $(\mu', \sigma', T)$ with $x_{FE} = (1 - \mu)/(1 + \mu)$ and $\theta_{FE} = \theta$ are exactly those with $\sigma' = \sigma$ and $\mu' = \mu\sigma$, and $\mu' < 1$ requires $\mu\sigma < 1$.
    - If $\mu\sigma < 1$, the two economies have the same natural system, $\mathcal N_0 = \mathcal N_0^{FO}$, and the numbers of interior steady states agree: $\#(\mathcal L_0 \cap (0, 1)) = \#(\mathcal L_0^{FO} \cap (0, 1))$ ${}\le 3$.

**Proof.** (3) $x_{FE}(\mu', \sigma') = (1 - \mu)/(1 + \mu)$ holds exactly when $\mu'/\sigma' = \mu$. Then $\theta_{FE} = \mu\sigma'/(\sigma' - 1) = \mu\sigma/(\sigma - 1)$ holds exactly when $\sigma' = \sigma$, since $s \mapsto s/(s - 1)$ is injective on $(1, \infty)$. The FE model needs $\mu' < 1$. With equal $(\phi, x, \theta)$ the natural systems coincide, so $\mathcal N_0 = \mathcal N_0^{FO}$. By [interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md), $\#(\mathcal L_0 \cap (0, 1)) = \#\mathcal N_0$. By (2) and (3), $\lambda \in (0, 1)$ is in $\mathcal L_0^{FO}$ exactly when $\eta(\lambda) \in \mathcal N_0^{FO}$, with $\lambda \mapsto \eta$ a bijection; so $\#(\mathcal L_0^{FO} \cap (0, 1)) = \#\mathcal N_0^{FO}$. The bound is (3).

## Depends on

- [Footloose-entrepreneur model](footloose-entrepreneur-model.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)
- [Interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 3.2, (31)–(35) and Proposition 2, pp. 218–219 ("Clearly, (35) and (26) are identical, hence the CP and FE models are isomorphic"); Lemma 4, p. 219, with its proof in Appendix 1, pp. 232–233 ((57)–(58)); the remark "Lemma 3 also holds for the FE model", p. 232; and the proof of Proposition 3, p. 220. **Disclosures:**
  - Part 1 writes out the substitution.
  - Part 2 states (57) and Lemma 4 (Appendix 1, p. 232), under $\theta_{FE} < 1$. Its clause on $\lambda \mapsto \eta$ rests on the proof of Lemma 2 in Appendix 1, Lemma 3, and the remark on p. 232 that Lemma 3 also holds for the footloose-entrepreneur model.
  - Part 3 makes explicit that a core–periphery economy has a footloose-entrepreneur twin with the same natural parameters only when $\mu\sigma < 1$. The source's proof of Proposition 3 compares the two models; the general bound for the core–periphery model is on [at most three interior steady states](number-of-interior-steady-states.md), without this restriction.

  Read in the published version.
