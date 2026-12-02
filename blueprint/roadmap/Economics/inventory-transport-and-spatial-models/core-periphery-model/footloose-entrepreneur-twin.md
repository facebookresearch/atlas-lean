# The footloose-entrepreneur model is a twin of the core–periphery model

In the [footloose-entrepreneur model](footloose-entrepreneur-model.md):

**Theorem.**

1. For every $\lambda \in [0, 1]$ there is exactly one instantaneous equilibrium. Its variables are continuous in $\lambda$, and $\lambda w_1 + (1 - \lambda)w_2 = 1$.
2. *(Proposition 2.)* For $\lambda \in (0, 1)$, the natural variables satisfy $\phi < \Delta < 1/\phi$, $(\Delta - \phi)/(1 - \phi\Delta) = \lambda/(1 - \lambda)$, and the natural system (26) with parameters $(\phi, x_{FE}, \theta_{FE})$.
3. Suppose $\theta_{FE} < 1$, and let $Q$ be the function of [the closed form of the natural system](closed-form-of-the-natural-system.md) with parameters $(\phi, x_{FE}, \theta_{FE})$. Then:
    - for $\lambda \in (0, 1)$, $\ln(v_1/v_2) = Q(\lambda)$;
    - the map $\lambda \mapsto \eta$ is a continuous, strictly increasing bijection of $(0, 1)$ onto $(0, \infty)$;
    - *(Lemma 4)* $\mathcal L_0^{FO} \cap (0, 1)$ has at most three elements.
4. *(Twin; requires $\mu\sigma < 1$.)* Let a core–periphery economy have parameters $(\mu, \sigma, T)$ with $\theta = \mu\sigma/(\sigma - 1) < 1$.
    - The FE economies $(\mu', \sigma', T)$ with $x_{FE} = (1 - \mu)/(1 + \mu)$ and $\theta_{FE} = \theta$ are exactly those with $\sigma' = \sigma$ and $\mu' = \mu\sigma$, and $\mu' < 1$ requires $\mu\sigma < 1$.
    - If $\mu\sigma < 1$, the two economies have the same natural system, $\mathcal N_0 = \mathcal N_0^{FO}$, and the numbers of interior steady states agree: $\#(\mathcal L_0 \cap (0, 1)) = \#(\mathcal L_0^{FO} \cap (0, 1)) \le 3$.

**Proof.** Write $\Delta_j = G_j^{1-\sigma}$, which is determined by $\lambda$, positive and continuous, and $c = (\sigma - \mu)/(2\sigma) > 0$, $a = \mu/\sigma \in (0, 1)$.

(1) Substituting the wage equations into the income equations gives the linear system $Y = c\mathbf 1 + BY$. Here $b_{11} = a\lambda/\Delta_1$, $b_{12} = a\lambda\phi/\Delta_2$, $b_{21} = a(1 - \lambda)\phi/\Delta_1$ and $b_{22} = a(1 - \lambda)/\Delta_2$ are nonnegative, with column sums $b_{11} + b_{21} = b_{12} + b_{22} = a < 1$. Hence $b_{21} < 1 - b_{11}$ and $b_{12} < 1 - b_{22}$, so the determinant $(1 - b_{11})(1 - b_{22}) - b_{12}b_{21}$ is positive. By Cramer's rule $Y_1 = c(1 - b_{22} + b_{12})/\det > 0$ and $Y_2 = c(1 - b_{11} + b_{21})/\det > 0$. The wage equations then give $w_1, w_2 > 0$. Every solution satisfies this linear system, so the solution is unique, and it is continuous in $\lambda$. Multiplying the wage equations by $\lambda$ and $1 - \lambda$ and adding gives $E = \lambda w_1 + (1 - \lambda)w_2 = Y_1 + Y_2 = aE + (\sigma - \mu)/\sigma$, so $E(1 - a) = 1 - a$ and $E = 1$.

(2) $\Delta_1 - \phi\Delta_2 = \lambda(1 - \phi^2) > 0$ and $\Delta_2 - \phi\Delta_1 = (1 - \lambda)(1 - \phi^2) > 0$, which give the bounds and $(\Delta - \phi)/(1 - \phi\Delta) = \lambda/(1 - \lambda)$.
- *First equation of (26).* By (1), $\lambda w_1 = \eta/(1 + \eta)$ and $(1 - \lambda)w_2 = 1/(1 + \eta)$. Multiplying numerator and denominator of $Y_1/Y_2$ by $2\sigma(1 + \eta)$ gives $\bigl(\eta(\sigma + \mu) + \sigma - \mu\bigr)/\bigl(\sigma + \mu + \eta(\sigma - \mu)\bigr) = (\eta + x_{FE})/(1 + \eta x_{FE})$.
- *Second equation.* $q = (w_1/w_2)\Delta^{\theta_{FE}}$ and $\eta = \frac{\lambda}{1 - \lambda}\cdot\frac{w_1}{w_2}$. Together with $(\Delta - \phi)/(1 - \phi\Delta) = \lambda/(1 - \lambda)$ these give $\eta\Delta^{\theta_{FE}} = q(\Delta - \phi)/(1 - \Delta\phi)$.
- *Third equation.* Dividing the wage equations and multiplying by $\Delta_1/Y_2$ gives $w_1/w_2 = (Y + \phi\Delta)/(\phi Y + \Delta)$, so $q = \Delta^{\theta_{FE}}(Y + \Delta\phi)/(Y\phi + \Delta)$.

(3) By (2) and part 2 of [the natural state space](natural-state-space.md), $(Y, \Delta, q)$ is the unique solution of (26) at $\eta$. By part 1 of the closed-form page, $\ln q = Q(s(\eta))$, where $s(\eta) = \Lambda/(1 + \Lambda)$ and $\Lambda = (\Delta - \phi)/(1 - \phi\Delta) = \lambda/(1 - \lambda)$. So $s(\eta) = \lambda$ and $\ln(v_1/v_2) = Q(\lambda)$. Since $s$ is a continuous, strictly increasing bijection of $(0, \infty)$ onto $(0, 1)$ and $s(\eta(\lambda)) = \lambda$, the map $\lambda \mapsto \eta$ is its inverse. Finally, $\lambda \in (0, 1)$ is in $\mathcal L_0^{FO}$ exactly when $Q(\lambda) = 0$, and $Q$ has at most three zeros (part 3 of the closed-form page).

(4) $x_{FE}(\mu', \sigma') = (1 - \mu)/(1 + \mu)$ holds exactly when $\mu'/\sigma' = \mu$. Then $\theta_{FE} = \mu\sigma'/(\sigma' - 1) = \mu\sigma/(\sigma - 1)$ holds exactly when $\sigma' = \sigma$, since $s \mapsto s/(s - 1)$ is injective on $(1, \infty)$. The FE model needs $\mu' < 1$. With equal $(\phi, x, \theta)$ the natural systems coincide, so $\mathcal N_0 = \mathcal N_0^{FO}$. By [interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md), $\#(\mathcal L_0 \cap (0, 1)) = \#\mathcal N_0$. By (2) and (3), $\lambda \in (0, 1)$ is in $\mathcal L_0^{FO}$ exactly when $\eta(\lambda) \in \mathcal N_0^{FO}$, with $\lambda \mapsto \eta$ a bijection; so $\#(\mathcal L_0^{FO} \cap (0, 1)) = \#\mathcal N_0^{FO}$. The bound is (3).

## Depends on

- [Footloose-entrepreneur model](footloose-entrepreneur-model.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)
- [Interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 3.2, (31)–(35) and Proposition 2, pp. 218–219 ("Clearly, (35) and (26) are identical, hence the CP and FE models are isomorphic"); Lemma 4, p. 219, with its proof in Appendix 1, pp. 232–233 ((57)–(58)); the remark "Lemma 3 also holds for the FE model", p. 232; and the proof of Proposition 3, p. 220. **Disclosures:**
  - Part 1 (existence and uniqueness of the FE instantaneous equilibrium) is this page's; the source says explicit solutions "are available".
  - Part 2 writes out the substitution.
  - Part 3 obtains (57) and Lemma 4 from the natural-parameter closed form, under $\theta_{FE} < 1$.
  - Part 4 makes explicit that a core–periphery economy has a footloose-entrepreneur twin with the same natural parameters only when $\mu\sigma < 1$. The source's proof of Proposition 3 compares the two models; the general bound for the core–periphery model is on [at most three interior steady states](number-of-interior-steady-states.md), without this restriction.

  Read in the published version.
