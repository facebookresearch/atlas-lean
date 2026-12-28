# Well-posedness of the resistance-extended tumor–estrogen–fat model

Under a constant aromatase-inhibitor treatment, a model of ER-positive breast cancer splits the tumor into estrogen-sensitive and resistant cells. This page asks whether its solutions exist, are unique and stay non-negative and bounded.

**Extended model.** Split the tumor into estrogen-sensitive cells $S$ and resistant cells $R$, with estrogen $E$ and fat $F$. A constant aromatase-inhibitor treatment scales estrogen production by $p \in (0,1]$, where $p = 1$ is no treatment:

$$\frac{dS}{dt} = \frac{k_1E}{a_1+E}S\big(1 - m_1(S + \eta R)\big) - \frac{ca_2^l}{a_2^l + E^l}S - \frac{ca_3^l}{a_3^l + E^l}S,$$

$$\frac{dR}{dt} = k_3R\big(1 - m_1(S + \eta R)\big) + \frac{ca_3^l}{a_3^l + E^l}S, \qquad \frac{dE}{dt} = prF - \mu E, \qquad \frac{dF}{dt} = k_2F(1 - m_2F) - \alpha(S+R)F.$$

Sensitive cells die at low estrogen (Hill threshold $a_2$) and adapt into resistant cells (threshold $a_3$, Hill coefficient $l$, maximal rate $c$); resistant cells grow estrogen independently at rate $k_3$; $\eta$ scales competition; fat grows logistically. All parameters $k_1, k_2, k_3, a_1, a_2, a_3, m_1, m_2, c, l, \eta, r, \mu, \alpha$ are positive.

**Proposition 2.** For non-negative initial data $(S_0,R_0,E_0,F_0)$ the extended model has a unique solution on $[0,\infty)$, and this solution is non-negative and bounded.

The source's proof of Proposition 2 also prints $\limsup_{t\to\infty}\big(S(t) + \eta R(t)\big) \le 1/m_1$ ((3.6)). This page states only the boundedness that Proposition 2 asserts, because (3.6) is deduced from the inequality (3.5), which does not hold when $S + \eta R > 1/m_1$ and drops the adaptation term, which raises $S + \eta R$ when $\eta > 1$.

## Depends on

- [Tumor–estrogen–fat model of ER-positive breast cancer](tumor-estrogen-fat-model-of-er-positive-breast-cancer.md)

## Proof depends on

None.

## Sources

- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler, Vessela N. Kristensen, Arnoldo Frigessi, Alvaro Köhn-Luque, "Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer is Diet-Dependent", Bulletin of Mathematical Biology 86 (2024), 42, <https://doi.org/10.1007/s11538-023-01253-1>. Published version of arXiv:2301.10553, cited next; locators there refer to the arXiv version.
- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler and Vessela N. Kristensen, *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer is diet-dependent*, arXiv:2301.10553 (2023), <https://doi.org/10.48550/arXiv.2301.10553>, Section 3: extended model (3.1) and Proposition 2.
