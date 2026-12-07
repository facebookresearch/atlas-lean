# Frontier PEP rates for adaptive schedules and multi-operator splitting

Tight PEP worst-case rate characterizations for long-step non-monotonic gradient schedules (such as silver step sizes achieving $O(N^{-\log_2(1 + \sqrt{2})})$), three-operator Davis–Yin splitting, last-iterate rates of Chambolle–Pock and ADMM without strong convexity, and variance-reduced stochastic splitting methods form an active frontier of computer-assisted optimization proof theory.

While constant-step GD, OGM, proximal gradient, and two-operator Douglas–Rachford/ADMM admit closed-form dual PEP certificates, many modern schemes—including recursive long-step schedules that temporarily exceed $2/L$, three-operator splittings $0 \in (A + B + C)(x)$, and multi-block primal-dual methods—rely on higher-order multi-step PEP SDPs whose analytical dual certificates are only partially known in closed form.

## Expansion

To break this frontier node into self-contained leaves, expand into:

- Recursive PEP dual SOS certificates for the Altschuler–Parrilo silver step-size schedule (linking the existing silver step schedule pages to explicit recursive dual Gram matrices).
- Exact PEP contraction factor of Davis–Yin three-operator splitting for $A \in \mathcal{F}_{\mu, L}$, $B$ maximally monotone, and $C$ cocoercive (Ryu–Taylor–Bergeling–Giselsson 2020, Section 5).
- Tight last-iterate $O(1/N)$ objective and primal-dual residual rates for ADMM and Chambolle–Pock without strong convexity via $N$-step PEP dual multipliers.
- Exact PEP analysis of finite-sum variance-reduced methods (SVRG, SAGA, Katyusha) using expectation-weighted multi-function interpolation inequalities (Taylor–Bach 2019).

## Depends on

- [Exact sublinear PEP rate of fixed-step gradient descent](exact-gd-smooth-convex-sublinear-pep-rate.md)
- [Tight PEP contraction factor of Douglas–Rachford splitting](tight-douglas-rachford-pep-contraction-rate.md)
- [Ergodic and PEP convergence rates of Chambolle–Pock PDHG](chambolle-pock-ergodic-and-pep-convergence-rates.md)
- [Silver step schedule](../../gradient-descent/silver-gradient-descent-schedule.md)

## Proof depends on

- [Exact sublinear PEP rate of fixed-step gradient descent](exact-gd-smooth-convex-sublinear-pep-rate.md)
- [Tight PEP contraction factor of Douglas–Rachford splitting](tight-douglas-rachford-pep-contraction-rate.md)
- [Ergodic and PEP convergence rates of Chambolle–Pock PDHG](chambolle-pock-ergodic-and-pep-convergence-rates.md)

## Sources

- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Section 5, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
- A. Taylor and F. Bach, "Stochastic first-order methods: non-asymptotic and computer-aided analyses via potential functions," *Proceedings of the 32nd Conference on Learning Theory (COLT 2019)*, PMLR 99:2934–2992, 2019, [PMLR v99](https://proceedings.mlr.press/v99/taylor19a.html).
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone Operators*, Cambridge University Press, 2022, Chapter 12, [doi:10.1017/9781009160865](https://doi.org/10.1017/9781009160865).
