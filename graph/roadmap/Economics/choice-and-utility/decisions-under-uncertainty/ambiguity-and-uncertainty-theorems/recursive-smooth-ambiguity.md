# Klibanoff–Marinacci–Mukerji recursive smooth ambiguity

Dynamic preferences satisfying the recursive smooth ambiguity axioms average continuation values first within each model and then across models through an ambiguity attitude function, with Bayesian updating of the second-order prior and dynamic consistency.

**Setting.** Let $S$ be a finite set of period states and $\Theta$ a finite set of parameters; each $\theta$ gives one-step transition laws $\pi_\theta(\cdot\mid s^{t})$ on $S$ after history $s^{t}$. Let $\mu_0$ be a prior on $\Theta$ with full support. At histories $s^t$ of positive predictive probability let $\mu_t(\cdot\mid s^t)$ be its Bayesian posterior; the recursion uses only successor states with positive probability in models of positive posterior mass. Consider the finite-horizon recursion with terminal utility $V_T(f,s^T)=u(f_T(s^T))$. Plans $f$ assign consumption $f_t(s^t)$ in a set $C$. Let $u:C\to\mathbb{R}$ be nonconstant, $\beta\in(0,1)$, and $\phi:\mathbb{R}\to\mathbb{R}$ continuous and strictly increasing.

**Theorem (Klibanoff, Marinacci and Mukerji 2009).** A family of conditional preferences satisfies the recursive smooth ambiguity axioms of the paper if and only if it is represented by

$$
V_t(f,s^{t})=u(f_t(s^{t}))+\beta\,\phi^{-1}\Bigl(\int_\Theta\phi\Bigl(\int_S V_{t+1}(f,s^{t},s')\,d\pi_\theta(s'\mid s^{t})\Bigr)\,d\mu_t(\theta\mid s^{t})\Bigr),
$$

with $\mu_t$ updated by Bayes' rule. These preferences are dynamically consistent; concave $\phi$ expresses ambiguity aversion and affine $\phi$ gives recursive expected utility.

## Expansion

- Apply the static smooth ambiguity representation to one-step conditional preferences at each history.
- Use dynamic consistency and consequentialism to show continuation values enter through $V_{t+1}$ alone.
- Derive Bayesian updating of the second-order prior from the paper's axioms on beliefs across histories. Dynamic consistency alone does not identify the posterior weights: when the models have the same laws, any weights give the same preferences, so the posterior is determined only up to observational equivalence.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Klibanoff, Marinacci and Mukerji (2009), Recursive smooth ambiguity preferences, Journal of Economic Theory 144](https://doi.org/10.1016/j.jet.2008.10.007)
