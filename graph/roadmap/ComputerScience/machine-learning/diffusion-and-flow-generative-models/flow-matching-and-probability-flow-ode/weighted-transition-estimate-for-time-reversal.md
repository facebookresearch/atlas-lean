# Weighted square integral of a diffusion transition expectation

Take the forward Itô diffusion $X$ in $\mathbb R^d$ under hypothesis (H1). Fix $t\in[0,1]$ and a bounded measurable $g:\mathbb R^d\to\mathbb R$ with compact support. For $0\le u\le t$ and $x\in\mathbb R^d$, let

$$
v(u,x)=\mathbb E_{u,x}[g(X_t)],
$$

where the expectation uses the diffusion started at $x$ at time $u$. Then for every natural number $n$,

$$
\sup_{0\le u\le t}\int_{\mathbb R^d}(1+|x|^n)|v(u,x)|^2\,dx<\infty.
$$

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Stochastic exponentials of bounded Brownian integrands are martingales](../../../../Probability/stochastic-calculus/it-s-formula/martingale-exponentials-of-bounded-brownian-integrands.md)

## Sources

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §3, Lemma 3.2 and its proof, pp. 51–52.
