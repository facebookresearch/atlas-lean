# Order-1/J error of the Wright–Fisher diffusion approximation of the Moran model

**Model.** A population of $J$ individuals of two types evolves in discrete steps: at each step one individual dies and is replaced, with probability $m$, by an immigrant from an infinite pool containing a fraction $p \in (0,1)$ of type 1, and otherwise by the offspring of a resident chosen with selective weight $1+s$ for type 1. The type-1 frequency $X^J_n \in I_J = \{0, 1/J, \dots, 1\}$ is a Markov chain with

$$\mathbb{P}\big(X^J_{n+1} = x + \tfrac1J \mid X^J_n = x\big) = (1-x)\Big(mp + (1-m)\frac{x(1+s)}{1+xs}\Big),$$

$$\mathbb{P}\big(X^J_{n+1} = x - \tfrac1J \mid X^J_n = x\big) = x\Big(m(1-p) + (1-m)\Big(1 - \frac{x(1+s)}{1+xs}\Big)\Big),$$

and it stays at $x$ otherwise; $\mathbb E_x[f(X^J_n)]$ is the [expectation](../expectation.md) of $f$ after $n$ steps from $x$. Under **weak selection and immigration**, $s = s'/J$ and $m = m'/J$ with $s' \in \mathbb{R}$, $m' \ge 0$. The approximating Wright–Fisher diffusion $Y^J$ has generator

$$L = \frac{1}{J^2}\Big(x(1-x)\frac{\partial^2}{\partial x^2} + \big[s'x(1-x) + m'(p-x)\big]\frac{\partial}{\partial x}\Big),$$

that is, $2/J^2$ times the [generator of the Wright–Fisher diffusion](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md) with selection $s'/2$ and mutation rates $m'p$ towards type 1 and $m'(1-p)$ away from it. So $Y^J_\tau = W_{2\tau/J^2}$ for a solution $W$ of the martingale problem of that diffusion, on any probability space and filtration, and $\mathbb E_x[f(Y^J_n)] = \mathbb E[f(W_{2n/J^2})]$ for such a solution started at $x$. Write $t = n/J^2$, the time of the rescaled diffusion $Z_t = Y^J_{J^2 t}$, whose generator $x(1-x)\partial^2 + (s'x(1-x) + m'(p-x))\partial$ does not depend on $J$. Let $f$ be of class $C^4$, and let $M_1, \dots, M_4$ bound $|f'|, \dots, |f''''|$ on $[0, 1]$.

**Theorem.**

1. There are $J_0 \in \mathbb N$ and $a, b, K > 0$, depending only on $s'$ and $m'$, such that for every $p \in (0, 1)$, every $J \ge J_0$, every such $f$ and bounds $M_1, \dots, M_4$, every $n \in \mathbb N$ and every $x \in I_J$,

    $$\Big|\mathbb{E}_x[f(X^J_n)] - \mathbb{E}_x[f(Y^J_n)]\Big| \le a\,(e^{bt} - 1)\Big(\frac{M_1 + M_2}{J} + K\,\frac{M_1 + M_2 + M_3 + M_4}{J^2}\Big).$$

2. If moreover $m' > |s'|$ (immigration dominates selection), there are $J_0 \in \mathbb N$ and $a > 0$, depending only on $s'$ and $m'$, such that, with the same quantifiers,

    $$\Big|\mathbb{E}_x[f(X^J_n)] - \mathbb{E}_x[f(Y^J_n)]\Big| \le a\,(t + 1)\Big(\frac{M_1 + M_2}{J} + \frac{M_1 + M_2 + M_3 + M_4}{J^2}\Big),$$

    so the error grows linearly rather than exponentially in time.

Hence, for a fixed time horizon $n \le TJ^2$, the diffusion approximation of the Moran model with weak selection and immigration has error $O(1/J)$ for $C^4$ test functions.

## Sources

- Gorgui Gackou, Arnaud Guillin and Arnaud Personne, "Quantitative approximation of the discrete Moran process by a Wright–Fisher diffusion", *J. Math. Biol.* 81(2) (2020), 575–602. <https://doi.org/10.1007/s00285-020-01520-y>
- Gorgui Gackou, PhD thesis, Université Clermont Auvergne (2021), tel-03663404, Chapter 4, Section 4.3 and Theorem 4.4.1, a version of the article: the statement above follows Theorem 4.4.1, with the derivative bounds on $[0, 1]$ that its proof uses (Lemma 4.4.6 and Proposition 4.4.7).
- Preprint version (the locators in this item follow its numbering): Gorgui Gackou, Arnaud Guillin and Arnaud Personne, "When can the discrete Moran process be replaced by Wright–Fisher diffusion?", arXiv:1905.04040 (2019), Section 2 (model), Theorem 1 with Lemmas 1–2 and Proposition 1 (Section 3), Theorem 2 (Section 4), Theorem 3 (Section 5) and Theorem 4 (Section 6), <https://doi.org/10.48550/arXiv.1905.04040>.
