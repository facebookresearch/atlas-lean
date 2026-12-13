# Freedman's inequality for real-valued martingale differences on a general filtered probability space

Let $n\ge1$, let $(\mathcal G_i)_{1\le i\le n+1}$ be a filtration on a probability space, and let $\ell_i$ be a real-valued $\mathcal G_{i+1}$-measurable random variable for each $1\le i\le n$. Fix $M,v>0$ and suppose that, almost surely,

$$
\mathbb E[\ell_i\mid\mathcal G_i]=0
\quad\text{and}\quad |\ell_i|\le M
\qquad(1\le i\le n),
\qquad \sum_{i=1}^n\mathbb E[\ell_i^2\mid\mathcal G_i]\le v.
$$

Then for every $\delta\in(0,1)$, with probability at least $1-\delta$,

$$
\sum_{i=1}^n\ell_i
\le \sqrt{2v\log(1/\delta)}+\frac{2}{3}M\log(1/\delta).
$$

## Depends on

- [Filtrations and stopping times](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales, submartingales and supermartingales](../../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bennett's inequality and its Bernstein relaxation](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/bennett-inequality.md)

## Proof outline

Apply Freedman's Theorem (1.6) to $X_i=\ell_i/M$ with the σ-fields $\mathcal F_i=\mathcal G_{i+1}$, setting $X_i=0$ for $i>n$: then $|X_i|\le1$, $\mathbb E[X_i\mid\mathcal F_{i-1}]=0$, and the conditional variances sum to $T_n=M^{-2}\sum_{i=1}^n\mathbb E[\ell_i^2\mid\mathcal G_i]\le v/M^2$. Since $T_n\le v/M^2$, the event $\sum_{i=1}^n\ell_i\ge\varepsilon$ lies in the event $\{S_k\ge a\text{ and }T_k\le b\text{ for some }k\}$ of the theorem with $a=\varepsilon/M$ and $b=v/M^2$, which bounds $\Pr[\sum_{i=1}^n\ell_i\ge\varepsilon]$ by $\bigl(\tfrac{b}{a+b}\bigr)^{a+b}e^{a}=\exp\bigl(-b\,h(a/b)\bigr)=\exp\bigl(-\tfrac{v}{M^2}h(\tfrac{M\varepsilon}{v})\bigr)$, where $h(u)=(1+u)\ln(1+u)-u$. The Bernstein relaxation $h(u)\ge\frac{u^2}{2(1+u/3)}$ turns this into $\exp\bigl(-\frac{\varepsilon^2}{2(v+M\varepsilon/3)}\bigr)$, and for $\varepsilon=\sqrt{2v\log(1/\delta)}+\frac23M\log(1/\delta)$ this is at most $\delta$.

## Sources

- D. A. Freedman, "On Tail Probabilities for Martingales", *The Annals of Probability* 3(1), 1975, 100–118, Section 1: the setting (1.1), p. 101, and Theorem (1.6), p. 102.
- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, Lemma 11 and its uses in Lemmas 13–14. [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
