# Flow utility in terms of the summary statistic is increasing and single-crossing

Let $\Theta$ and $A$ be open intervals and $X$ an open interval of decisions. Let $\tilde u : \Theta \times A \times X \to \mathbb{R}$ (a flow utility of type $\theta$, hidden action $a$ and decision $x$) and $f : \Theta \times A \to \mathbb{R}$ (the summary statistic that the contractible signal depends on) be twice continuously differentiable, and suppose that on their domains

1. $f_a > 0$ and $f_\theta > 0$;
2. $\tilde u_\theta > 0$ and $\tilde u_a < 0$;
3. $\tilde u_{aa} \le 0$ and $\tilde u_{\theta a} \ge 0$;
4. $f_{aa}\, f_\theta \le f_a\, f_{a\theta}$;
5. $\tilde u_{\theta x}\, f_a \ge \tilde u_{a x}\, f_\theta$.

Let $D = \{(\theta, y) : y = f(\theta, a) \text{ for some } a \in A\}$. For $(\theta, y) \in D$ let $a(\theta, y)$ be the action with $f(\theta, a(\theta, y)) = y$, which is unique by assumption 1, and let

$$
w(\theta, y, x) = \tilde u\big(\theta, a(\theta, y), x\big) .
$$

Then $D$ is open, $a$ is twice continuously differentiable on $D$, and on $D \times X$:

- $w$ is strictly increasing in $\theta$: $w_\theta > 0$;
- $w_{\theta y} \ge 0$ (single crossing in type and summary statistic);
- $w_{\theta x} \ge 0$ (single crossing in type and decision).

## Expansion

Statement prerequisites:

None: the statement introduces every object it uses.

Proof prerequisites:

None: the proof uses only the inverse function theorem and the chain rule.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.2, the definition of $w_t$ and Lemma 2 (p. 125), with Assumption 2(ii)–(iii) (p. 122), Assumption 3(i)–(ii) (p. 123) and Assumption 5 (p. 124); proof of Lemma 2 in Appendix A (pp. 135–136). This page states one period of the lemma with one-dimensional decisions, the case the source's proof treats, and assumes twice continuous differentiability, which the proof uses; the source's assumptions require only continuous differentiability. Read in the published version (open access).
