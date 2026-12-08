# Flow utility under the agent-optimal action is increasing and single-crossing

Let $\Theta$, $A$ and $X$ be open intervals and let $\tilde u : \Theta \times A \times X \to \mathbb{R}$ (a flow utility of type $\theta$, hidden action $a$ and decision $x$) be twice continuously differentiable. Suppose that on its domain

1. $\tilde u_\theta > 0$;
2. $\tilde u_{aa} < 0$;
3. $\tilde u_{\theta a} \ge 0$;
4. $\tilde u_{a x} \ge 0$;
5. $\tilde u_{\theta x} \ge 0$;

and that for each $(\theta, x)$ the function $a \mapsto \tilde u(\theta, a, x)$ attains its maximum on $A$. Let $a^*(\theta, x)$ be the maximizer, which is unique by assumption 2, and let

$$
v(\theta, x) = \max_{a \in A} \tilde u(\theta, a, x) = \tilde u\big(\theta, a^*(\theta, x), x\big) .
$$

Then $a^*$ is continuously differentiable, $v$ is twice continuously differentiable, and

- $v$ is strictly increasing in $\theta$: $v_\theta > 0$;
- $v_{\theta x} \ge 0$ (single crossing in type and decision).

## Proof sketch

Since $A$ is open, the maximizer satisfies the first-order condition $\tilde u_a(\theta, a^*(\theta, x), x) = 0$. Conversely, by assumption 2 any zero of $a \mapsto \tilde u_a(\theta, a, x)$ is the unique maximizer. The implicit function theorem applied to $\tilde u_a(\theta, a, x) = 0$, whose derivative in $a$ is $\tilde u_{aa} < 0$, gives near each point a continuously differentiable solution, which therefore equals $a^*$. Hence $a^*$ is continuously differentiable, with

$$
a^*_x = -\frac{\tilde u_{a x}}{\tilde u_{aa}} \ge 0 ,
$$

evaluated at $(\theta, a^*(\theta, x), x)$. By the chain rule and the first-order condition, $v_\theta = \tilde u_\theta(\theta, a^*, x) > 0$ and $v_x = \tilde u_x(\theta, a^*, x)$; both are continuously differentiable, so $v$ is twice continuously differentiable. Finally

$$
v_{\theta x} = \tilde u_{\theta x} + \tilde u_{\theta a}\, a^*_x \ge 0 ,
$$

since both terms are nonnegative by assumptions 3–5.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the proof uses only the implicit function theorem and the chain rule.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.1, Assumption 3, the definition of $v_t$, the first-order condition (8) and Lemma 1 (p. 123), with Assumption 2(ii)–(iii) (p. 122); proof of Lemma 1 in Appendix A (pp. 134–135). This page is a restricted variant: it states one period with one-dimensional decisions, the case the source's proof treats, takes the action set open with the maximum attained, so that the maximizer is interior, reads part (ii) of Assumption 3 with the same decision history on both sides, and assumes twice continuous differentiability and strict concavity in the action ($\tilde u_{aa} < 0$ rather than $\le 0$), which make the maximizer unique and differentiable. Read in the published version (open access).
