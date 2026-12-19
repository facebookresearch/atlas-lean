# Wang-Young-Panjer axiomatic characterization of insurance prices

A premium principle on nonnegative risks that depends only on the loss distribution, is monotone, adds over comonotonic risks and is suitably continuous must be a distortion premium, a Choquet integral of a distorted tail.

**Setting.** Let $\mathcal{X}$ be the set of nonnegative random variables on an atomless probability space. A premium functional $H:\mathcal{X}\to[0,\infty]$ satisfies: (i) law invariance, $H(X)=H(Y)$ when $X$ and $Y$ have the same law; (ii) monotonicity, $X\le Y$ a.s. implies $H(X)\le H(Y)$; (iii) comonotonic additivity, $H(X+Y)=H(X)+H(Y)$ for comonotonic $X,Y$; (iv) continuity, $\lim_{d\to 0^+}H((X-d)^+)=H(X)$ and $\lim_{d\to\infty}H(\min(X,d))=H(X)$; (v) normalization, $H(1)=1$.

**Theorem (Wang, Young and Panjer 1997).** There is a unique nondecreasing function $g:[0,1]\to[0,1]$ with $g(0)=0$ and $g(1)=1$ such that

$$
H(X)=\int_0^\infty g\big(P(X>t)\big)\,dt\qquad\text{for all }X\in\mathcal{X}.
$$

Conversely, every such distortion functional satisfies (i)–(v).

## Expansion

- Define $g(p)=H(\mathbf{1}_A)$ for an event $A$ with $P(A)=p$; law invariance makes $g$ well defined, and monotonicity makes it nondecreasing.
- Use comonotonic additivity on layers $\min((X-t)^+,h)$ to show $H$ is additive across layers and equals the distortion integral for simple risks.
- Extend to all nonnegative risks by monotone approximation using the two continuity axioms.

## Depends on

None.

## Proof depends on

None.

## Sources

- [S. S. Wang, V. R. Young, H. H. Panjer, Axiomatic characterization of insurance prices, Insurance: Mathematics and Economics 21 (1997) 173–183](https://doi.org/10.1016/s0167-6687(97)00031-0)
