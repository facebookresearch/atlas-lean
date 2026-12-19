# Bound for the Arakelov–Green function of a Belyi cover

This node is still to be broken down. Let $\pi \colon Y \to X(2)$ be a
[Belyi cover](../belyi-cover-of-x2.md) such that $Y$ has genus $g \ge 1$, with
[Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md) $\mathrm{gr}_Y$. Then

$$\sup_{(Y \times Y) \setminus \Delta} \mathrm{gr}_Y \le 6378027 \, \frac{(\deg \pi)^5}{g}.$$

Moreover, for every cusp $y$ and all $x \ne x'$ in $V_y^{r_1}$,

$$\bigl\lvert \mathrm{gr}_Y(x, x') - \log \lvert w_y(x) - w_y(x') \rvert \bigr\rvert \le 6378027 \,
\frac{(\deg \pi)^5}{g}.$$

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Merkl's bound for the Arakelov–Green function](../../arakelov-invariants-of-curves/merkl-s-theorem.md)
- [Bound for the Arakelov form in the cusp charts of a Belyi cover](../arakelov-invariants/arakelov-form-in-cusp-charts.md)

The other inputs are listed under Expansion.
- [The smaller cusp discs cover a Belyi curve](smaller-cusp-discs-cover.md)
- [Transition derivative bound for lifted cusp charts](lifted-cusp-chart-transition-bound.md)
- [Radius loss for the smaller cusp discs](smaller-cusp-disc-radius-loss.md)

## Expansion

The proof uses the cusp charts as a Merkl atlas. The smaller cusp discs cover $Y$, the transition bound on $X(2)$ gives $M=4d\exp(3\pi)$ on the lifted overlaps, and the radius-loss bound controls $1/(1-r_1)$ in terms of $d=\deg\pi$ and $s_1$. With the Arakelov density bound $c_1=128\exp(3\pi)d^4/(\pi^2g)$ supplied by Proposition 3.4.3, the remaining steps are the cusp count $n\le 3d$ and the numerical comparison of Merkl’s expression with $6378027\,d^5/g$.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Theorem 3.4.5 and its proof, pp. 110–111, with Lemma 3.4.1, p. 108.
