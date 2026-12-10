# Trivariate generating function for symmetric valleys in compositions

For a composition
$c$ write $\ell(c)$ for its number of parts, $\mathrm{sv}(c)$ for the number of symmetric
valleys and $\mathrm{dsv}(c)$ for the symmetric valley depth sum of its sequence of parts. In
the ring $\mathbb{Z}[y, p, d][[x]]$ of formal power series in $x$ whose coefficients are
polynomials in $y, p, d$ with integer coefficients,

$$
\sum_{n \ge 0} \sum_{c \models n} x^n y^{\ell(c)} p^{\mathrm{sv}(c)} d^{\mathrm{dsv}(c)} =
\frac{1}{1 - \sum_{a \ge 1} \frac{x^a y}{1 - y^2 x^{a+1}
\sum_{b=1}^{a-1} (p d^{a-b} - 1) x^{b-1}}},
$$

where $c \models n$ ranges over the compositions of $n$. Precisely: for every $n \ge 0$ the
coefficients of $x^n$ on the two sides agree when the sum over $a$ is restricted to
$1 \le a \le n$ (the terms with $a > n$ do not contribute to them). The inner sum equals
$p(x^{a-1} - d^{a-1})/(x/d - 1) - (x^{a-1} - 1)/(x - 1)$.

## Remarks

**The source's claims beyond the statement above.**

> The generating function for the number of compositions of $n$ with exactly $k$ parts, according to the number of symmetric valleys and the sum of depths of symmetric valleys, is given by
>
> $$\mathrm{DSV}(x,y,p,d)=\frac{1}{1-\sum_{a\geq 1}\frac{x^{a}y}{1-y^{2}x^{a+1}\left(\frac{px^{a-1}-d^{a-1}}{\frac{x}{d}-1}-\frac{x^{a-1}-1}{x-1}\right)}}.$$

— W. Asakly and N. Kezil (2026), Theorem 3, Equation (7).

This claim does not hold; see the description.

> Thus, by Equation (9) and by summing over all $b\geq a$, we get
>
> $$\begin{aligned} \mathrm{DSV}(x,y,p,d|a)={}&x^{a}y+\sum_{j=1}^{a-1}x^{a+j}y^{2}\mathrm{DSV}(x,y,p,d|a)(pd^{a-j}-1)\\ &+x^{a}y\sum_{j=1}^{a-1}\mathrm{DSV}(x,y,p,d|j)+x^{a}y\sum_{j\geq a}\mathrm{DSV}(x,y,p,d|j)\\ ={}&x^{a}y\mathrm{DSV}(x,y,p,d)+x^{a}y^{2}pd^{a}\mathrm{DSV}(x,y,p,d|a)\left(\frac{\left(\frac{x}{d}\right)^{a}-\frac{x}{d}}{\frac{x}{d}-1}\right)\\ &-x^{a}y^{2}\mathrm{DSV}(x,y,p,d|a)\left(\frac{x^{a}-x}{x-1}\right). \end{aligned}$$

— W. Asakly and N. Kezil (2026), proof of Theorem 3.

## Sources

- Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65, Theorem 3 and its proof.
