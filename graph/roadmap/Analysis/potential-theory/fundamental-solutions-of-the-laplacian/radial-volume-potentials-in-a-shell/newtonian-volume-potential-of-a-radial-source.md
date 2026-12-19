# Newtonian volume potential of a radial source

Let $n\ge3$, let $\sigma_n$ denote the area of the unit sphere in $\mathbb R^n$, and write $f(x)=F(|x|)$ for a radial volume density. With the sign convention $\Delta u=f$, the whole-space Newtonian potential normalized at infinity is the volume potential

$$u(x)=-\frac{1}{(n-2)\sigma_n}\int_{\mathbb R^n}|x-y|^{2-n} F(|y|)\,dy.$$

Suppose that the Newtonian integrand $y\mapsto|x-y|^{2-n}F(|y|)$ is Lebesgue integrable for every $x\in\mathbb R^n$. Then $u$ tends to zero at infinity, and $u$ is radial: $u(x)=U(|x|)$ for its radial profile $U(r)=u(re_1)$, where $e_1$ is the first standard basis vector.

## Remarks

The source's claims beyond the statement above. The source gives the whole-space potential for a density decaying fast enough at infinity, with $u=O(r^{2-n})$ and $\partial_ru=O(r^{1-n})$ as $r\to\infty$ (Ivrii, 2021, §7.2.3, Theorem 7.2.3, (7.2.10)–(7.2.13), p. 255).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.1, (7.2.8), p. 253; §7.2, Definition 7.2.2(a), p. 254; §7.2.3, Theorem 7.2.3, (7.2.10)–(7.2.13), p. 255; §7.3.1, radial setup, p. 258.
