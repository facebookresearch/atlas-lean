# A regular tempered distribution determines its function almost everywhere

Let $f_1,f_2\colon\mathbb R^n\to\mathbb C$ each satisfy the hypotheses of [Regular tempered distributions of polynomially weighted integrable functions](regular-tempered-distribution.md), each with its own integer $d\ge 0$ and nonnegative integrable function $g$, and let $T_{f_1}$, $T_{f_2}$ be the tempered distributions they define, $T_{f_i}(\varphi)=\int_{\mathbb R^n}f_i\varphi\,dx$. If $T_{f_1}=T_{f_2}$, that is, $\int_{\mathbb R^n}f_1\varphi\,dx=\int_{\mathbb R^n}f_2\varphi\,dx$ for every $\varphi\in\mathcal S(\mathbb R^n)$, then $f_1=f_2$ almost everywhere on $\mathbb R^n$.

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](regular-tempered-distribution.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Schwartz functions and their seminorm topology](schwartz-space.md)
- [Tempered distribution](tempered-distribution.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

Attach the almost-everywhere recovery of the function by convolution with a Schwartz approximate identity used in Hunter–Nachtergaele, Example 11.6, p. 292.

- Prove that for $\varepsilon>0$ and $x\in\mathbb R^n$ the function $\varphi_{\varepsilon,x}(y)=\varphi_\varepsilon(x-y)$, with $\varphi_\varepsilon(x)=(2\pi\varepsilon)^{-n/2}\exp(-|x|^2/(2\varepsilon))$, belongs to $\mathcal S(\mathbb R^n)$ (stated without proof in Hunter and Nachtergaele, 2001, §11.2, Example 11.6, p. 292).
- Prove that if $f$ satisfies the hypotheses of [Regular tempered distributions of polynomially weighted integrable functions](regular-tempered-distribution.md) and $T_f(\varphi)=\int_{\mathbb R^n}f\varphi\,dx$, then $T_f(\varphi_{\varepsilon,x})=(\varphi_\varepsilon*f)(x)$ (stated without proof in Hunter and Nachtergaele, 2001, §11.2, Example 11.6, p. 292).
- Prove that for such $f$, $\varphi_\varepsilon*f\to f$ almost everywhere on $\mathbb R^n$ as $\varepsilon\to0^+$ (stated without proof in Hunter and Nachtergaele, 2001, §11.2, Example 11.6, p. 292).

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, author-hosted chapter: [Chapter 11, Example 11.6, second paragraph, p. 292](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=6).
