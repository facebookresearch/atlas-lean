# For a finite measure on the line, the Gram operator of the Fourier extension averaged over $[-T,T]$ is the integral operator with the sinc kernel $\sin(T(x-y))/(T(x-y))$

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and $T>0$. For $f\in L^2(\mu)$ put $E_Tf(t)=\int e^{-itx}f(x)\,d\mu(x)$, a bounded map into $L^2([-T,T],dt/(2T))$. Let $k_T(x,y)=\sin(T(x-y))/(T(x-y))$ for $x\ne y$ and $k_T(x,x)=1$.

**Lemma.** For all $f,g\in L^2(\mu)$,

$$
\frac1{2T}\int_{-T}^{T}\overline{E_Tg(t)}\,E_Tf(t)\,dt=\iint\overline{g(x)}\,k_T(x,y)\,f(y)\,d\mu(x)\,d\mu(y).
$$

Hence $E_T^*E_T$ is the integral operator on $L^2(\mu)$ with kernel $k_T$, a square-integrable kernel with $\|k_T\|_{L^2(\mu\otimes\mu)}\le\mu(\mathbb R)$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), in $L^2(\mu)$, for the bound of $\|f\|_{L^1(\mu)}$ by $\mu(\mathbb R)^{1/2}\|f\|_{L^2(\mu)}$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for exchanging the time integral with the two $\mu$-integrals.
- [Band integral of a complex exponential is a sinc kernel](../../../control-theory/transfer-functions-and-feedback/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md), for the band integral of a complex exponential.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
