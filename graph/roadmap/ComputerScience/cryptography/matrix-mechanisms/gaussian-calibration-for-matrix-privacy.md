# Gaussian calibration for the nonadaptive matrix mechanism

The proof obligation is a guarantee for a Euclidean query, not a statement about the factors of a matrix. Let $m\ge 1$, let $X$ be an input space with a neighbouring relation, and suppose $f:X\to\mathbb R^m$ satisfies $\|f(x)-f(y)\|_2\le\Delta$ for every neighbouring pair, where $\Delta>0$. Fix $\varepsilon>0$ and $0<\delta<1$, write $L=\ln(1/\delta)$, and set

$$
v=\frac{\Delta^2(2L+\varepsilon)}{\varepsilon^2}.
$$

The required conclusion is that releasing $f(x)+Z$, with independent $N(0,v)$ coordinates in $Z$, is $(\varepsilon,\delta)$-differentially private. For background on the joint noise law, see the [multivariate normal distribution](../../../Probability/distributions/continuous/multivariate-normal-distribution/README.md). Denisov et al., Theorem 3.1, states the matrix guarantee, not this general query result. The [classical Gaussian mechanism](../differential-privacy/gaussian-mechanism-differentially-privat.md) has a different sufficient scale and requires $\varepsilon<1$.

## Expansion

For a proof by concentrated privacy, the [Gaussian mechanism bound](../privacy-accounting-lower-bounds-and-private-learning/zero-concentrated-differential-privacy/gaussian-mechanism-zcdp.md) gives the budget $\rho=\Delta^2/(2v)$, and the [conversion to approximate privacy](../privacy-accounting-lower-bounds-and-private-learning/zero-concentrated-differential-privacy/zcdp-to-approximate-dp.md) gives privacy parameter $\varepsilon'=\rho+2\sqrt{\rho L}$. Supply a settling source or a checked proof that $\varepsilon'\le\varepsilon$ for the specific $v$ above. This comparison is an obligation, not an extra hypothesis on the query. Once it holds, [monotonicity](../differential-privacy/mono.md) takes the guarantee from $(\varepsilon',\delta)$ to $(\varepsilon,\delta)$ with $\delta$ unchanged.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [The Gaussian mechanism's zero-concentrated privacy bound](../privacy-accounting-lower-bounds-and-private-learning/zero-concentrated-differential-privacy/gaussian-mechanism-zcdp.md)
- [Conversion from zero-concentrated to approximate differential privacy](../privacy-accounting-lower-bounds-and-private-learning/zero-concentrated-differential-privacy/zcdp-to-approximate-dp.md)
- [Monotonicity of the privacy parameters](../differential-privacy/mono.md)

## Sources

- S. Denisov, H. B. McMahan, K. Rush, A. Smith and A. Thakurta, [Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive Streams](https://arxiv.org/abs/2202.08312v3), NeurIPS 2022, Theorem 3.1 and Appendix E.1 (the matrix variance and its proof route).
- M. Bun and T. Steinke, [Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds](https://arxiv.org/abs/1605.02065v1), TCC 2016, Lemma 2.5 and equation (3) (multivariate Gaussian budget), Proposition 1.3 (conversion).
- T. Steinke, [Composition of Differential Privacy & Privacy Amplification by Subsampling](https://www.emerald.com/books/oa-edited-volume/20854/chapter/106968392/Composition-of-Differential-Privacy-amp-Privacy), Remark 3.15 (sufficient concentrated-privacy budget for a target pair); [arXiv:2210.00597v4](https://arxiv.org/abs/2210.00597v4), Remark 15, as cited in Appendix E.1 of Denisov et al.
