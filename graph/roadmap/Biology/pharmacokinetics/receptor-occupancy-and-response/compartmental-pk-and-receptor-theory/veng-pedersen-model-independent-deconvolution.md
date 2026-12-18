# Veng-Pedersen model-independent input deconvolution

If a drug's unit impulse response is a sum of positive exponentials, the input rate is recovered from the plasma curve explicitly, as its derivative plus a multiple of it plus convolutions with exponentials, without assuming an absorption model.

Let disposition have unit impulse response $h(t)=\sum_{i=1}^nA_ie^{-\lambda_it}$ with distinct $\lambda_i>0$ and $A_i>0$, let drug enter at an integrable rate $I\ge0$, and let $C=I*h$, which is absolutely continuous with $C(0)=0$. Then $\hat h(s)=P(s)/Q(s)$ with $Q(s)=\prod_i(s+\lambda_i)$ and $P$ of degree $n-1$ with leading coefficient $h(0)=\sum_iA_i$ and distinct zeros $-\mu_1,\dots,-\mu_{n-1}$ interlacing the $-\lambda_i$.

**Theorem (Veng-Pedersen, 1980).** Under the hypotheses above there are constants $c_0,\dots,c_{n-1}$, given by partial fractions of $Q/P$, such that for almost every $t\ge0$

$$
I(t)=\frac{1}{h(0)}\Bigl(C'(t)+c_0C(t)+\sum_{j=1}^{n-1}c_j\int_0^te^{-\mu_j(t-s)}C(s)\,ds\Bigr),
$$

with equality for every $t$ if $I$ is continuous. Integrating gives the cumulative input $\int_0^tI$, and for a dose $D>0$ the bioavailability is $F=\int_0^\infty I/D$.

## Depends on

None.

## Proof depends on

- [Laplace transform of the matrix exponential and of the state of a linear system](../../../../Analysis/control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Convolution model of drug input and polyexponential disposition and its Laplace transform
2. Rational transfer function, interlacing of its zeros and poles, and partial fractions of the inverse
3. Explicit input-rate formula almost everywhere or for continuous inputs, and the cumulative input and bioavailability

## Sources

- [P. Veng-Pedersen, *Model-independent method of analyzing input in linear pharmacokinetic systems having polyexponential impulse response I: theoretical analysis*, J. Pharm. Sci. 69 (1980), 298-305](https://doi.org/10.1002/jps.2600690314)
