# Basic reproduction number for SIRS with concave incidence

Let $S$, $I$ and $R$ denote the susceptible, infective and recovered populations, and let $N=S+I+R$ be the constant total population. Let $\mu$ be the birth and death rate, $\delta$ the recovery rate and $\alpha$ the loss-of-immunity rate.

The incidence $f(S,I,N)$ depends only on $S$, $I$ and $N$ and is continuous together with its derivatives. The general-incidence hypotheses are

$$
f(S,0,N)=f(0,I,N)=0,
$$

and, for all $S,I>0$,

$$
f_I(S,I,N)>0,\qquad f_S(S,I,N)>0,\qquad f_{II}(S,I,N)\le0,
$$

where $f_I=\partial f/\partial I$, $f_S=\partial f/\partial S$ and $f_{II}=\partial^2 f/\partial I^2$.

The reduced SIRS model is

$$
\begin{aligned}
\dot S&=(\alpha+\mu)N-f(S,I,N)-\alpha I-(\alpha+\mu)S,\\
\dot I&=f(S,I,N)-(\delta+\mu)I.
\end{aligned}
$$

Here the dot denotes differentiation with respect to time. At the disease-free state $Q_0=(S_0,I_0)=(N,0)$, the basic reproduction number is defined by

$$
R_0=\frac{f_I(N,0,N)}{\delta+\mu}.
$$

## Depends on

- None; the model and incidence hypotheses are specified above.

## Proof depends on

- None; this page records the definition in Eq. (3.5).

## Expansion


- Resolve the source's full parameter conventions, including the case $N=0$, permitted zero rates, and the domain on which the denominator $\delta+\mu$ is nonzero. No sign or nonzero convention beyond the source is imposed here.
- Section 3.1, p. 116, explicitly identifies the [SIR specialization at zero loss of immunity](sirs-sir-specialization-at-zero-loss-of-immunity.md) when $\alpha=0$; the quotient in Eq. (3.5), p. 117, requires $\delta+\mu\ne0$.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, conditions (2.1)–(2.3); Section 3.1, p. 116, Eq. (3.1), and p. 117, Eq. (3.5). <https://doi.org/10.1093/imammb/dqi001>
