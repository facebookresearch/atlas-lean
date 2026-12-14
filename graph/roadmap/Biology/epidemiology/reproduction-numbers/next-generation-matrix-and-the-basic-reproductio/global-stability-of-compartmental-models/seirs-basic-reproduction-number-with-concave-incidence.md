# Basic reproduction number for SEIRS with concave incidence

Let $S$, $E$, $I$ and $R$ denote the susceptible, exposed, infective and recovered populations. The total population $N=S+E+I+R$ is constant, so the recovered-population equation is omitted. Let $\mu$ be the birth and death rate, $\delta$ the recovery rate and $\alpha$ the loss-of-immunity rate. Let $\theta$ be the model parameter multiplying $E$ in the equation for $\dot I$.

The incidence $f(S,I,N)$ is independent of $E$ and continuous together with its derivatives. It satisfies the general-incidence conditions (2.1)–(2.3):

$$
f(S,0,N)=f(0,I,N)=0,
$$

and, for all $S,I>0$,

$$
f_I(S,I,N)>0,\qquad f_S(S,I,N)>0,\qquad f_{II}(S,I,N)\le0,
$$

where $f_I=\partial f/\partial I$, $f_S=\partial f/\partial S$ and $f_{II}=\partial^2 f/\partial I^2$.

The reduced SEIRS model is

$$
\begin{aligned}
\dot S&=(\alpha+\mu)N-f(S,I,N)-\alpha I-\alpha E-(\alpha+\mu)S,\\
\dot E&=f(S,I,N)-(\theta+\mu)E,\\
\dot I&=\theta E-(\delta+\mu)I.
\end{aligned}
$$

The dot denotes differentiation with respect to time. At the disease-free state $Q_0=(S_0,E_0,I_0)=(N,0,0)$, the basic reproduction number is defined by

$$
R_0=\frac{\theta f_I(N,0,N)}{(\theta+\mu)(\delta+\mu)}.
$$

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the shared general-incidence hypotheses (2.1)–(2.3) and rate notation.

## Proof depends on

- None; this page records the definition in Eq. (3.7).

## Expansion

- Resolve the source's full parameter conventions, including $N=0$, permitted zero rates and the domain on which $(\theta+\mu)(\delta+\mu)$ is nonzero. Specify the conventions for $\theta$ and $\alpha+\mu$ used in the endemic-equilibrium equalities.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Eqs. (3.6)–(3.7) and the constant-population and exposed-independence assumptions; Section 2, p. 114, conditions (2.1)–(2.3); Section 3.1, p. 116, rate notation. <https://doi.org/10.1093/imammb/dqi001>
