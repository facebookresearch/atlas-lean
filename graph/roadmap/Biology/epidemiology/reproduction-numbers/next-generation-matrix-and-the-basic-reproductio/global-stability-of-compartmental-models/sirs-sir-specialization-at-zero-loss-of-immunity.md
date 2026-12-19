# SIR specialization at zero loss of immunity

**Lemma (Korobeinikov and Maini, Section 3.1, p. 116, Eq. (3.1) and the sentence immediately following it).** Let $J\subseteq\mathbb R$ be a time interval and let $S,I,R:J\to\mathbb R_{\ge 0}$ be differentiable functions giving the susceptible, infective, and recovered populations at time $t\in J$. Let $N\in\mathbb R$ be constant with $S(t)+I(t)+R(t)=N$ for all $t\in J$. Let $\mu,\delta,\alpha\in\mathbb R$ be the constant rates of birth and death (a common rate), recovery, and loss of immunity, respectively. Write $f:D\to\mathbb R$ for the incidence function, where $D\subseteq\mathbb R^3$ contains $(S(t),I(t),N)$ for every $t\in J$.

Suppose these populations satisfy the SIRS equations, with dots denoting time derivatives and all population values evaluated at $t$:

$$
\begin{aligned}
\dot S &= \mu N-f(S,I,N)-\mu S+\alpha R,\\
\dot I &= f(S,I,N)-(\delta+\mu)I,\\
\dot R &= \delta I-(\alpha+\mu)R.
\end{aligned}
$$

Using $R=N-S-I$, the reduced SIRS equations are

$$
\begin{aligned}
\dot S &= (\alpha+\mu)N-f(S,I,N)-\alpha I-(\alpha+\mu)S,\\
\dot I &= f(S,I,N)-(\delta+\mu)I.
\end{aligned}
$$

When $\alpha=0$, the reduced system is the SIR model:

$$
\begin{aligned}
\dot S &= \mu N-f(S,I,N)-\mu S,\\
\dot I &= f(S,I,N)-(\delta+\mu)I.
\end{aligned}
$$

The recovered population satisfies $R=N-S-I$ and $\dot R=\delta I-\mu R$.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 116, the three-compartment system preceding Eq. (3.1), Eq. (3.1), and the sentence immediately following it. <https://doi.org/10.1093/imammb/dqi001>
