# Control reproduction number under protective behaviour and alternative hosts

**Model.** A Ross–Macdonald-type vector–host model with $H$ humans, $M$ mosquitoes and an effective population $L$ of non-competent alternative hosts, on which a bite is a dead end for transmission, with $l = L/H \ge 0$ and $\rho = M/H > 0$. A fraction $p \in [0,1]$ of humans adopts protective behaviour, which fails with probability $q \in [0,1]$, so that it multiplies their exposure to bites by $q$; mosquitoes keep a fixed biting rate, so bites are redistributed over the available hosts with weight $c(p,q)+l$, where $c(p,q) = 1-p(1-q)$. Humans recover at rate $\gamma > 0$, mosquitoes die at rate $\mu > 0$, and $\beta_{H\leftarrow M}, \beta_{M\leftarrow H} > 0$ are the biting rate times the per-bite transmission probabilities from mosquito to human and from human to mosquito. The basic reproduction number without protection and the control reproduction number are the source's formulas

$$R_0 = \frac{1}{1+l}\sqrt{\frac{\beta_{H\leftarrow M}\beta_{M\leftarrow H}}{\gamma\mu}\,\rho}, \qquad R_c(p,q) = R_0\,\frac{1+l}{c(p,q)+l}\,\sqrt{1-p(1-q^2)} ,$$

with $x/0 = 0$; the denominator $c(p,q) + l$ vanishes only at $p = 1$, $q = 0$, $l = 0$, where no host is available and nothing is claimed. Let $F(p,q) = \dfrac{(1-p)(1-q)}{\sqrt{1-p(1-q^2)}+q}$.

**Theorem.**

1. For $p \in (0,1)$, $q \in [0,1)$ and $l \ge 0$: $R_c(p,q) < R_0$ if and only if $l > F(p,q)$.
2. Without alternative hosts ($l = 0$), protection never helps at the population level: $R_c(p,q) \ge R_0$ for $p \in [0,1)$ and $q \in (0,1]$, and $R_c(1,q) = R_0$ for $q \in (0,1]$. For $p \in (0,1)$ and $q \in [0,1)$ the inequality is strict and the derivative of $q \mapsto R_c(p,q)/R_0$ at $q$ is negative, and for $p \in (0,1)$ the ratio $q \mapsto R_c(p,q)/R_0$ is strictly decreasing on $[0,1]$.
3. With alternative hosts ($l > 0$): for $p \in (0,1]$, the point $q^* = (1-p)/(1-p+l)$ lies in $[0,1]$, $q \mapsto R_c(p,q)$ attains its minimum over $[0,1]$ at $q^*$, and $R_c(p,q^*) < R_0$; and for $q \in [0,1)$ with $l \ge (1-q)/(1+q)$, $R_c(p,q) < R_0$ for every $p \in (0,1)$.

## Remarks

The source's claims beyond the statement above. De Reggi, Pugliese, Sensi and Soresina, arXiv:2511.16802v2, Section 2.2, p. 11: "according to Diekmann et al. (1990), the CRN Rc(p, q) is obtained as the spectral radius of the NGM K(p, q) := B(p, q)Σ−1".

## Expansion

Because mosquitoes take a fixed number of blood meals, protecting some humans concentrates bites on the unprotected ones; transmission is a product of host-to-vector and vector-to-host terms, so the square root of the next-generation spectral radius combines the reduced exposure $\sqrt{1-p(1-q^2)}$ with the bite-concentration factor $(1+l)/(c(p,q)+l)$. Only diverting bites to alternative hosts ($l>0$) can make the first effect win, and comparing the two factors gives the threshold $F(p,q)$.

## Sources

- S. De Reggi, A. Pugliese, M. Sensi, C. Soresina, "A model for mosquito-borne epidemic outbreaks with information-dependent protective behaviour", *Journal of Mathematical Biology* 93(5) (2026), 58, Section 2, control reproduction number, Proposition 2, Corollaries 3–4 and Proposition 5, <https://doi.org/10.1007/s00285-026-02472-5> (preprint arXiv:2511.16802).
