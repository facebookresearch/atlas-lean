# Monotonicity of the SIRS boundary incidence derivative

**Lemma (Korobeinikov and Maini, Section 3.1, p. 118, proof of Lemma 3.3).** Fix the total population $N>0$. Let $f(S,I,N)$ be the SIRS incidence, where $S$ and $I$ are the susceptible and infectious populations. Assume $f(S,0,N)=0$ for every $S\ge0$ and that for each $I>0$ the function $S\mapsto f(S,I,N)$ is nondecreasing on $[0,\infty)$, including at $S=0$. Assume that for every $S\ge0$ the right derivative

$$
f_I(S,0,N)=\lim_{I\to0^+}\frac{f(S,I,N)}{I}
$$

exists in $[0,+\infty]$, allowing an infinite limit. Then $S\mapsto f_I(S,0,N)$ is nondecreasing on $[0,\infty)$ in the extended-real order.

**Proof.** If $0\le S_1\le S_2$, then $f(S_1,I,N)/I\le f(S_2,I,N)/I$ for every $I>0$: the incidence is nondecreasing in $S$ and the divisor is positive. Taking the right limits preserves the inequality, so $f_I(S_1,0,N)\le f_I(S_2,0,N)$.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md).

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, conditions (2.1)–(2.2), and p. 115, discussion following Eq. (2.4); Section 3.1, p. 118, boundary derivative comparison in the proof of Lemma 3.3. <https://doi.org/10.1093/imammb/dqi001>
