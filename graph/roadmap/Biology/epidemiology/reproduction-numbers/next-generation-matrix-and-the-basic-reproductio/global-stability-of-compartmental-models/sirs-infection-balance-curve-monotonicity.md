# Local monotonicity of the SIRS infection-balance curve

**Lemma (Korobeinikov and Maini, Section 3.1, p. 117, proof of Lemma 3.3).** Fix the total population $N>0$. Let $f(S,I,N)$ be the SIRS incidence, where $S$ and $I$ are the susceptible and infectious populations. Assume $f(\cdot,\cdot,N)$ is $C^1$ on $(0,\infty)^2$, and for every $S>0$ it is continuous in $I$ at $I=0$ with $f(S,0,N)=0$. Write $f_S$ and $f_I$ for its first partial derivatives in $S$ and $I$, and $f_{II}$ for its second partial derivative in $I$. Assume $f_S>0$ and that $f_{II}$ exists and is nonpositive at every positive pair $(S,I)$. Let $\delta$ be the recovery rate and $\mu$ the common birth and death rate.

At a point $(S_0,I_0)$ with $S_0,I_0>0$ and $f(S_0,I_0,N)=(\delta+\mu)I_0$, the balance equality $f(S,I,N)=(\delta+\mu)I$ defines a local graph $S=h(I)$ with $h(I_0)=S_0$. The function $h$ is continuously differentiable and nondecreasing on an open interval of positive $I$ containing $I_0$, with

$$
h'(I)=\frac{\delta+\mu-f_I(h(I),I,N)}{f_S(h(I),I,N)}\ge0.
$$

**Proof.** The implicit function theorem applies to $f(S,I,N)-(\delta+\mu)I$ at $(S_0,I_0)$ because its $S$ derivative is positive. Differentiating the balance equality along the graph gives the displayed formula. At any positive point $(S,I)$ on the graph, the mean value theorem on $[0,I]$ at fixed $S$ gives a $t\in(0,I)$ with $f_I(S,t,N)=f(S,I,N)/I=\delta+\mu$. Since $f_{II}\le0$, the mean value theorem applied to the first derivative on $[t,I]$ gives $f_I(S,I,N)\le f_I(S,t,N)$. Thus the numerator is nonnegative and the denominator is positive, so $h$ is nondecreasing.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md).

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, conditions (2.1)–(2.3); Section 3.1, pp. 116–117, Eq. (3.2) and proof of Lemma 3.1; p. 117, Remark 3.2 and the implicit differentiation in the proof of Lemma 3.3. <https://doi.org/10.1093/imammb/dqi001>
