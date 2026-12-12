# Hahn-Todd-van der Klaauw regression discontinuity identification

Hahn, Todd and van der Klaauw gave conditions under which a discontinuity in treatment at a known cutoff of a running variable identifies the average effect at the cutoff in sharp designs and the complier effect in fuzzy designs, and showed local linear ratio estimators are asymptotically normal.

**Setting.** A running variable $X$ with density continuous and positive near the cutoff $c$, treatment $D\in\{0,1\}$, potential outcomes $Y(0),Y(1)$, $Y=DY(1)+(1-D)Y(0)$. Write one-sided limits $y^{\pm}=\lim_{x\to c^{\pm}}\mathbb{E}[Y\mid X=x]$ and $d^{\pm}=\lim_{x\to c^{\pm}}\Pr(D=1\mid X=x)$, assumed to exist. Sharp design: $D=1\{X\ge c\}$. Fuzzy design: $d^+\neq d^-$.

**Theorem (Hahn, Todd and van der Klaauw 2001).** (i) Sharp: if $\mathbb{E}[Y(0)\mid X=x]$ and $\mathbb{E}[Y(1)\mid X=x]$ are continuous at $c$, then $y^+-y^-=\mathbb{E}[Y(1)-Y(0)\mid X=c]$. (ii) Fuzzy: suppose $D=D(X)$, $E[Y(0)\mid X=x]$ is continuous at $c$, and for a conditional-mean version and every $x$ sufficiently close to $c$ on either side, $E[D\mid X=x]=E[D(x)]$ and $E[(Y(1)-Y(0))D\mid X=x]=E[(Y(1)-Y(0))D(x)]$. Suppose $D(c+e)\ge D(c-e)$ almost surely for all sufficiently small $e>0$. Then

$$
\frac{y^+-y^-}{d^+-d^-}=\lim_{e\to 0^+}\mathbb{E}\big[Y(1)-Y(0)\ \big|\ D(c+e)-D(c-e)=1\big].
$$

(iii) If the conditional means are twice continuously differentiable on each side, the ratio of one-sided local linear kernel estimators with bandwidth $h\to 0$, $Nh\to\infty$ and $Nh^5\to 0$ is consistent and $\sqrt{Nh}$-asymptotically normal.

## Expansion

- Use continuity of conditional means of potential outcomes to identify the sharp jump.
- In the fuzzy design, decompose the outcome jump by local compliance types and use local monotonicity to rule out defiers.
- Derive boundary bias and variance of one-sided local linear estimators and apply the delta method to the ratio.

## Depends on

- [Potential outcomes with a binary instrument and compliance types](potential-outcomes-binary-instrument.md)

## Proof depends on

None.

## Sources

- [J. Hahn, P. Todd and W. Van der Klaauw, Identification and Estimation of Treatment Effects with a Regression-Discontinuity Design, Econometrica 69 (2001), 201-209](https://doi.org/10.1111/1468-0262.00183)
