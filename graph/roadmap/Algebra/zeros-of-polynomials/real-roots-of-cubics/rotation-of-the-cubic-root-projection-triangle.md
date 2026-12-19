# Rotation of the cubic root-projection triangle

**Lemma (Prodanov, Figure 2 and §3(c), in angular form).** Fix real $a,b$ with $b<a^2/3$. Set $r=\sqrt{a^2-3b}/3$, $c_0=ab/3-2a^3/27$, $c_2=c_0-2r^3$, and $c_1=c_0+2r^3$. For each $c\in[c_2,c_1]$, write $x_3(c)\le x_2(c)\le x_1(c)$ for the three real roots of $x^3+ax^2+bx+c$, counted with multiplicity. Define the labeled vertices by

$$
\begin{aligned}
P(c)&=\left(x_1(c),\frac{x_2(c)-x_3(c)}{\sqrt{3}}\right),\\
Q(c)&=\left(x_2(c),\frac{x_3(c)-x_1(c)}{\sqrt{3}}\right),\\
R(c)&=\left(x_3(c),\frac{x_1(c)-x_2(c)}{\sqrt{3}}\right).
\end{aligned}
$$

Let $G=(-a/3,0)$ and write $u(t)=(\cos t,\sin t)$ for the unit vector at angle $t$ counterclockwise from the positive horizontal direction. There is a strictly increasing function $\theta:[c_2,c_1]\to[0,\pi/3]$ with $\theta(c_2)=0$, $\theta(c_0)=\pi/6$, and $\theta(c_1)=\pi/3$, such that for every $c\in[c_2,c_1]$,

$$
\begin{aligned}
P(c)&=G+2r\,u(\theta(c)),\\
Q(c)&=G+2r\,u(\theta(c)-2\pi/3),\\
R(c)&=G+2r\,u(\theta(c)+2\pi/3).
\end{aligned}
$$

## Depends on

- [Discriminant sign thresholds for a monic cubic](discriminant-sign-thresholds-for-a-monic-cubic.md), for the thresholds of the parameter range.
- [Equilateral triangle projecting to the roots of a monic cubic](equilateral-triangle-projecting-to-monic-cubic-roots.md), for the construction and its vertex labels.

## Sources

- Emil M. Prodanov, [*The Siebeck–Marden–Northshield Theorem and the Real Roots of the Symbolic Cubic Equation*](https://doi.org/10.1007/s00025-022-01667-8), *Results in Mathematics* **77** (2022), Article 126. [arXiv:2107.01847v2](https://arxiv.org/pdf/2107.01847v2), §2, Construction, p. 2, for the coordinates and circumradius; Figure 2 and the discussion following Lemma 3, pp. 4–5, for the rotation; Theorem 1(i)–(ii) and its proof, pp. 5–6, and §3(c), pp. 10–11, for the labeled configurations at $c_2$, $c_0$, and $c_1$.
