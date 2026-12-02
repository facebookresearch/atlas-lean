# Circle averages of harmonic functions on an annulus

Let $u : \mathbb{C} \to \mathbb{R}$ be harmonic on a neighbourhood of the closed annulus $r_1 \le |z - z_0| \le r_2$, with $0 < r_1$. Then there exist real $\alpha$ and $\beta$ such that for every $r \in [r_1, r_2]$ the circle average of $u$ about $z_0$ of radius $r$ is $\alpha \log r + \beta$: one pair for the whole annulus.

## Two boundary circles: extending more than the mean

On the annulus $a<|z|<1$, with $0<a<1$, prescribe separate continuous complex values $f_+(t)$ at $e^{it}$ and $f_-(t)$ at $ae^{it}$. The logarithmic mean describes what happens to constant data. What happens to a pattern such as $\cos(3t)$ painted on **just one** circle?

Write $z=re^{i\theta}$, $L=\log(1/a)$ and $s=\log(r/a)$, so $s$ runs from $0$ on the inner circle to $L$ on the outer circle. For a Fourier mode $e^{in\theta}$, put $m=|n|$. The harmonic extension of that mode from the outer circle, with zero inner data, is $A_m(s)e^{in\theta}$; the extension from the inner circle, with zero outer data, is $B_m(s)e^{in\theta}$, where

$$
A_0(s)=s/L,\qquad B_0(s)=1-s/L,\qquad
A_m(s)=\frac{\sinh(ms)}{\sinh(mL)},\quad B_m(s)=\frac{\sinh(m(L-s))}{\sinh(mL)}\quad(m\ge1).
$$

Indeed in these coordinates the planar Laplacian is $r^{-2}(\partial_s^2+\partial_\theta^2)$. The two factors solve $v''-m^2v=0$ with endpoint values $(0,1)$ and $(1,0)$ respectively. For $m=0$ the equation is $v''=0$: linear interpolation in $s$ is logarithmic interpolation in $r$. For $m>0$ both $r^m$ and $r^{-m}$ are needed; the disk weight $r^m$ alone cannot fit two independent values. In particular the answer to the painted-circle question is $A_3(s)\cos(3\theta)$ on the outer-data side.

For $0<s<L$ define two angular kernels

$$
K_+(s,\phi)=A_0(s)+2\sum_{m\ge1}A_m(s)\cos(m\phi),\qquad
K_-(s,\phi)=B_0(s)+2\sum_{m\ge1}B_m(s)\cos(m\phi).
$$

With $dm(t)=dt/(2\pi)$ on $[0,2\pi]$, the unique continuous extension to the closed annulus, harmonic in its interior, has value

$$
u(re^{i\theta})=\int K_+(s,\theta-t)f_+(t)\,dm(t)+\int K_-(s,\theta-t)f_-(t)\,dm(t).
$$

Both boundary integrals use the **same increasing angle** and positive probability measure, not oppositely oriented contour integrals. On the inner circle this is arclength divided by $2\pi a$. The radius inversion $z\mapsto a/\bar z$ preserves the angle, sends $s$ to $L-s$, and exchanges the two kernels.

To justify the formula, first take trigonometric polynomials on both circles. Fourier orthogonality and the endpoint values prove the assertion mode by mode. The series for the kernels converge absolutely, uniformly when $r$ stays in a compact subinterval of $(a,1)$: the exponential form of $\sinh$ gives $0\le A_m(s)\le r^m$ and $0\le B_m(s)\le(a/r)^m$. This justifies integration there; it does **not** establish convergence on the bounding circles.

Instead, the maximum principle bounds each polynomial extension on the entire closed annulus by the larger of its two boundary sup norms. For a complex value at an interior point, rotate it onto the positive real axis and apply the real maximum principle to the real part. Approximate both data uniformly by trigonometric polynomials. The same bound on differences makes the extensions uniformly Cauchy up to both circles. The limit takes the prescribed values and is harmonic inside by the circle mean property; at each interior radius the convergent kernel series identify it with the displayed integrals. The maximum principle on differences also gives uniqueness.

Each kernel is nonnegative. Otherwise at a fixed interior point its continuous density would be negative on an arc; nonzero continuous nonnegative data supported in that arc, with zero on the other circle, would give a negative interior value, contrary to the minimum principle. Reality of the cosine series alone would not suffice. Integrating in $t$ leaves just $s/L$ for the outer kernel and $1-s/L$ for the inner one: **the sum, not each kernel, has mass one**. For instance constant data $1$ outside and $0$ inside give value $1/2$ on $r=\sqrt a$. For radii $0<R_1<R_2$, first divide $z$ by $R_2$ and set $a=R_1/R_2$.

## Background

- [Fejér's uniform approximation theorem](../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) supplies the boundary polynomials, without assuming uniform convergence of ordinary Fourier partial sums.
- [Boundary maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md) controls the approximation simultaneously on both boundary circles and throughout the annulus.

## Sources for the annulus example

- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique* (2018–2019), [E.62, pp. 154–155](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=154), especially (3)–(4); [corrigé, pp. 206–208](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=206). The factors above are the radial multipliers in the exercise, written in logarithmic coordinates. The constant mode gives the two separate masses; the maximum-principle argument supplies the positivity and uniform boundary passage used on p. 208.
